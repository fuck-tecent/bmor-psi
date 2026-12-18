import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_45_0 : PLift (rest 25 45 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_45_0 : rest 25 45 0 = true := vizMemCalc_run_25_45_0.down
theorem row_25_45 : Rows 25 45 46 := single run_25_45_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_5_0 : PLift (rest 26 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_5_0 : rest 26 5 0 = true := vizMemCalc_run_26_5_0.down
theorem row_26_5 : Rows 26 5 6 := single run_26_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_29_0 : PLift (cut 26 29 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_29_0 : cut 26 29 0 13 = true := vizMemCalc_run_26_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_29_1 : PLift (rest 26 29 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_29_1 : rest 26 29 13 = true := vizMemCalc_run_26_29_1.down
theorem row_26_29 : Rows 26 29 30 := single (bind run_26_29_0 run_26_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_3_0 : PLift (cut 31 3 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_31_3_0 : cut 31 3 0 5 = true := vizMemCalc_run_31_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_3_1 : PLift (rest 31 3 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_31_3_1 : rest 31 3 5 = true := vizMemCalc_run_31_3_1.down
theorem row_31_3 : Rows 31 3 4 := single (bind run_31_3_0 run_31_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_38_0 : PLift (rest 36 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_38_0 : rest 36 38 0 = true := vizMemCalc_run_36_38_0.down
theorem row_36_38 : Rows 36 38 39 := single run_36_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_35 : PLift (many 37 35 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_35 : many 37 35 3 = true := vizMemCalc_run_37_35.down
theorem row_37_35 : Rows 37 35 38 := block run_37_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_9 : PLift (many 41 9 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_9 : many 41 9 6 = true := vizMemCalc_run_41_9.down
theorem row_41_9 : Rows 41 9 15 := block run_41_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_13 : PLift (many 45 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_13 : many 45 13 2 = true := vizMemCalc_run_45_13.down
theorem row_45_13 : Rows 45 13 15 := block run_45_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_47_0 : PLift (cut 45 47 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_47_0 : cut 45 47 0 19 = true := vizMemCalc_run_45_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_47_1 : PLift (rest 45 47 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_47_1 : rest 45 47 19 = true := vizMemCalc_run_45_47_1.down
theorem row_45_47 : Rows 45 47 48 := single (bind run_45_47_0 run_45_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_95 : PLift (many 45 95 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_95 : many 45 95 3 = true := vizMemCalc_run_45_95.down
theorem row_45_95 : Rows 45 95 98 := block run_45_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_68 : PLift (many 46 68 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_68 : many 46 68 3 = true := vizMemCalc_run_46_68.down
theorem row_46_68 : Rows 46 68 71 := block run_46_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_70 : PLift (many 47 70 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_70 : many 47 70 4 = true := vizMemCalc_run_47_70.down
theorem row_47_70 : Rows 47 70 74 := block run_47_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_13 : PLift (many 48 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_13 : many 48 13 2 = true := vizMemCalc_run_48_13.down
theorem row_48_13 : Rows 48 13 15 := block run_48_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_81_0 : PLift (cut 49 81 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_81_0 : cut 49 81 0 8 = true := vizMemCalc_run_49_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_81_1 : PLift (cut 49 81 8 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_81_1 : cut 49 81 8 12 = true := vizMemCalc_run_49_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_81_2 : PLift (rest 49 81 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_81_2 : rest 49 81 20 = true := vizMemCalc_run_49_81_2.down
theorem row_49_81 : Rows 49 81 82 := single (bind run_49_81_0 (bind run_49_81_1 run_49_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_43_0 : PLift (cut 50 43 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_43_0 : cut 50 43 0 13 = true := vizMemCalc_run_50_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_43_1 : PLift (cut 50 43 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_43_1 : cut 50 43 13 12 = true := vizMemCalc_run_50_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_43_2 : PLift (cut 50 43 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_43_2 : cut 50 43 25 7 = true := vizMemCalc_run_50_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_43_3 : PLift (cut 50 43 32 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_43_3 : cut 50 43 32 7 = true := vizMemCalc_run_50_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_43_4 : PLift (rest 50 43 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_43_4 : rest 50 43 39 = true := vizMemCalc_run_50_43_4.down
theorem row_50_43 : Rows 50 43 44 := single (bind run_50_43_0 (bind run_50_43_1 (bind run_50_43_2 (bind run_50_43_3 run_50_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_77_0 : PLift (cut 50 77 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_77_0 : cut 50 77 0 7 = true := vizMemCalc_run_50_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_77_1 : PLift (cut 50 77 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_77_1 : cut 50 77 7 10 = true := vizMemCalc_run_50_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_77_2 : PLift (cut 50 77 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_77_2 : cut 50 77 17 6 = true := vizMemCalc_run_50_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_77_3 : PLift (rest 50 77 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_77_3 : rest 50 77 23 = true := vizMemCalc_run_50_77_3.down
theorem row_50_77 : Rows 50 77 78 := single (bind run_50_77_0 (bind run_50_77_1 (bind run_50_77_2 run_50_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_23_0 : PLift (cut 52 23 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_23_0 : cut 52 23 0 23 = true := vizMemCalc_run_52_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_23_1 : PLift (cut 52 23 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_23_1 : cut 52 23 23 7 = true := vizMemCalc_run_52_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_23_2 : PLift (rest 52 23 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_23_2 : rest 52 23 30 = true := vizMemCalc_run_52_23_2.down
theorem row_52_23 : Rows 52 23 24 := single (bind run_52_23_0 (bind run_52_23_1 run_52_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_40_0 : PLift (cut 52 40 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_40_0 : cut 52 40 0 18 = true := vizMemCalc_run_52_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_40_1 : PLift (cut 52 40 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_40_1 : cut 52 40 18 8 = true := vizMemCalc_run_52_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_40_2 : PLift (cut 52 40 26 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_40_2 : cut 52 40 26 9 = true := vizMemCalc_run_52_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_40_3 : PLift (cut 52 40 35 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_40_3 : cut 52 40 35 5 = true := vizMemCalc_run_52_40_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_40_4 : PLift (rest 52 40 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_40_4 : rest 52 40 40 = true := vizMemCalc_run_52_40_4.down
theorem row_52_40 : Rows 52 40 41 := single (bind run_52_40_0 (bind run_52_40_1 (bind run_52_40_2 (bind run_52_40_3 run_52_40_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_41_0 : PLift (rest 54 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_41_0 : rest 54 41 0 = true := vizMemCalc_run_54_41_0.down
theorem row_54_41 : Rows 54 41 42 := single run_54_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_59_0 : PLift (cut 55 59 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_59_0 : cut 55 59 0 20 = true := vizMemCalc_run_55_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_59_1 : PLift (cut 55 59 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_59_1 : cut 55 59 20 11 = true := vizMemCalc_run_55_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_59_2 : PLift (rest 55 59 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_59_2 : rest 55 59 31 = true := vizMemCalc_run_55_59_2.down
theorem row_55_59 : Rows 55 59 60 := single (bind run_55_59_0 (bind run_55_59_1 run_55_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_23 : PLift (many 56 23 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_23 : many 56 23 6 = true := vizMemCalc_run_56_23.down
theorem row_56_23 : Rows 56 23 29 := block run_56_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_51_0 : PLift (cut 58 51 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_51_0 : cut 58 51 0 19 = true := vizMemCalc_run_58_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_51_1 : PLift (cut 58 51 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_51_1 : cut 58 51 19 2 = true := vizMemCalc_run_58_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_51_2 : PLift (cut 58 51 21 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_51_2 : cut 58 51 21 18 = true := vizMemCalc_run_58_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_51_3 : PLift (rest 58 51 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_51_3 : rest 58 51 39 = true := vizMemCalc_run_58_51_3.down
theorem row_58_51 : Rows 58 51 52 := single (bind run_58_51_0 (bind run_58_51_1 (bind run_58_51_2 run_58_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_5 : PLift (many 62 5 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_5 : many 62 5 3 = true := vizMemCalc_run_62_5.down
theorem row_62_5 : Rows 62 5 8 := block run_62_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_49_0 : PLift (rest 63 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_49_0 : rest 63 49 0 = true := vizMemCalc_run_63_49_0.down
theorem row_63_49 : Rows 63 49 50 := single run_63_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_38 : PLift (many 66 38 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_38 : many 66 38 2 = true := vizMemCalc_run_66_38.down
theorem row_66_38 : Rows 66 38 40 := block run_66_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_47_0 : PLift (rest 66 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_47_0 : rest 66 47 0 = true := vizMemCalc_run_66_47_0.down
theorem row_66_47 : Rows 66 47 48 := single run_66_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_26_0 : PLift (rest 67 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_26_0 : rest 67 26 0 = true := vizMemCalc_run_67_26_0.down
theorem row_67_26 : Rows 67 26 27 := single run_67_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_50_0 : PLift (rest 67 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_50_0 : rest 67 50 0 = true := vizMemCalc_run_67_50_0.down
theorem row_67_50 : Rows 67 50 51 := single run_67_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_52_0 : PLift (rest 68 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_52_0 : rest 68 52 0 = true := vizMemCalc_run_68_52_0.down
theorem row_68_52 : Rows 68 52 53 := single run_68_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_23_0 : PLift (cut 69 23 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_23_0 : cut 69 23 0 14 = true := vizMemCalc_run_69_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_23_1 : PLift (cut 69 23 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_23_1 : cut 69 23 14 7 = true := vizMemCalc_run_69_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_23_2 : PLift (rest 69 23 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_23_2 : rest 69 23 21 = true := vizMemCalc_run_69_23_2.down
theorem row_69_23 : Rows 69 23 24 := single (bind run_69_23_0 (bind run_69_23_1 run_69_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_88_0 : PLift (rest 70 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_88_0 : rest 70 88 0 = true := vizMemCalc_run_70_88_0.down
theorem row_70_88 : Rows 70 88 89 := single run_70_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_32_0 : PLift (cut 72 32 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_32_0 : cut 72 32 0 11 = true := vizMemCalc_run_72_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_32_1 : PLift (cut 72 32 11 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_32_1 : cut 72 32 11 15 = true := vizMemCalc_run_72_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_32_2 : PLift (rest 72 32 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_32_2 : rest 72 32 26 = true := vizMemCalc_run_72_32_2.down
theorem row_72_32 : Rows 72 32 33 := single (bind run_72_32_0 (bind run_72_32_1 run_72_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_50_0 : PLift (rest 72 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_50_0 : rest 72 50 0 = true := vizMemCalc_run_72_50_0.down
theorem row_72_50 : Rows 72 50 51 := single run_72_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_127_0 : PLift (cut 72 127 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_127_0 : cut 72 127 0 13 = true := vizMemCalc_run_72_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_127_1 : PLift (rest 72 127 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_127_1 : rest 72 127 13 = true := vizMemCalc_run_72_127_1.down
theorem row_72_127 : Rows 72 127 128 := single (bind run_72_127_0 run_72_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_21_0 : PLift (cut 73 21 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_21_0 : cut 73 21 0 9 = true := vizMemCalc_run_73_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_21_1 : PLift (cut 73 21 9 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_21_1 : cut 73 21 9 23 = true := vizMemCalc_run_73_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_21_2 : PLift (cut 73 21 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_21_2 : cut 73 21 32 9 = true := vizMemCalc_run_73_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_21_3 : PLift (rest 73 21 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_21_3 : rest 73 21 41 = true := vizMemCalc_run_73_21_3.down
theorem row_73_21 : Rows 73 21 22 := single (bind run_73_21_0 (bind run_73_21_1 (bind run_73_21_2 run_73_21_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_29_0 : PLift (cut 73 29 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_29_0 : cut 73 29 0 25 = true := vizMemCalc_run_73_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_29_1 : PLift (cut 73 29 25 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_29_1 : cut 73 29 25 10 = true := vizMemCalc_run_73_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_29_2 : PLift (rest 73 29 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_29_2 : rest 73 29 35 = true := vizMemCalc_run_73_29_2.down
theorem row_73_29 : Rows 73 29 30 := single (bind run_73_29_0 (bind run_73_29_1 run_73_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_41_0 : PLift (cut 73 41 0 42 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_41_0 : cut 73 41 0 42 = true := vizMemCalc_run_73_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_41_1 : PLift (rest 73 41 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_41_1 : rest 73 41 42 = true := vizMemCalc_run_73_41_1.down
theorem row_73_41 : Rows 73 41 42 := single (bind run_73_41_0 run_73_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_25_0 : PLift (cut 74 25 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_25_0 : cut 74 25 0 14 = true := vizMemCalc_run_74_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_25_1 : PLift (cut 74 25 14 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_25_1 : cut 74 25 14 20 = true := vizMemCalc_run_74_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_25_2 : PLift (cut 74 25 34 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_25_2 : cut 74 25 34 1 = true := vizMemCalc_run_74_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_25_3 : PLift (rest 74 25 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_25_3 : rest 74 25 35 = true := vizMemCalc_run_74_25_3.down
theorem row_74_25 : Rows 74 25 26 := single (bind run_74_25_0 (bind run_74_25_1 (bind run_74_25_2 run_74_25_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_51_0 : PLift (cut 74 51 0 41 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_51_0 : cut 74 51 0 41 = true := vizMemCalc_run_74_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_51_1 : PLift (rest 74 51 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_51_1 : rest 74 51 41 = true := vizMemCalc_run_74_51_1.down
theorem row_74_51 : Rows 74 51 52 := single (bind run_74_51_0 run_74_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_80_0 : PLift (cut 76 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_80_0 : cut 76 80 0 11 = true := vizMemCalc_run_76_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_80_1 : PLift (cut 76 80 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_80_1 : cut 76 80 11 3 = true := vizMemCalc_run_76_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_80_2 : PLift (cut 76 80 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_80_2 : cut 76 80 14 10 = true := vizMemCalc_run_76_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_80_3 : PLift (cut 76 80 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_80_3 : cut 76 80 24 4 = true := vizMemCalc_run_76_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_80_4 : PLift (rest 76 80 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_80_4 : rest 76 80 28 = true := vizMemCalc_run_76_80_4.down
theorem row_76_80 : Rows 76 80 81 := single (bind run_76_80_0 (bind run_76_80_1 (bind run_76_80_2 (bind run_76_80_3 run_76_80_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_93_0 : PLift (cut 76 93 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_93_0 : cut 76 93 0 6 = true := vizMemCalc_run_76_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_93_1 : PLift (cut 76 93 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_93_1 : cut 76 93 6 5 = true := vizMemCalc_run_76_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_93_2 : PLift (cut 76 93 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_93_2 : cut 76 93 11 10 = true := vizMemCalc_run_76_93_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_93_3 : PLift (rest 76 93 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_93_3 : rest 76 93 21 = true := vizMemCalc_run_76_93_3.down
theorem row_76_93 : Rows 76 93 94 := single (bind run_76_93_0 (bind run_76_93_1 (bind run_76_93_2 run_76_93_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_4_0 : PLift (rest 78 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_4_0 : rest 78 4 0 = true := vizMemCalc_run_78_4_0.down
theorem row_78_4 : Rows 78 4 5 := single run_78_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_11_0 : PLift (cut 79 11 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_11_0 : cut 79 11 0 6 = true := vizMemCalc_run_79_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_11_1 : PLift (rest 79 11 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_11_1 : rest 79 11 6 = true := vizMemCalc_run_79_11_1.down
theorem row_79_11 : Rows 79 11 12 := single (bind run_79_11_0 run_79_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_0 : PLift (cut 80 29 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_0 : cut 80 29 0 9 = true := vizMemCalc_run_80_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_1 : PLift (cut 80 29 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_1 : cut 80 29 9 4 = true := vizMemCalc_run_80_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_2 : PLift (cut 80 29 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_2 : cut 80 29 13 6 = true := vizMemCalc_run_80_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_3 : PLift (cut 80 29 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_3 : cut 80 29 19 7 = true := vizMemCalc_run_80_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_4 : PLift (cut 80 29 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_4 : cut 80 29 26 2 = true := vizMemCalc_run_80_29_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_5 : PLift (cut 80 29 28 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_5 : cut 80 29 28 3 = true := vizMemCalc_run_80_29_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_6 : PLift (cut 80 29 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_29_6 : cut 80 29 31 1 = true := vizMemCalc_run_80_29_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_29_7 : PLift (rest 80 29 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_29_7 : rest 80 29 32 = true := vizMemCalc_run_80_29_7.down
theorem row_80_29 : Rows 80 29 30 := single (bind run_80_29_0 (bind run_80_29_1 (bind run_80_29_2 (bind run_80_29_3 (bind run_80_29_4 (bind run_80_29_5 (bind run_80_29_6 run_80_29_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_81_0 : PLift (cut 80 81 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_81_0 : cut 80 81 0 10 = true := vizMemCalc_run_80_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_81_1 : PLift (rest 80 81 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_81_1 : rest 80 81 10 = true := vizMemCalc_run_80_81_1.down
theorem row_80_81 : Rows 80 81 82 := single (bind run_80_81_0 run_80_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_77_0 : PLift (rest 82 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_77_0 : rest 82 77 0 = true := vizMemCalc_run_82_77_0.down
theorem row_82_77 : Rows 82 77 78 := single run_82_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_116_0 : PLift (cut 82 116 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_116_0 : cut 82 116 0 6 = true := vizMemCalc_run_82_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_116_1 : PLift (cut 82 116 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_116_1 : cut 82 116 6 5 = true := vizMemCalc_run_82_116_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_116_2 : PLift (rest 82 116 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_116_2 : rest 82 116 11 = true := vizMemCalc_run_82_116_2.down
theorem row_82_116 : Rows 82 116 117 := single (bind run_82_116_0 (bind run_82_116_1 run_82_116_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_5_0 : PLift (cut 85 5 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_5_0 : cut 85 5 0 7 = true := vizMemCalc_run_85_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_5_1 : PLift (cut 85 5 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_5_1 : cut 85 5 7 1 = true := vizMemCalc_run_85_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_5_2 : PLift (rest 85 5 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_5_2 : rest 85 5 8 = true := vizMemCalc_run_85_5_2.down
theorem row_85_5 : Rows 85 5 6 := single (bind run_85_5_0 (bind run_85_5_1 run_85_5_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_32_0 : PLift (cut 86 32 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_32_0 : cut 86 32 0 22 = true := vizMemCalc_run_86_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_32_1 : PLift (rest 86 32 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_32_1 : rest 86 32 22 = true := vizMemCalc_run_86_32_1.down
theorem row_86_32 : Rows 86 32 33 := single (bind run_86_32_0 run_86_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_2 : PLift (many 87 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_2 : many 87 2 2 = true := vizMemCalc_run_87_2.down
theorem row_87_2 : Rows 87 2 4 := block run_87_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_68_0 : PLift (cut 87 68 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_68_0 : cut 87 68 0 10 = true := vizMemCalc_run_87_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_68_1 : PLift (rest 87 68 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_68_1 : rest 87 68 10 = true := vizMemCalc_run_87_68_1.down
theorem row_87_68 : Rows 87 68 69 := single (bind run_87_68_0 run_87_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_43_0 : PLift (cut 88 43 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_43_0 : cut 88 43 0 21 = true := vizMemCalc_run_88_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_43_1 : PLift (cut 88 43 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_43_1 : cut 88 43 21 4 = true := vizMemCalc_run_88_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_43_2 : PLift (cut 88 43 25 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_43_2 : cut 88 43 25 11 = true := vizMemCalc_run_88_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_43_3 : PLift (rest 88 43 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_43_3 : rest 88 43 36 = true := vizMemCalc_run_88_43_3.down
theorem row_88_43 : Rows 88 43 44 := single (bind run_88_43_0 (bind run_88_43_1 (bind run_88_43_2 run_88_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_123_0 : PLift (cut 88 123 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_123_0 : cut 88 123 0 17 = true := vizMemCalc_run_88_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_123_1 : PLift (rest 88 123 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_123_1 : rest 88 123 17 = true := vizMemCalc_run_88_123_1.down
theorem row_88_123 : Rows 88 123 124 := single (bind run_88_123_0 run_88_123_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_81_0 : PLift (rest 89 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_81_0 : rest 89 81 0 = true := vizMemCalc_run_89_81_0.down
theorem row_89_81 : Rows 89 81 82 := single run_89_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_25_0 : PLift (cut 90 25 0 44 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_25_0 : cut 90 25 0 44 = true := vizMemCalc_run_90_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_25_1 : PLift (rest 90 25 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_25_1 : rest 90 25 44 = true := vizMemCalc_run_90_25_1.down
theorem row_90_25 : Rows 90 25 26 := single (bind run_90_25_0 run_90_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_106_0 : PLift (cut 90 106 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_106_0 : cut 90 106 0 5 = true := vizMemCalc_run_90_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_106_1 : PLift (cut 90 106 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_106_1 : cut 90 106 5 4 = true := vizMemCalc_run_90_106_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_106_2 : PLift (rest 90 106 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_106_2 : rest 90 106 9 = true := vizMemCalc_run_90_106_2.down
theorem row_90_106 : Rows 90 106 107 := single (bind run_90_106_0 (bind run_90_106_1 run_90_106_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_12 : PLift (many 93 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_93_12 : many 93 12 2 = true := vizMemCalc_run_93_12.down
theorem row_93_12 : Rows 93 12 14 := block run_93_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_15_0 : PLift (cut 97 15 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_15_0 : cut 97 15 0 8 = true := vizMemCalc_run_97_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_15_1 : PLift (rest 97 15 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_15_1 : rest 97 15 8 = true := vizMemCalc_run_97_15_1.down
theorem row_97_15 : Rows 97 15 16 := single (bind run_97_15_0 run_97_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_1_0 : PLift (cut 98 1 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_1_0 : cut 98 1 0 14 = true := vizMemCalc_run_98_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_1_1 : PLift (rest 98 1 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_1_1 : rest 98 1 14 = true := vizMemCalc_run_98_1_1.down
theorem row_98_1 : Rows 98 1 2 := single (bind run_98_1_0 run_98_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_63 : PLift (many 101 63 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_63 : many 101 63 3 = true := vizMemCalc_run_101_63.down
theorem row_101_63 : Rows 101 63 66 := block run_101_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_88_0 : PLift (cut 101 88 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_88_0 : cut 101 88 0 11 = true := vizMemCalc_run_101_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_88_1 : PLift (rest 101 88 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_88_1 : rest 101 88 11 = true := vizMemCalc_run_101_88_1.down
theorem row_101_88 : Rows 101 88 89 := single (bind run_101_88_0 run_101_88_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_110_0 : PLift (cut 101 110 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_110_0 : cut 101 110 0 9 = true := vizMemCalc_run_101_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_110_1 : PLift (rest 101 110 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_110_1 : rest 101 110 9 = true := vizMemCalc_run_101_110_1.down
theorem row_101_110 : Rows 101 110 111 := single (bind run_101_110_0 run_101_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_14_0 : PLift (cut 102 14 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_14_0 : cut 102 14 0 15 = true := vizMemCalc_run_102_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_14_1 : PLift (cut 102 14 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_14_1 : cut 102 14 15 6 = true := vizMemCalc_run_102_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_14_2 : PLift (rest 102 14 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_14_2 : rest 102 14 21 = true := vizMemCalc_run_102_14_2.down
theorem row_102_14 : Rows 102 14 15 := single (bind run_102_14_0 (bind run_102_14_1 run_102_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_72_0 : PLift (cut 102 72 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_72_0 : cut 102 72 0 9 = true := vizMemCalc_run_102_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_72_1 : PLift (rest 102 72 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_72_1 : rest 102 72 9 = true := vizMemCalc_run_102_72_1.down
theorem row_102_72 : Rows 102 72 73 := single (bind run_102_72_0 run_102_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_3_0 : PLift (cut 105 3 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_3_0 : cut 105 3 0 23 = true := vizMemCalc_run_105_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_3_1 : PLift (rest 105 3 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_3_1 : rest 105 3 23 = true := vizMemCalc_run_105_3_1.down
theorem row_105_3 : Rows 105 3 4 := single (bind run_105_3_0 run_105_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_0 : PLift (cut 118 46 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_0 : cut 118 46 0 7 = true := vizMemCalc_run_118_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_1 : PLift (cut 118 46 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_1 : cut 118 46 7 11 = true := vizMemCalc_run_118_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_2 : PLift (cut 118 46 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_2 : cut 118 46 18 5 = true := vizMemCalc_run_118_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_3 : PLift (cut 118 46 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_3 : cut 118 46 23 7 = true := vizMemCalc_run_118_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_4 : PLift (cut 118 46 30 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_4 : cut 118 46 30 3 = true := vizMemCalc_run_118_46_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_5 : PLift (cut 118 46 33 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_46_5 : cut 118 46 33 2 = true := vizMemCalc_run_118_46_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_46_6 : PLift (rest 118 46 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_46_6 : rest 118 46 35 = true := vizMemCalc_run_118_46_6.down
theorem row_118_46 : Rows 118 46 47 := single (bind run_118_46_0 (bind run_118_46_1 (bind run_118_46_2 (bind run_118_46_3 (bind run_118_46_4 (bind run_118_46_5 run_118_46_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_54_0 : PLift (cut 119 54 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_54_0 : cut 119 54 0 34 = true := vizMemCalc_run_119_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_54_1 : PLift (rest 119 54 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_54_1 : rest 119 54 34 = true := vizMemCalc_run_119_54_1.down
theorem row_119_54 : Rows 119 54 55 := single (bind run_119_54_0 run_119_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_122_0 : PLift (cut 119 122 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_122_0 : cut 119 122 0 9 = true := vizMemCalc_run_119_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_122_1 : PLift (rest 119 122 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_122_1 : rest 119 122 9 = true := vizMemCalc_run_119_122_1.down
theorem row_119_122 : Rows 119 122 123 := single (bind run_119_122_0 run_119_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_34_0 : PLift (cut 124 34 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_34_0 : cut 124 34 0 11 = true := vizMemCalc_run_124_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_34_1 : PLift (rest 124 34 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_34_1 : rest 124 34 11 = true := vizMemCalc_run_124_34_1.down
theorem row_124_34 : Rows 124 34 35 := single (bind run_124_34_0 run_124_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_39 : PLift (many 124 39 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_39 : many 124 39 3 = true := vizMemCalc_run_124_39.down
theorem row_124_39 : Rows 124 39 42 := block run_124_39

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_81_0 : PLift (cut 125 81 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_81_0 : cut 125 81 0 21 = true := vizMemCalc_run_125_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_81_1 : PLift (rest 125 81 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_81_1 : rest 125 81 21 = true := vizMemCalc_run_125_81_1.down
theorem row_125_81 : Rows 125 81 82 := single (bind run_125_81_0 run_125_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_31_0 : PLift (cut 127 31 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_31_0 : cut 127 31 0 8 = true := vizMemCalc_run_127_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_31_1 : PLift (cut 127 31 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_31_1 : cut 127 31 8 3 = true := vizMemCalc_run_127_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_31_2 : PLift (cut 127 31 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_31_2 : cut 127 31 11 9 = true := vizMemCalc_run_127_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_31_3 : PLift (cut 127 31 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_31_3 : cut 127 31 20 1 = true := vizMemCalc_run_127_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_31_4 : PLift (rest 127 31 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_31_4 : rest 127 31 21 = true := vizMemCalc_run_127_31_4.down
theorem row_127_31 : Rows 127 31 32 := single (bind run_127_31_0 (bind run_127_31_1 (bind run_127_31_2 (bind run_127_31_3 run_127_31_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_2_0 : PLift (rest 128 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_2_0 : rest 128 2 0 = true := vizMemCalc_run_128_2_0.down
theorem row_128_2 : Rows 128 2 3 := single run_128_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_3_0 : PLift (cut 129 3 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_3_0 : cut 129 3 0 20 = true := vizMemCalc_run_129_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_3_1 : PLift (rest 129 3 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_3_1 : rest 129 3 20 = true := vizMemCalc_run_129_3_1.down
theorem row_129_3 : Rows 129 3 4 := single (bind run_129_3_0 run_129_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_40_0 : PLift (cut 129 40 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_40_0 : cut 129 40 0 25 = true := vizMemCalc_run_129_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_40_1 : PLift (cut 129 40 25 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_40_1 : cut 129 40 25 17 = true := vizMemCalc_run_129_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_40_2 : PLift (rest 129 40 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_40_2 : rest 129 40 42 = true := vizMemCalc_run_129_40_2.down
theorem row_129_40 : Rows 129 40 41 := single (bind run_129_40_0 (bind run_129_40_1 run_129_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_2_0 : PLift (rest 130 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_2_0 : rest 130 2 0 = true := vizMemCalc_run_130_2_0.down
theorem row_130_2 : Rows 130 2 3 := single run_130_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_3_0 : PLift (cut 130 3 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_3_0 : cut 130 3 0 3 = true := vizMemCalc_run_130_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_3_1 : PLift (cut 130 3 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_3_1 : cut 130 3 3 4 = true := vizMemCalc_run_130_3_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_3_2 : PLift (rest 130 3 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_3_2 : rest 130 3 7 = true := vizMemCalc_run_130_3_2.down
theorem row_130_3 : Rows 130 3 4 := single (bind run_130_3_0 (bind run_130_3_1 run_130_3_2))


end KTen.SupportBatch
