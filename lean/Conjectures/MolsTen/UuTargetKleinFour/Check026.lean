import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_13_0 : PLift (cut 20 13 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_13_0 : cut 20 13 0 9 = true := vizMemCalc_run_20_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_13_1 : PLift (cut 20 13 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_13_1 : cut 20 13 9 3 = true := vizMemCalc_run_20_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_13_2 : PLift (cut 20 13 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_13_2 : cut 20 13 12 5 = true := vizMemCalc_run_20_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_13_3 : PLift (cut 20 13 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_13_3 : cut 20 13 17 6 = true := vizMemCalc_run_20_13_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_13_4 : PLift (rest 20 13 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_13_4 : rest 20 13 23 = true := vizMemCalc_run_20_13_4.down
theorem row_20_13 : Rows 20 13 14 := single (bind run_20_13_0 (bind run_20_13_1 (bind run_20_13_2 (bind run_20_13_3 run_20_13_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_11_0 : PLift (cut 25 11 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_11_0 : cut 25 11 0 6 = true := vizMemCalc_run_25_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_11_1 : PLift (rest 25 11 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_11_1 : rest 25 11 6 = true := vizMemCalc_run_25_11_1.down
theorem row_25_11 : Rows 25 11 12 := single (bind run_25_11_0 run_25_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_21 : PLift (many 36 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_21 : many 36 21 2 = true := vizMemCalc_run_36_21.down
theorem row_36_21 : Rows 36 21 23 := block run_36_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_57_0 : PLift (rest 45 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_57_0 : rest 45 57 0 = true := vizMemCalc_run_45_57_0.down
theorem row_45_57 : Rows 45 57 58 := single run_45_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_81_0 : PLift (cut 45 81 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_81_0 : cut 45 81 0 10 = true := vizMemCalc_run_45_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_81_1 : PLift (cut 45 81 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_81_1 : cut 45 81 10 11 = true := vizMemCalc_run_45_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_81_2 : PLift (rest 45 81 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_81_2 : rest 45 81 21 = true := vizMemCalc_run_45_81_2.down
theorem row_45_81 : Rows 45 81 82 := single (bind run_45_81_0 (bind run_45_81_1 run_45_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_101 : PLift (many 45 101 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_101 : many 45 101 2 = true := vizMemCalc_run_45_101.down
theorem row_45_101 : Rows 45 101 103 := block run_45_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_64_0 : PLift (rest 46 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_64_0 : rest 46 64 0 = true := vizMemCalc_run_46_64_0.down
theorem row_46_64 : Rows 46 64 65 := single run_46_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_88 : PLift (many 47 88 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_88 : many 47 88 5 = true := vizMemCalc_run_47_88.down
theorem row_47_88 : Rows 47 88 93 := block run_47_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_85_0 : PLift (rest 48 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_85_0 : rest 48 85 0 = true := vizMemCalc_run_48_85_0.down
theorem row_48_85 : Rows 48 85 86 := single run_48_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_0 : PLift (cut 49 48 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_0 : cut 49 48 0 11 = true := vizMemCalc_run_49_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_1 : PLift (cut 49 48 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_1 : cut 49 48 11 4 = true := vizMemCalc_run_49_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_2 : PLift (cut 49 48 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_2 : cut 49 48 15 7 = true := vizMemCalc_run_49_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_3 : PLift (cut 49 48 22 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_3 : cut 49 48 22 2 = true := vizMemCalc_run_49_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_4 : PLift (cut 49 48 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_4 : cut 49 48 24 5 = true := vizMemCalc_run_49_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_5 : PLift (cut 49 48 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_48_5 : cut 49 48 29 8 = true := vizMemCalc_run_49_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_48_6 : PLift (rest 49 48 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_48_6 : rest 49 48 37 = true := vizMemCalc_run_49_48_6.down
theorem row_49_48 : Rows 49 48 49 := single (bind run_49_48_0 (bind run_49_48_1 (bind run_49_48_2 (bind run_49_48_3 (bind run_49_48_4 (bind run_49_48_5 run_49_48_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_104_0 : PLift (rest 51 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_104_0 : rest 51 104 0 = true := vizMemCalc_run_51_104_0.down
theorem row_51_104 : Rows 51 104 105 := single run_51_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_21_0 : PLift (cut 52 21 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_21_0 : cut 52 21 0 16 = true := vizMemCalc_run_52_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_21_1 : PLift (cut 52 21 16 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_21_1 : cut 52 21 16 22 = true := vizMemCalc_run_52_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_21_2 : PLift (rest 52 21 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_21_2 : rest 52 21 38 = true := vizMemCalc_run_52_21_2.down
theorem row_52_21 : Rows 52 21 22 := single (bind run_52_21_0 (bind run_52_21_1 run_52_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_3 : PLift (many 54 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_3 : many 54 3 2 = true := vizMemCalc_run_54_3.down
theorem row_54_3 : Rows 54 3 5 := block run_54_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_18_0 : PLift (cut 54 18 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_18_0 : cut 54 18 0 10 = true := vizMemCalc_run_54_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_18_1 : PLift (rest 54 18 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_18_1 : rest 54 18 10 = true := vizMemCalc_run_54_18_1.down
theorem row_54_18 : Rows 54 18 19 := single (bind run_54_18_0 run_54_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_32_0 : PLift (cut 54 32 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_32_0 : cut 54 32 0 28 = true := vizMemCalc_run_54_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_32_1 : PLift (rest 54 32 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_32_1 : rest 54 32 28 = true := vizMemCalc_run_54_32_1.down
theorem row_54_32 : Rows 54 32 33 := single (bind run_54_32_0 run_54_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_5_0 : PLift (cut 55 5 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_5_0 : cut 55 5 0 15 = true := vizMemCalc_run_55_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_5_1 : PLift (rest 55 5 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_5_1 : rest 55 5 15 = true := vizMemCalc_run_55_5_1.down
theorem row_55_5 : Rows 55 5 6 := single (bind run_55_5_0 run_55_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_100_0 : PLift (rest 55 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_100_0 : rest 55 100 0 = true := vizMemCalc_run_55_100_0.down
theorem row_55_100 : Rows 55 100 101 := single run_55_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_3_0 : PLift (cut 58 3 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_3_0 : cut 58 3 0 12 = true := vizMemCalc_run_58_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_3_1 : PLift (cut 58 3 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_3_1 : cut 58 3 12 1 = true := vizMemCalc_run_58_3_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_3_2 : PLift (cut 58 3 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_3_2 : cut 58 3 13 9 = true := vizMemCalc_run_58_3_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_3_3 : PLift (rest 58 3 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_3_3 : rest 58 3 22 = true := vizMemCalc_run_58_3_3.down
theorem row_58_3 : Rows 58 3 4 := single (bind run_58_3_0 (bind run_58_3_1 (bind run_58_3_2 run_58_3_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_20_0 : PLift (rest 58 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_20_0 : rest 58 20 0 = true := vizMemCalc_run_58_20_0.down
theorem row_58_20 : Rows 58 20 21 := single run_58_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_29_0 : PLift (cut 58 29 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_29_0 : cut 58 29 0 15 = true := vizMemCalc_run_58_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_29_1 : PLift (cut 58 29 15 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_29_1 : cut 58 29 15 15 = true := vizMemCalc_run_58_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_29_2 : PLift (rest 58 29 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_29_2 : rest 58 29 30 = true := vizMemCalc_run_58_29_2.down
theorem row_58_29 : Rows 58 29 30 := single (bind run_58_29_0 (bind run_58_29_1 run_58_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_87_0 : PLift (cut 58 87 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_87_0 : cut 58 87 0 6 = true := vizMemCalc_run_58_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_87_1 : PLift (rest 58 87 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_87_1 : rest 58 87 6 = true := vizMemCalc_run_58_87_1.down
theorem row_58_87 : Rows 58 87 88 := single (bind run_58_87_0 run_58_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_48 : PLift (many 60 48 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_48 : many 60 48 12 = true := vizMemCalc_run_60_48.down
theorem row_60_48 : Rows 60 48 60 := block run_60_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_65 : PLift (many 63 65 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_65 : many 63 65 3 = true := vizMemCalc_run_63_65.down
theorem row_63_65 : Rows 63 65 68 := block run_63_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_44 : PLift (many 66 44 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_44 : many 66 44 2 = true := vizMemCalc_run_66_44.down
theorem row_66_44 : Rows 66 44 46 := block run_66_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_8_0 : PLift (rest 70 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_8_0 : rest 70 8 0 = true := vizMemCalc_run_70_8_0.down
theorem row_70_8 : Rows 70 8 9 := single run_70_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_12 : PLift (many 71 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_12 : many 71 12 2 = true := vizMemCalc_run_71_12.down
theorem row_71_12 : Rows 71 12 14 := block run_71_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_38_0 : PLift (cut 72 38 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_38_0 : cut 72 38 0 33 = true := vizMemCalc_run_72_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_38_1 : PLift (rest 72 38 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_38_1 : rest 72 38 33 = true := vizMemCalc_run_72_38_1.down
theorem row_72_38 : Rows 72 38 39 := single (bind run_72_38_0 run_72_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_60_0 : PLift (cut 72 60 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_60_0 : cut 72 60 0 23 = true := vizMemCalc_run_72_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_60_1 : PLift (cut 72 60 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_60_1 : cut 72 60 23 8 = true := vizMemCalc_run_72_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_60_2 : PLift (rest 72 60 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_60_2 : rest 72 60 31 = true := vizMemCalc_run_72_60_2.down
theorem row_72_60 : Rows 72 60 61 := single (bind run_72_60_0 (bind run_72_60_1 run_72_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_108_0 : PLift (rest 72 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_108_0 : rest 72 108 0 = true := vizMemCalc_run_72_108_0.down
theorem row_72_108 : Rows 72 108 109 := single run_72_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_115_0 : PLift (rest 72 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_115_0 : rest 72 115 0 = true := vizMemCalc_run_72_115_0.down
theorem row_72_115 : Rows 72 115 116 := single run_72_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_126_0 : PLift (cut 72 126 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_126_0 : cut 72 126 0 6 = true := vizMemCalc_run_72_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_126_1 : PLift (rest 72 126 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_126_1 : rest 72 126 6 = true := vizMemCalc_run_72_126_1.down
theorem row_72_126 : Rows 72 126 127 := single (bind run_72_126_0 run_72_126_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_3_0 : PLift (cut 73 3 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_3_0 : cut 73 3 0 25 = true := vizMemCalc_run_73_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_3_1 : PLift (rest 73 3 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_3_1 : rest 73 3 25 = true := vizMemCalc_run_73_3_1.down
theorem row_73_3 : Rows 73 3 4 := single (bind run_73_3_0 run_73_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_27_0 : PLift (cut 73 27 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_27_0 : cut 73 27 0 25 = true := vizMemCalc_run_73_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_27_1 : PLift (rest 73 27 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_27_1 : rest 73 27 25 = true := vizMemCalc_run_73_27_1.down
theorem row_73_27 : Rows 73 27 28 := single (bind run_73_27_0 run_73_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_33_0 : PLift (cut 73 33 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_33_0 : cut 73 33 0 22 = true := vizMemCalc_run_73_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_33_1 : PLift (rest 73 33 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_33_1 : rest 73 33 22 = true := vizMemCalc_run_73_33_1.down
theorem row_73_33 : Rows 73 33 34 := single (bind run_73_33_0 run_73_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_49_0 : PLift (cut 73 49 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_49_0 : cut 73 49 0 37 = true := vizMemCalc_run_73_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_49_1 : PLift (rest 73 49 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_49_1 : rest 73 49 37 = true := vizMemCalc_run_73_49_1.down
theorem row_73_49 : Rows 73 49 50 := single (bind run_73_49_0 run_73_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_118_0 : PLift (cut 73 118 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_118_0 : cut 73 118 0 3 = true := vizMemCalc_run_73_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_118_1 : PLift (cut 73 118 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_118_1 : cut 73 118 3 5 = true := vizMemCalc_run_73_118_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_118_2 : PLift (rest 73 118 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_118_2 : rest 73 118 8 = true := vizMemCalc_run_73_118_2.down
theorem row_73_118 : Rows 73 118 119 := single (bind run_73_118_0 (bind run_73_118_1 run_73_118_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_7_0 : PLift (cut 74 7 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_7_0 : cut 74 7 0 35 = true := vizMemCalc_run_74_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_7_1 : PLift (rest 74 7 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_7_1 : rest 74 7 35 = true := vizMemCalc_run_74_7_1.down
theorem row_74_7 : Rows 74 7 8 := single (bind run_74_7_0 run_74_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_28_0 : PLift (cut 74 28 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_28_0 : cut 74 28 0 8 = true := vizMemCalc_run_74_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_28_1 : PLift (cut 74 28 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_28_1 : cut 74 28 8 4 = true := vizMemCalc_run_74_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_28_2 : PLift (cut 74 28 12 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_28_2 : cut 74 28 12 16 = true := vizMemCalc_run_74_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_28_3 : PLift (cut 74 28 28 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_28_3 : cut 74 28 28 15 = true := vizMemCalc_run_74_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_28_4 : PLift (rest 74 28 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_28_4 : rest 74 28 43 = true := vizMemCalc_run_74_28_4.down
theorem row_74_28 : Rows 74 28 29 := single (bind run_74_28_0 (bind run_74_28_1 (bind run_74_28_2 (bind run_74_28_3 run_74_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_0 : PLift (cut 74 78 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_78_0 : cut 74 78 0 6 = true := vizMemCalc_run_74_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_1 : PLift (cut 74 78 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_78_1 : cut 74 78 6 5 = true := vizMemCalc_run_74_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_2 : PLift (cut 74 78 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_78_2 : cut 74 78 11 4 = true := vizMemCalc_run_74_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_3 : PLift (cut 74 78 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_78_3 : cut 74 78 15 5 = true := vizMemCalc_run_74_78_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_4 : PLift (cut 74 78 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_78_4 : cut 74 78 20 5 = true := vizMemCalc_run_74_78_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_78_5 : PLift (rest 74 78 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_78_5 : rest 74 78 25 = true := vizMemCalc_run_74_78_5.down
theorem row_74_78 : Rows 74 78 79 := single (bind run_74_78_0 (bind run_74_78_1 (bind run_74_78_2 (bind run_74_78_3 (bind run_74_78_4 run_74_78_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_130_0 : PLift (rest 74 130 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_130_0 : rest 74 130 0 = true := vizMemCalc_run_74_130_0.down
theorem row_74_130 : Rows 74 130 131 := single run_74_130_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_26_0 : PLift (cut 75 26 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_26_0 : cut 75 26 0 29 = true := vizMemCalc_run_75_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_26_1 : PLift (rest 75 26 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_26_1 : rest 75 26 29 = true := vizMemCalc_run_75_26_1.down
theorem row_75_26 : Rows 75 26 27 := single (bind run_75_26_0 run_75_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_43_0 : PLift (cut 75 43 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_43_0 : cut 75 43 0 21 = true := vizMemCalc_run_75_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_43_1 : PLift (cut 75 43 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_43_1 : cut 75 43 21 12 = true := vizMemCalc_run_75_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_43_2 : PLift (rest 75 43 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_43_2 : rest 75 43 33 = true := vizMemCalc_run_75_43_2.down
theorem row_75_43 : Rows 75 43 44 := single (bind run_75_43_0 (bind run_75_43_1 run_75_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_34_0 : PLift (cut 76 34 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_34_0 : cut 76 34 0 14 = true := vizMemCalc_run_76_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_34_1 : PLift (cut 76 34 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_34_1 : cut 76 34 14 13 = true := vizMemCalc_run_76_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_34_2 : PLift (cut 76 34 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_34_2 : cut 76 34 27 5 = true := vizMemCalc_run_76_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_34_3 : PLift (cut 76 34 32 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_34_3 : cut 76 34 32 8 = true := vizMemCalc_run_76_34_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_34_4 : PLift (rest 76 34 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_34_4 : rest 76 34 40 = true := vizMemCalc_run_76_34_4.down
theorem row_76_34 : Rows 76 34 35 := single (bind run_76_34_0 (bind run_76_34_1 (bind run_76_34_2 (bind run_76_34_3 run_76_34_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_5_0 : PLift (cut 78 5 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_5_0 : cut 78 5 0 5 = true := vizMemCalc_run_78_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_5_1 : PLift (rest 78 5 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_5_1 : rest 78 5 5 = true := vizMemCalc_run_78_5_1.down
theorem row_78_5 : Rows 78 5 6 := single (bind run_78_5_0 run_78_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_70 : PLift (many 79 70 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_70 : many 79 70 2 = true := vizMemCalc_run_79_70.down
theorem row_79_70 : Rows 79 70 72 := block run_79_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_4 : PLift (many 80 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_4 : many 80 4 2 = true := vizMemCalc_run_80_4.down
theorem row_80_4 : Rows 80 4 6 := block run_80_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_25_0 : PLift (cut 80 25 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_25_0 : cut 80 25 0 12 = true := vizMemCalc_run_80_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_25_1 : PLift (cut 80 25 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_25_1 : cut 80 25 12 12 = true := vizMemCalc_run_80_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_25_2 : PLift (rest 80 25 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_25_2 : rest 80 25 24 = true := vizMemCalc_run_80_25_2.down
theorem row_80_25 : Rows 80 25 26 := single (bind run_80_25_0 (bind run_80_25_1 run_80_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_27_0 : PLift (cut 80 27 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_27_0 : cut 80 27 0 13 = true := vizMemCalc_run_80_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_27_1 : PLift (cut 80 27 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_27_1 : cut 80 27 13 6 = true := vizMemCalc_run_80_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_27_2 : PLift (cut 80 27 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_27_2 : cut 80 27 19 7 = true := vizMemCalc_run_80_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_27_3 : PLift (cut 80 27 26 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_27_3 : cut 80 27 26 7 = true := vizMemCalc_run_80_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_27_4 : PLift (rest 80 27 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_27_4 : rest 80 27 33 = true := vizMemCalc_run_80_27_4.down
theorem row_80_27 : Rows 80 27 28 := single (bind run_80_27_0 (bind run_80_27_1 (bind run_80_27_2 (bind run_80_27_3 run_80_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_8 : PLift (many 82 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_8 : many 82 8 2 = true := vizMemCalc_run_82_8.down
theorem row_82_8 : Rows 82 8 10 := block run_82_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_115_0 : PLift (rest 82 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_115_0 : rest 82 115 0 = true := vizMemCalc_run_82_115_0.down
theorem row_82_115 : Rows 82 115 116 := single run_82_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_117 : PLift (many 82 117 26 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_117 : many 82 117 26 = true := vizMemCalc_run_82_117.down
theorem row_82_117 : Rows 82 117 143 := block run_82_117

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_42_0 : PLift (cut 89 42 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_42_0 : cut 89 42 0 20 = true := vizMemCalc_run_89_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_42_1 : PLift (cut 89 42 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_42_1 : cut 89 42 20 12 = true := vizMemCalc_run_89_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_42_2 : PLift (rest 89 42 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_42_2 : rest 89 42 32 = true := vizMemCalc_run_89_42_2.down
theorem row_89_42 : Rows 89 42 43 := single (bind run_89_42_0 (bind run_89_42_1 run_89_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_72_0 : PLift (rest 90 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_72_0 : rest 90 72 0 = true := vizMemCalc_run_90_72_0.down
theorem row_90_72 : Rows 90 72 73 := single run_90_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_42_0 : PLift (cut 101 42 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_42_0 : cut 101 42 0 9 = true := vizMemCalc_run_101_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_42_1 : PLift (cut 101 42 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_42_1 : cut 101 42 9 7 = true := vizMemCalc_run_101_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_42_2 : PLift (cut 101 42 16 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_42_2 : cut 101 42 16 8 = true := vizMemCalc_run_101_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_42_3 : PLift (cut 101 42 24 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_42_3 : cut 101 42 24 2 = true := vizMemCalc_run_101_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_42_4 : PLift (rest 101 42 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_42_4 : rest 101 42 26 = true := vizMemCalc_run_101_42_4.down
theorem row_101_42 : Rows 101 42 43 := single (bind run_101_42_0 (bind run_101_42_1 (bind run_101_42_2 (bind run_101_42_3 run_101_42_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_80_0 : PLift (cut 101 80 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_80_0 : cut 101 80 0 9 = true := vizMemCalc_run_101_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_80_1 : PLift (cut 101 80 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_80_1 : cut 101 80 9 6 = true := vizMemCalc_run_101_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_80_2 : PLift (rest 101 80 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_80_2 : rest 101 80 15 = true := vizMemCalc_run_101_80_2.down
theorem row_101_80 : Rows 101 80 81 := single (bind run_101_80_0 (bind run_101_80_1 run_101_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_105_0 : PLift (cut 101 105 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_105_0 : cut 101 105 0 9 = true := vizMemCalc_run_101_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_105_1 : PLift (rest 101 105 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_105_1 : rest 101 105 9 = true := vizMemCalc_run_101_105_1.down
theorem row_101_105 : Rows 101 105 106 := single (bind run_101_105_0 run_101_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_0_0 : PLift (cut 102 0 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_0_0 : cut 102 0 0 15 = true := vizMemCalc_run_102_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_0_1 : PLift (rest 102 0 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_0_1 : rest 102 0 15 = true := vizMemCalc_run_102_0_1.down
theorem row_102_0 : Rows 102 0 1 := single (bind run_102_0_0 run_102_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_94_0 : PLift (rest 102 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_94_0 : rest 102 94 0 = true := vizMemCalc_run_102_94_0.down
theorem row_102_94 : Rows 102 94 95 := single run_102_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_38 : PLift (many 107 38 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_38 : many 107 38 5 = true := vizMemCalc_run_107_38.down
theorem row_107_38 : Rows 107 38 43 := block run_107_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_31_0 : PLift (rest 109 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_31_0 : rest 109 31 0 = true := vizMemCalc_run_109_31_0.down
theorem row_109_31 : Rows 109 31 32 := single run_109_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_65 : PLift (many 109 65 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_65 : many 109 65 4 = true := vizMemCalc_run_109_65.down
theorem row_109_65 : Rows 109 65 69 := block run_109_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_23 : PLift (many 115 23 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_23 : many 115 23 2 = true := vizMemCalc_run_115_23.down
theorem row_115_23 : Rows 115 23 25 := block run_115_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_14_0 : PLift (cut 118 14 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_14_0 : cut 118 14 0 21 = true := vizMemCalc_run_118_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_14_1 : PLift (rest 118 14 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_14_1 : rest 118 14 21 = true := vizMemCalc_run_118_14_1.down
theorem row_118_14 : Rows 118 14 15 := single (bind run_118_14_0 run_118_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_97_0 : PLift (cut 118 97 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_97_0 : cut 118 97 0 5 = true := vizMemCalc_run_118_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_97_1 : PLift (cut 118 97 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_97_1 : cut 118 97 5 2 = true := vizMemCalc_run_118_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_97_2 : PLift (rest 118 97 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_97_2 : rest 118 97 7 = true := vizMemCalc_run_118_97_2.down
theorem row_118_97 : Rows 118 97 98 := single (bind run_118_97_0 (bind run_118_97_1 run_118_97_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_0 : PLift (cut 119 8 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_0 : cut 119 8 0 4 = true := vizMemCalc_run_119_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_1 : PLift (cut 119 8 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_1 : cut 119 8 4 1 = true := vizMemCalc_run_119_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_2 : PLift (cut 119 8 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_2 : cut 119 8 5 1 = true := vizMemCalc_run_119_8_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_3 : PLift (cut 119 8 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_3 : cut 119 8 6 1 = true := vizMemCalc_run_119_8_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_4 : PLift (cut 119 8 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_4 : cut 119 8 7 8 = true := vizMemCalc_run_119_8_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_5 : PLift (cut 119 8 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_5 : cut 119 8 15 1 = true := vizMemCalc_run_119_8_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_6 : PLift (cut 119 8 16 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_6 : cut 119 8 16 3 = true := vizMemCalc_run_119_8_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_7 : PLift (cut 119 8 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_7 : cut 119 8 19 12 = true := vizMemCalc_run_119_8_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_8 : PLift (cut 119 8 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_8_8 : cut 119 8 31 4 = true := vizMemCalc_run_119_8_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_8_9 : PLift (rest 119 8 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_8_9 : rest 119 8 35 = true := vizMemCalc_run_119_8_9.down
theorem row_119_8 : Rows 119 8 9 := single (bind run_119_8_0 (bind run_119_8_1 (bind run_119_8_2 (bind run_119_8_3 (bind run_119_8_4 (bind run_119_8_5 (bind run_119_8_6 (bind run_119_8_7 (bind run_119_8_8 run_119_8_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_48_0 : PLift (cut 119 48 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_48_0 : cut 119 48 0 21 = true := vizMemCalc_run_119_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_48_1 : PLift (cut 119 48 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_48_1 : cut 119 48 21 12 = true := vizMemCalc_run_119_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_48_2 : PLift (rest 119 48 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_48_2 : rest 119 48 33 = true := vizMemCalc_run_119_48_2.down
theorem row_119_48 : Rows 119 48 49 := single (bind run_119_48_0 (bind run_119_48_1 run_119_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_71_0 : PLift (cut 119 71 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_71_0 : cut 119 71 0 4 = true := vizMemCalc_run_119_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_71_1 : PLift (cut 119 71 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_71_1 : cut 119 71 4 9 = true := vizMemCalc_run_119_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_71_2 : PLift (cut 119 71 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_71_2 : cut 119 71 13 4 = true := vizMemCalc_run_119_71_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_71_3 : PLift (rest 119 71 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_71_3 : rest 119 71 17 = true := vizMemCalc_run_119_71_3.down
theorem row_119_71 : Rows 119 71 72 := single (bind run_119_71_0 (bind run_119_71_1 (bind run_119_71_2 run_119_71_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_53_0 : PLift (cut 122 53 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_53_0 : cut 122 53 0 15 = true := vizMemCalc_run_122_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_53_1 : PLift (rest 122 53 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_53_1 : rest 122 53 15 = true := vizMemCalc_run_122_53_1.down
theorem row_122_53 : Rows 122 53 54 := single (bind run_122_53_0 run_122_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_99_0 : PLift (rest 122 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_99_0 : rest 122 99 0 = true := vizMemCalc_run_122_99_0.down
theorem row_122_99 : Rows 122 99 100 := single run_122_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_7_0 : PLift (cut 123 7 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_7_0 : cut 123 7 0 2 = true := vizMemCalc_run_123_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_7_1 : PLift (cut 123 7 2 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_7_1 : cut 123 7 2 4 = true := vizMemCalc_run_123_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_7_2 : PLift (rest 123 7 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_7_2 : rest 123 7 6 = true := vizMemCalc_run_123_7_2.down
theorem row_123_7 : Rows 123 7 8 := single (bind run_123_7_0 (bind run_123_7_1 run_123_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_35_0 : PLift (cut 125 35 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_35_0 : cut 125 35 0 25 = true := vizMemCalc_run_125_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_35_1 : PLift (rest 125 35 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_35_1 : rest 125 35 25 = true := vizMemCalc_run_125_35_1.down
theorem row_125_35 : Rows 125 35 36 := single (bind run_125_35_0 run_125_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_62_0 : PLift (cut 125 62 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_62_0 : cut 125 62 0 15 = true := vizMemCalc_run_125_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_62_1 : PLift (cut 125 62 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_62_1 : cut 125 62 15 12 = true := vizMemCalc_run_125_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_62_2 : PLift (cut 125 62 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_62_2 : cut 125 62 27 13 = true := vizMemCalc_run_125_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_62_3 : PLift (rest 125 62 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_62_3 : rest 125 62 40 = true := vizMemCalc_run_125_62_3.down
theorem row_125_62 : Rows 125 62 63 := single (bind run_125_62_0 (bind run_125_62_1 (bind run_125_62_2 run_125_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_87_0 : PLift (cut 125 87 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_87_0 : cut 125 87 0 17 = true := vizMemCalc_run_125_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_87_1 : PLift (rest 125 87 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_87_1 : rest 125 87 17 = true := vizMemCalc_run_125_87_1.down
theorem row_125_87 : Rows 125 87 88 := single (bind run_125_87_0 run_125_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_51_0 : PLift (cut 127 51 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_51_0 : cut 127 51 0 12 = true := vizMemCalc_run_127_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_51_1 : PLift (cut 127 51 12 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_51_1 : cut 127 51 12 13 = true := vizMemCalc_run_127_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_51_2 : PLift (rest 127 51 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_51_2 : rest 127 51 25 = true := vizMemCalc_run_127_51_2.down
theorem row_127_51 : Rows 127 51 52 := single (bind run_127_51_0 (bind run_127_51_1 run_127_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_9_0 : PLift (rest 128 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_9_0 : rest 128 9 0 = true := vizMemCalc_run_128_9_0.down
theorem row_128_9 : Rows 128 9 10 := single run_128_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_30_0 : PLift (cut 129 30 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_30_0 : cut 129 30 0 22 = true := vizMemCalc_run_129_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_30_1 : PLift (rest 129 30 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_30_1 : rest 129 30 22 = true := vizMemCalc_run_129_30_1.down
theorem row_129_30 : Rows 129 30 31 := single (bind run_129_30_0 run_129_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_63_0 : PLift (cut 129 63 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_63_0 : cut 129 63 0 8 = true := vizMemCalc_run_129_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_63_1 : PLift (cut 129 63 8 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_63_1 : cut 129 63 8 8 = true := vizMemCalc_run_129_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_63_2 : PLift (rest 129 63 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_63_2 : rest 129 63 16 = true := vizMemCalc_run_129_63_2.down
theorem row_129_63 : Rows 129 63 64 := single (bind run_129_63_0 (bind run_129_63_1 run_129_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_110_0 : PLift (rest 129 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_110_0 : rest 129 110 0 = true := vizMemCalc_run_129_110_0.down
theorem row_129_110 : Rows 129 110 111 := single run_129_110_0


end KTen.SupportBatch
