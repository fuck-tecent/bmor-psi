import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_19 : PLift (many 21 19 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_19 : many 21 19 4 = true := vizMemCalc_run_21_19.down
theorem row_21_19 : Rows 21 19 23 := block run_21_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_25_0 : PLift (cut 22 25 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_22_25_0 : cut 22 25 0 18 = true := vizMemCalc_run_22_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_25_1 : PLift (rest 22 25 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_22_25_1 : rest 22 25 18 = true := vizMemCalc_run_22_25_1.down
theorem row_22_25 : Rows 22 25 26 := single (bind run_22_25_0 run_22_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_24_0 : PLift (cut 28 24 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_24_0 : cut 28 24 0 7 = true := vizMemCalc_run_28_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_24_1 : PLift (rest 28 24 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_24_1 : rest 28 24 7 = true := vizMemCalc_run_28_24_1.down
theorem row_28_24 : Rows 28 24 25 := single (bind run_28_24_0 run_28_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_48 : PLift (many 36 48 24 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_48 : many 36 48 24 = true := vizMemCalc_run_36_48.down
theorem row_36_48 : Rows 36 48 72 := block run_36_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_59_0 : PLift (rest 45 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_59_0 : rest 45 59 0 = true := vizMemCalc_run_45_59_0.down
theorem row_45_59 : Rows 45 59 60 := single run_45_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_14 : PLift (many 46 14 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_14 : many 46 14 3 = true := vizMemCalc_run_46_14.down
theorem row_46_14 : Rows 46 14 17 := block run_46_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_22_0 : PLift (cut 47 22 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_22_0 : cut 47 22 0 21 = true := vizMemCalc_run_47_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_22_1 : PLift (cut 47 22 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_22_1 : cut 47 22 21 1 = true := vizMemCalc_run_47_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_22_2 : PLift (rest 47 22 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_22_2 : rest 47 22 22 = true := vizMemCalc_run_47_22_2.down
theorem row_47_22 : Rows 47 22 23 := single (bind run_47_22_0 (bind run_47_22_1 run_47_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_100 : PLift (many 48 100 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_100 : many 48 100 4 = true := vizMemCalc_run_48_100.down
theorem row_48_100 : Rows 48 100 104 := block run_48_100

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_9_0 : PLift (rest 49 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_9_0 : rest 49 9 0 = true := vizMemCalc_run_49_9_0.down
theorem row_49_9 : Rows 49 9 10 := single run_49_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_35_0 : PLift (cut 49 35 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_35_0 : cut 49 35 0 23 = true := vizMemCalc_run_49_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_35_1 : PLift (cut 49 35 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_35_1 : cut 49 35 23 5 = true := vizMemCalc_run_49_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_35_2 : PLift (rest 49 35 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_35_2 : rest 49 35 28 = true := vizMemCalc_run_49_35_2.down
theorem row_49_35 : Rows 49 35 36 := single (bind run_49_35_0 (bind run_49_35_1 run_49_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_75_0 : PLift (cut 49 75 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_75_0 : cut 49 75 0 14 = true := vizMemCalc_run_49_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_75_1 : PLift (cut 49 75 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_75_1 : cut 49 75 14 1 = true := vizMemCalc_run_49_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_75_2 : PLift (cut 49 75 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_75_2 : cut 49 75 15 5 = true := vizMemCalc_run_49_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_75_3 : PLift (cut 49 75 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_75_3 : cut 49 75 20 1 = true := vizMemCalc_run_49_75_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_75_4 : PLift (rest 49 75 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_75_4 : rest 49 75 21 = true := vizMemCalc_run_49_75_4.down
theorem row_49_75 : Rows 49 75 76 := single (bind run_49_75_0 (bind run_49_75_1 (bind run_49_75_2 (bind run_49_75_3 run_49_75_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_97_0 : PLift (rest 50 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_97_0 : rest 50 97 0 = true := vizMemCalc_run_50_97_0.down
theorem row_50_97 : Rows 50 97 98 := single run_50_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_108_0 : PLift (rest 50 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_108_0 : rest 50 108 0 = true := vizMemCalc_run_50_108_0.down
theorem row_50_108 : Rows 50 108 109 := single run_50_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_7_0 : PLift (rest 51 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_7_0 : rest 51 7 0 = true := vizMemCalc_run_51_7_0.down
theorem row_51_7 : Rows 51 7 8 := single run_51_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_6_0 : PLift (rest 55 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_6_0 : rest 55 6 0 = true := vizMemCalc_run_55_6_0.down
theorem row_55_6 : Rows 55 6 7 := single run_55_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_36_0 : PLift (cut 55 36 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_36_0 : cut 55 36 0 26 = true := vizMemCalc_run_55_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_36_1 : PLift (rest 55 36 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_36_1 : rest 55 36 26 = true := vizMemCalc_run_55_36_1.down
theorem row_55_36 : Rows 55 36 37 := single (bind run_55_36_0 run_55_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_69_0 : PLift (cut 55 69 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_69_0 : cut 55 69 0 6 = true := vizMemCalc_run_55_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_69_1 : PLift (rest 55 69 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_69_1 : rest 55 69 6 = true := vizMemCalc_run_55_69_1.down
theorem row_55_69 : Rows 55 69 70 := single (bind run_55_69_0 run_55_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_19_0 : PLift (cut 58 19 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_19_0 : cut 58 19 0 17 = true := vizMemCalc_run_58_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_19_1 : PLift (rest 58 19 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_19_1 : rest 58 19 17 = true := vizMemCalc_run_58_19_1.down
theorem row_58_19 : Rows 58 19 20 := single (bind run_58_19_0 run_58_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_48_0 : PLift (cut 58 48 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_48_0 : cut 58 48 0 9 = true := vizMemCalc_run_58_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_48_1 : PLift (cut 58 48 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_48_1 : cut 58 48 9 12 = true := vizMemCalc_run_58_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_48_2 : PLift (cut 58 48 21 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_48_2 : cut 58 48 21 11 = true := vizMemCalc_run_58_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_48_3 : PLift (cut 58 48 32 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_48_3 : cut 58 48 32 3 = true := vizMemCalc_run_58_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_48_4 : PLift (rest 58 48 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_48_4 : rest 58 48 35 = true := vizMemCalc_run_58_48_4.down
theorem row_58_48 : Rows 58 48 49 := single (bind run_58_48_0 (bind run_58_48_1 (bind run_58_48_2 (bind run_58_48_3 run_58_48_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_81_0 : PLift (cut 58 81 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_81_0 : cut 58 81 0 13 = true := vizMemCalc_run_58_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_81_1 : PLift (cut 58 81 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_81_1 : cut 58 81 13 11 = true := vizMemCalc_run_58_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_81_2 : PLift (cut 58 81 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_81_2 : cut 58 81 24 4 = true := vizMemCalc_run_58_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_81_3 : PLift (rest 58 81 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_81_3 : rest 58 81 28 = true := vizMemCalc_run_58_81_3.down
theorem row_58_81 : Rows 58 81 82 := single (bind run_58_81_0 (bind run_58_81_1 (bind run_58_81_2 run_58_81_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_8_0 : PLift (cut 59 8 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_8_0 : cut 59 8 0 28 = true := vizMemCalc_run_59_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_8_1 : PLift (rest 59 8 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_8_1 : rest 59 8 28 = true := vizMemCalc_run_59_8_1.down
theorem row_59_8 : Rows 59 8 9 := single (bind run_59_8_0 run_59_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_68_0 : PLift (cut 59 68 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_68_0 : cut 59 68 0 15 = true := vizMemCalc_run_59_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_68_1 : PLift (rest 59 68 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_68_1 : rest 59 68 15 = true := vizMemCalc_run_59_68_1.down
theorem row_59_68 : Rows 59 68 69 := single (bind run_59_68_0 run_59_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_10 : PLift (many 62 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_10 : many 62 10 2 = true := vizMemCalc_run_62_10.down
theorem row_62_10 : Rows 62 10 12 := block run_62_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_12 : PLift (many 62 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_12 : many 62 12 2 = true := vizMemCalc_run_62_12.down
theorem row_62_12 : Rows 62 12 14 := block run_62_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_68_0 : PLift (cut 63 68 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_68_0 : cut 63 68 0 4 = true := vizMemCalc_run_63_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_68_1 : PLift (cut 63 68 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_68_1 : cut 63 68 4 4 = true := vizMemCalc_run_63_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_68_2 : PLift (rest 63 68 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_68_2 : rest 63 68 8 = true := vizMemCalc_run_63_68_2.down
theorem row_63_68 : Rows 63 68 69 := single (bind run_63_68_0 (bind run_63_68_1 run_63_68_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_40 : PLift (many 68 40 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_40 : many 68 40 2 = true := vizMemCalc_run_68_40.down
theorem row_68_40 : Rows 68 40 42 := block run_68_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_59_0 : PLift (rest 69 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_59_0 : rest 69 59 0 = true := vizMemCalc_run_69_59_0.down
theorem row_69_59 : Rows 69 59 60 := single run_69_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_52_0 : PLift (cut 70 52 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_52_0 : cut 70 52 0 22 = true := vizMemCalc_run_70_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_52_1 : PLift (rest 70 52 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_52_1 : rest 70 52 22 = true := vizMemCalc_run_70_52_1.down
theorem row_70_52 : Rows 70 52 53 := single (bind run_70_52_0 run_70_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_106_0 : PLift (rest 71 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_106_0 : rest 71 106 0 = true := vizMemCalc_run_71_106_0.down
theorem row_71_106 : Rows 71 106 107 := single run_71_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_75_0 : PLift (cut 72 75 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_75_0 : cut 72 75 0 13 = true := vizMemCalc_run_72_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_75_1 : PLift (cut 72 75 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_75_1 : cut 72 75 13 1 = true := vizMemCalc_run_72_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_75_2 : PLift (cut 72 75 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_75_2 : cut 72 75 14 3 = true := vizMemCalc_run_72_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_75_3 : PLift (cut 72 75 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_75_3 : cut 72 75 17 3 = true := vizMemCalc_run_72_75_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_75_4 : PLift (rest 72 75 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_75_4 : rest 72 75 20 = true := vizMemCalc_run_72_75_4.down
theorem row_72_75 : Rows 72 75 76 := single (bind run_72_75_0 (bind run_72_75_1 (bind run_72_75_2 (bind run_72_75_3 run_72_75_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_34_0 : PLift (cut 73 34 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_34_0 : cut 73 34 0 25 = true := vizMemCalc_run_73_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_34_1 : PLift (cut 73 34 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_34_1 : cut 73 34 25 18 = true := vizMemCalc_run_73_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_34_2 : PLift (rest 73 34 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_34_2 : rest 73 34 43 = true := vizMemCalc_run_73_34_2.down
theorem row_73_34 : Rows 73 34 35 := single (bind run_73_34_0 (bind run_73_34_1 run_73_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_57_0 : PLift (rest 73 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_57_0 : rest 73 57 0 = true := vizMemCalc_run_73_57_0.down
theorem row_73_57 : Rows 73 57 58 := single run_73_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_58_0 : PLift (rest 73 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_58_0 : rest 73 58 0 = true := vizMemCalc_run_73_58_0.down
theorem row_73_58 : Rows 73 58 59 := single run_73_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_117_0 : PLift (cut 73 117 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_117_0 : cut 73 117 0 2 = true := vizMemCalc_run_73_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_117_1 : PLift (cut 73 117 2 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_117_1 : cut 73 117 2 7 = true := vizMemCalc_run_73_117_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_117_2 : PLift (cut 73 117 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_117_2 : cut 73 117 9 2 = true := vizMemCalc_run_73_117_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_117_3 : PLift (rest 73 117 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_117_3 : rest 73 117 11 = true := vizMemCalc_run_73_117_3.down
theorem row_73_117 : Rows 73 117 118 := single (bind run_73_117_0 (bind run_73_117_1 (bind run_73_117_2 run_73_117_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_85_0 : PLift (cut 74 85 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_85_0 : cut 74 85 0 5 = true := vizMemCalc_run_74_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_85_1 : PLift (cut 74 85 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_85_1 : cut 74 85 5 6 = true := vizMemCalc_run_74_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_85_2 : PLift (cut 74 85 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_85_2 : cut 74 85 11 5 = true := vizMemCalc_run_74_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_85_3 : PLift (cut 74 85 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_85_3 : cut 74 85 16 5 = true := vizMemCalc_run_74_85_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_85_4 : PLift (rest 74 85 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_85_4 : rest 74 85 21 = true := vizMemCalc_run_74_85_4.down
theorem row_74_85 : Rows 74 85 86 := single (bind run_74_85_0 (bind run_74_85_1 (bind run_74_85_2 (bind run_74_85_3 run_74_85_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_115_0 : PLift (cut 74 115 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_115_0 : cut 74 115 0 9 = true := vizMemCalc_run_74_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_115_1 : PLift (rest 74 115 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_115_1 : rest 74 115 9 = true := vizMemCalc_run_74_115_1.down
theorem row_74_115 : Rows 74 115 116 := single (bind run_74_115_0 run_74_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_112_0 : PLift (rest 76 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_112_0 : rest 76 112 0 = true := vizMemCalc_run_76_112_0.down
theorem row_76_112 : Rows 76 112 113 := single run_76_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_8 : PLift (many 77 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_8 : many 77 8 2 = true := vizMemCalc_run_77_8.down
theorem row_77_8 : Rows 77 8 10 := block run_77_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_3_0 : PLift (cut 78 3 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_3_0 : cut 78 3 0 2 = true := vizMemCalc_run_78_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_3_1 : PLift (cut 78 3 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_3_1 : cut 78 3 2 1 = true := vizMemCalc_run_78_3_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_3_2 : PLift (rest 78 3 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_3_2 : rest 78 3 3 = true := vizMemCalc_run_78_3_2.down
theorem row_78_3 : Rows 78 3 4 := single (bind run_78_3_0 (bind run_78_3_1 run_78_3_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_31_0 : PLift (rest 78 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_31_0 : rest 78 31 0 = true := vizMemCalc_run_78_31_0.down
theorem row_78_31 : Rows 78 31 32 := single run_78_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_39_0 : PLift (cut 78 39 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_39_0 : cut 78 39 0 1 = true := vizMemCalc_run_78_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_39_1 : PLift (cut 78 39 1 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_39_1 : cut 78 39 1 4 = true := vizMemCalc_run_78_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_39_2 : PLift (rest 78 39 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_39_2 : rest 78 39 5 = true := vizMemCalc_run_78_39_2.down
theorem row_78_39 : Rows 78 39 40 := single (bind run_78_39_0 (bind run_78_39_1 run_78_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_105_0 : PLift (rest 80 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_105_0 : rest 80 105 0 = true := vizMemCalc_run_80_105_0.down
theorem row_80_105 : Rows 80 105 106 := single run_80_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_7_0 : PLift (cut 84 7 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_7_0 : cut 84 7 0 5 = true := vizMemCalc_run_84_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_7_1 : PLift (cut 84 7 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_7_1 : cut 84 7 5 1 = true := vizMemCalc_run_84_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_7_2 : PLift (cut 84 7 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_7_2 : cut 84 7 6 7 = true := vizMemCalc_run_84_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_7_3 : PLift (cut 84 7 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_7_3 : cut 84 7 13 5 = true := vizMemCalc_run_84_7_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_7_4 : PLift (rest 84 7 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_7_4 : rest 84 7 18 = true := vizMemCalc_run_84_7_4.down
theorem row_84_7 : Rows 84 7 8 := single (bind run_84_7_0 (bind run_84_7_1 (bind run_84_7_2 (bind run_84_7_3 run_84_7_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_41_0 : PLift (cut 84 41 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_41_0 : cut 84 41 0 17 = true := vizMemCalc_run_84_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_41_1 : PLift (cut 84 41 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_41_1 : cut 84 41 17 2 = true := vizMemCalc_run_84_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_41_2 : PLift (cut 84 41 19 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_41_2 : cut 84 41 19 11 = true := vizMemCalc_run_84_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_41_3 : PLift (cut 84 41 30 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_41_3 : cut 84 41 30 3 = true := vizMemCalc_run_84_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_41_4 : PLift (rest 84 41 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_41_4 : rest 84 41 33 = true := vizMemCalc_run_84_41_4.down
theorem row_84_41 : Rows 84 41 42 := single (bind run_84_41_0 (bind run_84_41_1 (bind run_84_41_2 (bind run_84_41_3 run_84_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_77_0 : PLift (cut 84 77 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_77_0 : cut 84 77 0 17 = true := vizMemCalc_run_84_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_77_1 : PLift (cut 84 77 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_77_1 : cut 84 77 17 1 = true := vizMemCalc_run_84_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_77_2 : PLift (rest 84 77 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_77_2 : rest 84 77 18 = true := vizMemCalc_run_84_77_2.down
theorem row_84_77 : Rows 84 77 78 := single (bind run_84_77_0 (bind run_84_77_1 run_84_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_88 : PLift (many 84 88 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_88 : many 84 88 2 = true := vizMemCalc_run_84_88.down
theorem row_84_88 : Rows 84 88 90 := block run_84_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_84_0 : PLift (rest 86 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_84_0 : rest 86 84 0 = true := vizMemCalc_run_86_84_0.down
theorem row_86_84 : Rows 86 84 85 := single run_86_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_90_0 : PLift (cut 87 90 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_90_0 : cut 87 90 0 6 = true := vizMemCalc_run_87_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_90_1 : PLift (rest 87 90 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_90_1 : rest 87 90 6 = true := vizMemCalc_run_87_90_1.down
theorem row_87_90 : Rows 87 90 91 := single (bind run_87_90_0 run_87_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_98_0 : PLift (rest 87 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_98_0 : rest 87 98 0 = true := vizMemCalc_run_87_98_0.down
theorem row_87_98 : Rows 87 98 99 := single run_87_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_45_0 : PLift (cut 89 45 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_45_0 : cut 89 45 0 18 = true := vizMemCalc_run_89_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_45_1 : PLift (rest 89 45 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_45_1 : rest 89 45 18 = true := vizMemCalc_run_89_45_1.down
theorem row_89_45 : Rows 89 45 46 := single (bind run_89_45_0 run_89_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_46_0 : PLift (cut 89 46 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_46_0 : cut 89 46 0 23 = true := vizMemCalc_run_89_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_46_1 : PLift (rest 89 46 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_46_1 : rest 89 46 23 = true := vizMemCalc_run_89_46_1.down
theorem row_89_46 : Rows 89 46 47 := single (bind run_89_46_0 run_89_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_63_0 : PLift (cut 89 63 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_63_0 : cut 89 63 0 19 = true := vizMemCalc_run_89_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_63_1 : PLift (cut 89 63 19 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_63_1 : cut 89 63 19 13 = true := vizMemCalc_run_89_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_63_2 : PLift (cut 89 63 32 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_63_2 : cut 89 63 32 1 = true := vizMemCalc_run_89_63_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_63_3 : PLift (rest 89 63 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_63_3 : rest 89 63 33 = true := vizMemCalc_run_89_63_3.down
theorem row_89_63 : Rows 89 63 64 := single (bind run_89_63_0 (bind run_89_63_1 (bind run_89_63_2 run_89_63_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_14_0 : PLift (cut 90 14 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_14_0 : cut 90 14 0 34 = true := vizMemCalc_run_90_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_14_1 : PLift (rest 90 14 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_14_1 : rest 90 14 34 = true := vizMemCalc_run_90_14_1.down
theorem row_90_14 : Rows 90 14 15 := single (bind run_90_14_0 run_90_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_0 : PLift (cut 90 30 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_0 : cut 90 30 0 9 = true := vizMemCalc_run_90_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_1 : PLift (cut 90 30 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_1 : cut 90 30 9 10 = true := vizMemCalc_run_90_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_2 : PLift (cut 90 30 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_2 : cut 90 30 19 6 = true := vizMemCalc_run_90_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_3 : PLift (cut 90 30 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_3 : cut 90 30 25 2 = true := vizMemCalc_run_90_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_4 : PLift (cut 90 30 27 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_4 : cut 90 30 27 2 = true := vizMemCalc_run_90_30_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_5 : PLift (cut 90 30 29 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_5 : cut 90 30 29 7 = true := vizMemCalc_run_90_30_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_6 : PLift (cut 90 30 36 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_6 : cut 90 30 36 4 = true := vizMemCalc_run_90_30_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_7 : PLift (cut 90 30 40 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_7 : cut 90 30 40 5 = true := vizMemCalc_run_90_30_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_8 : PLift (cut 90 30 45 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_30_8 : cut 90 30 45 5 = true := vizMemCalc_run_90_30_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_30_9 : PLift (rest 90 30 50 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_30_9 : rest 90 30 50 = true := vizMemCalc_run_90_30_9.down
theorem row_90_30 : Rows 90 30 31 := single (bind run_90_30_0 (bind run_90_30_1 (bind run_90_30_2 (bind run_90_30_3 (bind run_90_30_4 (bind run_90_30_5 (bind run_90_30_6 (bind run_90_30_7 (bind run_90_30_8 run_90_30_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_39_0 : PLift (cut 90 39 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_39_0 : cut 90 39 0 11 = true := vizMemCalc_run_90_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_39_1 : PLift (cut 90 39 11 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_39_1 : cut 90 39 11 21 = true := vizMemCalc_run_90_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_39_2 : PLift (rest 90 39 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_39_2 : rest 90 39 32 = true := vizMemCalc_run_90_39_2.down
theorem row_90_39 : Rows 90 39 40 := single (bind run_90_39_0 (bind run_90_39_1 run_90_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_32_0 : PLift (cut 97 32 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_32_0 : cut 97 32 0 14 = true := vizMemCalc_run_97_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_32_1 : PLift (cut 97 32 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_32_1 : cut 97 32 14 10 = true := vizMemCalc_run_97_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_32_2 : PLift (rest 97 32 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_32_2 : rest 97 32 24 = true := vizMemCalc_run_97_32_2.down
theorem row_97_32 : Rows 97 32 33 := single (bind run_97_32_0 (bind run_97_32_1 run_97_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_4_0 : PLift (cut 98 4 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_4_0 : cut 98 4 0 14 = true := vizMemCalc_run_98_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_4_1 : PLift (cut 98 4 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_4_1 : cut 98 4 14 8 = true := vizMemCalc_run_98_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_4_2 : PLift (rest 98 4 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_4_2 : rest 98 4 22 = true := vizMemCalc_run_98_4_2.down
theorem row_98_4 : Rows 98 4 5 := single (bind run_98_4_0 (bind run_98_4_1 run_98_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_24_0 : PLift (cut 101 24 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_24_0 : cut 101 24 0 14 = true := vizMemCalc_run_101_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_24_1 : PLift (cut 101 24 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_24_1 : cut 101 24 14 10 = true := vizMemCalc_run_101_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_24_2 : PLift (cut 101 24 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_24_2 : cut 101 24 24 7 = true := vizMemCalc_run_101_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_24_3 : PLift (rest 101 24 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_24_3 : rest 101 24 31 = true := vizMemCalc_run_101_24_3.down
theorem row_101_24 : Rows 101 24 25 := single (bind run_101_24_0 (bind run_101_24_1 (bind run_101_24_2 run_101_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_54_0 : PLift (cut 101 54 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_54_0 : cut 101 54 0 20 = true := vizMemCalc_run_101_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_54_1 : PLift (rest 101 54 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_54_1 : rest 101 54 20 = true := vizMemCalc_run_101_54_1.down
theorem row_101_54 : Rows 101 54 55 := single (bind run_101_54_0 run_101_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_58_0 : PLift (rest 101 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_58_0 : rest 101 58 0 = true := vizMemCalc_run_101_58_0.down
theorem row_101_58 : Rows 101 58 59 := single run_101_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_70_0 : PLift (rest 101 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_70_0 : rest 101 70 0 = true := vizMemCalc_run_101_70_0.down
theorem row_101_70 : Rows 101 70 71 := single run_101_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_106_0 : PLift (rest 101 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_106_0 : rest 101 106 0 = true := vizMemCalc_run_101_106_0.down
theorem row_101_106 : Rows 101 106 107 := single run_101_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_54_0 : PLift (cut 105 54 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_54_0 : cut 105 54 0 16 = true := vizMemCalc_run_105_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_54_1 : PLift (cut 105 54 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_54_1 : cut 105 54 16 11 = true := vizMemCalc_run_105_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_54_2 : PLift (cut 105 54 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_54_2 : cut 105 54 27 5 = true := vizMemCalc_run_105_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_54_3 : PLift (cut 105 54 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_54_3 : cut 105 54 32 9 = true := vizMemCalc_run_105_54_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_54_4 : PLift (rest 105 54 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_54_4 : rest 105 54 41 = true := vizMemCalc_run_105_54_4.down
theorem row_105_54 : Rows 105 54 55 := single (bind run_105_54_0 (bind run_105_54_1 (bind run_105_54_2 (bind run_105_54_3 run_105_54_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_125_0 : PLift (rest 119 125 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_125_0 : rest 119 125 0 = true := vizMemCalc_run_119_125_0.down
theorem row_119_125 : Rows 119 125 126 := single run_119_125_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_7_0 : PLift (cut 121 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_7_0 : cut 121 7 0 4 = true := vizMemCalc_run_121_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_7_1 : PLift (rest 121 7 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_7_1 : rest 121 7 4 = true := vizMemCalc_run_121_7_1.down
theorem row_121_7 : Rows 121 7 8 := single (bind run_121_7_0 run_121_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_22_0 : PLift (cut 121 22 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_22_0 : cut 121 22 0 2 = true := vizMemCalc_run_121_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_22_1 : PLift (cut 121 22 2 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_22_1 : cut 121 22 2 5 = true := vizMemCalc_run_121_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_22_2 : PLift (rest 121 22 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_22_2 : rest 121 22 7 = true := vizMemCalc_run_121_22_2.down
theorem row_121_22 : Rows 121 22 23 := single (bind run_121_22_0 (bind run_121_22_1 run_121_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_2_0 : PLift (cut 122 2 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_2_0 : cut 122 2 0 7 = true := vizMemCalc_run_122_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_2_1 : PLift (rest 122 2 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_2_1 : rest 122 2 7 = true := vizMemCalc_run_122_2_1.down
theorem row_122_2 : Rows 122 2 3 := single (bind run_122_2_0 run_122_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_50_0 : PLift (rest 122 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_50_0 : rest 122 50 0 = true := vizMemCalc_run_122_50_0.down
theorem row_122_50 : Rows 122 50 51 := single run_122_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_56_0 : PLift (cut 122 56 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_56_0 : cut 122 56 0 20 = true := vizMemCalc_run_122_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_56_1 : PLift (rest 122 56 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_56_1 : rest 122 56 20 = true := vizMemCalc_run_122_56_1.down
theorem row_122_56 : Rows 122 56 57 := single (bind run_122_56_0 run_122_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_81_0 : PLift (rest 122 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_81_0 : rest 122 81 0 = true := vizMemCalc_run_122_81_0.down
theorem row_122_81 : Rows 122 81 82 := single run_122_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_35_0 : PLift (cut 124 35 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_35_0 : cut 124 35 0 18 = true := vizMemCalc_run_124_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_35_1 : PLift (rest 124 35 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_35_1 : rest 124 35 18 = true := vizMemCalc_run_124_35_1.down
theorem row_124_35 : Rows 124 35 36 := single (bind run_124_35_0 run_124_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_31_0 : PLift (cut 125 31 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_31_0 : cut 125 31 0 32 = true := vizMemCalc_run_125_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_31_1 : PLift (rest 125 31 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_31_1 : rest 125 31 32 = true := vizMemCalc_run_125_31_1.down
theorem row_125_31 : Rows 125 31 32 := single (bind run_125_31_0 run_125_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_50_0 : PLift (cut 125 50 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_50_0 : cut 125 50 0 17 = true := vizMemCalc_run_125_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_50_1 : PLift (cut 125 50 17 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_50_1 : cut 125 50 17 16 = true := vizMemCalc_run_125_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_50_2 : PLift (rest 125 50 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_50_2 : rest 125 50 33 = true := vizMemCalc_run_125_50_2.down
theorem row_125_50 : Rows 125 50 51 := single (bind run_125_50_0 (bind run_125_50_1 run_125_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_28_0 : PLift (cut 126 28 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_28_0 : cut 126 28 0 14 = true := vizMemCalc_run_126_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_28_1 : PLift (rest 126 28 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_28_1 : rest 126 28 14 = true := vizMemCalc_run_126_28_1.down
theorem row_126_28 : Rows 126 28 29 := single (bind run_126_28_0 run_126_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_43_0 : PLift (rest 127 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_43_0 : rest 127 43 0 = true := vizMemCalc_run_127_43_0.down
theorem row_127_43 : Rows 127 43 44 := single run_127_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_31_0 : PLift (rest 128 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_31_0 : rest 128 31 0 = true := vizMemCalc_run_128_31_0.down
theorem row_128_31 : Rows 128 31 32 := single run_128_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_0 : PLift (cut 129 77 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_0 : cut 129 77 0 4 = true := vizMemCalc_run_129_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_1 : PLift (cut 129 77 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_1 : cut 129 77 4 1 = true := vizMemCalc_run_129_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_2 : PLift (cut 129 77 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_2 : cut 129 77 5 1 = true := vizMemCalc_run_129_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_3 : PLift (cut 129 77 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_3 : cut 129 77 6 1 = true := vizMemCalc_run_129_77_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_4 : PLift (cut 129 77 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_4 : cut 129 77 7 8 = true := vizMemCalc_run_129_77_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_5 : PLift (cut 129 77 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_77_5 : cut 129 77 15 5 = true := vizMemCalc_run_129_77_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_77_6 : PLift (rest 129 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_77_6 : rest 129 77 20 = true := vizMemCalc_run_129_77_6.down
theorem row_129_77 : Rows 129 77 78 := single (bind run_129_77_0 (bind run_129_77_1 (bind run_129_77_2 (bind run_129_77_3 (bind run_129_77_4 (bind run_129_77_5 run_129_77_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_93_0 : PLift (cut 129 93 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_93_0 : cut 129 93 0 20 = true := vizMemCalc_run_129_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_93_1 : PLift (cut 129 93 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_93_1 : cut 129 93 20 7 = true := vizMemCalc_run_129_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_93_2 : PLift (rest 129 93 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_93_2 : rest 129 93 27 = true := vizMemCalc_run_129_93_2.down
theorem row_129_93 : Rows 129 93 94 := single (bind run_129_93_0 (bind run_129_93_1 run_129_93_2))


end KTen.SupportBatch
