import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_2_0 : PLift (cut 6 2 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_2_0 : cut 6 2 0 6 = true := vizMemCalc_run_6_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_2_1 : PLift (cut 6 2 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_2_1 : cut 6 2 6 2 = true := vizMemCalc_run_6_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_2_2 : PLift (rest 6 2 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_2_2 : rest 6 2 8 = true := vizMemCalc_run_6_2_2.down
theorem row_6_2 : Rows 6 2 3 := single (bind run_6_2_0 (bind run_6_2_1 run_6_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_15_0 : PLift (cut 21 15 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_21_15_0 : cut 21 15 0 4 = true := vizMemCalc_run_21_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_15_1 : PLift (rest 21 15 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_15_1 : rest 21 15 4 = true := vizMemCalc_run_21_15_1.down
theorem row_21_15 : Rows 21 15 16 := single (bind run_21_15_0 run_21_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_18_0 : PLift (cut 23 18 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_18_0 : cut 23 18 0 18 = true := vizMemCalc_run_23_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_18_1 : PLift (rest 23 18 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_18_1 : rest 23 18 18 = true := vizMemCalc_run_23_18_1.down
theorem row_23_18 : Rows 23 18 19 := single (bind run_23_18_0 run_23_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_29_0 : PLift (cut 25 29 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_29_0 : cut 25 29 0 11 = true := vizMemCalc_run_25_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_29_1 : PLift (rest 25 29 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_29_1 : rest 25 29 11 = true := vizMemCalc_run_25_29_1.down
theorem row_25_29 : Rows 25 29 30 := single (bind run_25_29_0 run_25_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_19_0 : PLift (cut 26 19 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_19_0 : cut 26 19 0 9 = true := vizMemCalc_run_26_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_19_1 : PLift (rest 26 19 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_19_1 : rest 26 19 9 = true := vizMemCalc_run_26_19_1.down
theorem row_26_19 : Rows 26 19 20 := single (bind run_26_19_0 run_26_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_27_0 : PLift (cut 47 27 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_27_0 : cut 47 27 0 11 = true := vizMemCalc_run_47_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_27_1 : PLift (cut 47 27 11 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_27_1 : cut 47 27 11 13 = true := vizMemCalc_run_47_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_27_2 : PLift (rest 47 27 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_27_2 : rest 47 27 24 = true := vizMemCalc_run_47_27_2.down
theorem row_47_27 : Rows 47 27 28 := single (bind run_47_27_0 (bind run_47_27_1 run_47_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_51_0 : PLift (cut 47 51 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_51_0 : cut 47 51 0 26 = true := vizMemCalc_run_47_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_51_1 : PLift (rest 47 51 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_51_1 : rest 47 51 26 = true := vizMemCalc_run_47_51_1.down
theorem row_47_51 : Rows 47 51 52 := single (bind run_47_51_0 run_47_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_32_0 : PLift (cut 48 32 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_32_0 : cut 48 32 0 20 = true := vizMemCalc_run_48_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_32_1 : PLift (rest 48 32 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_32_1 : rest 48 32 20 = true := vizMemCalc_run_48_32_1.down
theorem row_48_32 : Rows 48 32 33 := single (bind run_48_32_0 run_48_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_75_0 : PLift (cut 48 75 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_75_0 : cut 48 75 0 9 = true := vizMemCalc_run_48_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_75_1 : PLift (cut 48 75 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_75_1 : cut 48 75 9 6 = true := vizMemCalc_run_48_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_75_2 : PLift (rest 48 75 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_75_2 : rest 48 75 15 = true := vizMemCalc_run_48_75_2.down
theorem row_48_75 : Rows 48 75 76 := single (bind run_48_75_0 (bind run_48_75_1 run_48_75_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_107_0 : PLift (rest 48 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_107_0 : rest 48 107 0 = true := vizMemCalc_run_48_107_0.down
theorem row_48_107 : Rows 48 107 108 := single run_48_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_80_0 : PLift (cut 49 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_80_0 : cut 49 80 0 11 = true := vizMemCalc_run_49_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_80_1 : PLift (cut 49 80 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_80_1 : cut 49 80 11 10 = true := vizMemCalc_run_49_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_80_2 : PLift (rest 49 80 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_80_2 : rest 49 80 21 = true := vizMemCalc_run_49_80_2.down
theorem row_49_80 : Rows 49 80 81 := single (bind run_49_80_0 (bind run_49_80_1 run_49_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_97 : PLift (many 49 97 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_49_97 : many 49 97 6 = true := vizMemCalc_run_49_97.down
theorem row_49_97 : Rows 49 97 103 := block run_49_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_0 : PLift (cut 50 49 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_0 : cut 50 49 0 4 = true := vizMemCalc_run_50_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_1 : PLift (cut 50 49 4 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_1 : cut 50 49 4 6 = true := vizMemCalc_run_50_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_2 : PLift (cut 50 49 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_2 : cut 50 49 10 5 = true := vizMemCalc_run_50_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_3 : PLift (cut 50 49 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_3 : cut 50 49 15 7 = true := vizMemCalc_run_50_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_4 : PLift (cut 50 49 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_4 : cut 50 49 22 11 = true := vizMemCalc_run_50_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_5 : PLift (cut 50 49 33 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_5 : cut 50 49 33 6 = true := vizMemCalc_run_50_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_6 : PLift (cut 50 49 39 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_49_6 : cut 50 49 39 2 = true := vizMemCalc_run_50_49_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_49_7 : PLift (rest 50 49 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_49_7 : rest 50 49 41 = true := vizMemCalc_run_50_49_7.down
theorem row_50_49 : Rows 50 49 50 := single (bind run_50_49_0 (bind run_50_49_1 (bind run_50_49_2 (bind run_50_49_3 (bind run_50_49_4 (bind run_50_49_5 (bind run_50_49_6 run_50_49_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_0 : PLift (cut 52 55 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_0 : cut 52 55 0 11 = true := vizMemCalc_run_52_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_1 : PLift (cut 52 55 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_1 : cut 52 55 11 8 = true := vizMemCalc_run_52_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_2 : PLift (cut 52 55 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_2 : cut 52 55 19 4 = true := vizMemCalc_run_52_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_3 : PLift (cut 52 55 23 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_3 : cut 52 55 23 1 = true := vizMemCalc_run_52_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_4 : PLift (cut 52 55 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_4 : cut 52 55 24 9 = true := vizMemCalc_run_52_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_5 : PLift (cut 52 55 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_5 : cut 52 55 33 4 = true := vizMemCalc_run_52_55_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_6 : PLift (cut 52 55 37 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_55_6 : cut 52 55 37 6 = true := vizMemCalc_run_52_55_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_55_7 : PLift (rest 52 55 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_55_7 : rest 52 55 43 = true := vizMemCalc_run_52_55_7.down
theorem row_52_55 : Rows 52 55 56 := single (bind run_52_55_0 (bind run_52_55_1 (bind run_52_55_2 (bind run_52_55_3 (bind run_52_55_4 (bind run_52_55_5 (bind run_52_55_6 run_52_55_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_58_0 : PLift (rest 54 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_58_0 : rest 54 58 0 = true := vizMemCalc_run_54_58_0.down
theorem row_54_58 : Rows 54 58 59 := single run_54_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_3_0 : PLift (cut 55 3 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_3_0 : cut 55 3 0 11 = true := vizMemCalc_run_55_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_3_1 : PLift (cut 55 3 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_3_1 : cut 55 3 11 4 = true := vizMemCalc_run_55_3_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_3_2 : PLift (rest 55 3 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_3_2 : rest 55 3 15 = true := vizMemCalc_run_55_3_2.down
theorem row_55_3 : Rows 55 3 4 := single (bind run_55_3_0 (bind run_55_3_1 run_55_3_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_71 : PLift (many 55 71 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_71 : many 55 71 4 = true := vizMemCalc_run_55_71.down
theorem row_55_71 : Rows 55 71 75 := block run_55_71

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_21_0 : PLift (cut 58 21 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_21_0 : cut 58 21 0 13 = true := vizMemCalc_run_58_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_21_1 : PLift (cut 58 21 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_21_1 : cut 58 21 13 11 = true := vizMemCalc_run_58_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_21_2 : PLift (rest 58 21 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_21_2 : rest 58 21 24 = true := vizMemCalc_run_58_21_2.down
theorem row_58_21 : Rows 58 21 22 := single (bind run_58_21_0 (bind run_58_21_1 run_58_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_38_0 : PLift (rest 58 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_38_0 : rest 58 38 0 = true := vizMemCalc_run_58_38_0.down
theorem row_58_38 : Rows 58 38 39 := single run_58_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_110_0 : PLift (cut 58 110 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_110_0 : cut 58 110 0 7 = true := vizMemCalc_run_58_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_110_1 : PLift (rest 58 110 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_110_1 : rest 58 110 7 = true := vizMemCalc_run_58_110_1.down
theorem row_58_110 : Rows 58 110 111 := single (bind run_58_110_0 run_58_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_85_0 : PLift (cut 59 85 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_85_0 : cut 59 85 0 19 = true := vizMemCalc_run_59_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_85_1 : PLift (rest 59 85 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_85_1 : rest 59 85 19 = true := vizMemCalc_run_59_85_1.down
theorem row_59_85 : Rows 59 85 86 := single (bind run_59_85_0 run_59_85_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_37 : PLift (many 62 37 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_37 : many 62 37 3 = true := vizMemCalc_run_62_37.down
theorem row_62_37 : Rows 62 37 40 := block run_62_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_12 : PLift (many 66 12 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_12 : many 66 12 3 = true := vizMemCalc_run_66_12.down
theorem row_66_12 : Rows 66 12 15 := block run_66_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_0_0 : PLift (cut 69 0 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_0_0 : cut 69 0 0 12 = true := vizMemCalc_run_69_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_0_1 : PLift (rest 69 0 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_0_1 : rest 69 0 12 = true := vizMemCalc_run_69_0_1.down
theorem row_69_0 : Rows 69 0 1 := single (bind run_69_0_0 run_69_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_103_0 : PLift (rest 69 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_103_0 : rest 69 103 0 = true := vizMemCalc_run_69_103_0.down
theorem row_69_103 : Rows 69 103 104 := single run_69_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_32_0 : PLift (rest 70 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_32_0 : rest 70 32 0 = true := vizMemCalc_run_70_32_0.down
theorem row_70_32 : Rows 70 32 33 := single run_70_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_66_0 : PLift (cut 70 66 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_66_0 : cut 70 66 0 9 = true := vizMemCalc_run_70_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_66_1 : PLift (rest 70 66 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_66_1 : rest 70 66 9 = true := vizMemCalc_run_70_66_1.down
theorem row_70_66 : Rows 70 66 67 := single (bind run_70_66_0 run_70_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_110_0 : PLift (rest 70 110 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_110_0 : rest 70 110 0 = true := vizMemCalc_run_70_110_0.down
theorem row_70_110 : Rows 70 110 111 := single run_70_110_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_58_0 : PLift (cut 71 58 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_58_0 : cut 71 58 0 6 = true := vizMemCalc_run_71_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_58_1 : PLift (cut 71 58 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_58_1 : cut 71 58 6 10 = true := vizMemCalc_run_71_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_58_2 : PLift (cut 71 58 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_58_2 : cut 71 58 16 14 = true := vizMemCalc_run_71_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_58_3 : PLift (rest 71 58 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_58_3 : rest 71 58 30 = true := vizMemCalc_run_71_58_3.down
theorem row_71_58 : Rows 71 58 59 := single (bind run_71_58_0 (bind run_71_58_1 (bind run_71_58_2 run_71_58_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_37_0 : PLift (cut 72 37 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_37_0 : cut 72 37 0 10 = true := vizMemCalc_run_72_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_37_1 : PLift (cut 72 37 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_37_1 : cut 72 37 10 9 = true := vizMemCalc_run_72_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_37_2 : PLift (cut 72 37 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_37_2 : cut 72 37 19 8 = true := vizMemCalc_run_72_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_37_3 : PLift (cut 72 37 27 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_37_3 : cut 72 37 27 10 = true := vizMemCalc_run_72_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_37_4 : PLift (rest 72 37 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_37_4 : rest 72 37 37 = true := vizMemCalc_run_72_37_4.down
theorem row_72_37 : Rows 72 37 38 := single (bind run_72_37_0 (bind run_72_37_1 (bind run_72_37_2 (bind run_72_37_3 run_72_37_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_19_0 : PLift (cut 73 19 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_19_0 : cut 73 19 0 30 = true := vizMemCalc_run_73_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_19_1 : PLift (rest 73 19 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_19_1 : rest 73 19 30 = true := vizMemCalc_run_73_19_1.down
theorem row_73_19 : Rows 73 19 20 := single (bind run_73_19_0 run_73_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_36_0 : PLift (cut 73 36 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_36_0 : cut 73 36 0 24 = true := vizMemCalc_run_73_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_36_1 : PLift (cut 73 36 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_36_1 : cut 73 36 24 10 = true := vizMemCalc_run_73_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_36_2 : PLift (rest 73 36 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_36_2 : rest 73 36 34 = true := vizMemCalc_run_73_36_2.down
theorem row_73_36 : Rows 73 36 37 := single (bind run_73_36_0 (bind run_73_36_1 run_73_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_64_0 : PLift (rest 74 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_64_0 : rest 74 64 0 = true := vizMemCalc_run_74_64_0.down
theorem row_74_64 : Rows 74 64 65 := single run_74_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_31_0 : PLift (cut 75 31 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_31_0 : cut 75 31 0 14 = true := vizMemCalc_run_75_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_31_1 : PLift (cut 75 31 14 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_31_1 : cut 75 31 14 25 = true := vizMemCalc_run_75_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_31_2 : PLift (rest 75 31 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_31_2 : rest 75 31 39 = true := vizMemCalc_run_75_31_2.down
theorem row_75_31 : Rows 75 31 32 := single (bind run_75_31_0 (bind run_75_31_1 run_75_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_65_0 : PLift (rest 75 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_65_0 : rest 75 65 0 = true := vizMemCalc_run_75_65_0.down
theorem row_75_65 : Rows 75 65 66 := single run_75_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_8_0 : PLift (rest 76 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_8_0 : rest 76 8 0 = true := vizMemCalc_run_76_8_0.down
theorem row_76_8 : Rows 76 8 9 := single run_76_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_64_0 : PLift (cut 76 64 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_64_0 : cut 76 64 0 14 = true := vizMemCalc_run_76_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_64_1 : PLift (rest 76 64 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_64_1 : rest 76 64 14 = true := vizMemCalc_run_76_64_1.down
theorem row_76_64 : Rows 76 64 65 := single (bind run_76_64_0 run_76_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_130_0 : PLift (cut 76 130 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_130_0 : cut 76 130 0 8 = true := vizMemCalc_run_76_130_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_130_1 : PLift (rest 76 130 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_130_1 : rest 76 130 8 = true := vizMemCalc_run_76_130_1.down
theorem row_76_130 : Rows 76 130 131 := single (bind run_76_130_0 run_76_130_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_27_0 : PLift (rest 78 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_27_0 : rest 78 27 0 = true := vizMemCalc_run_78_27_0.down
theorem row_78_27 : Rows 78 27 28 := single run_78_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_28_0 : PLift (rest 78 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_28_0 : rest 78 28 0 = true := vizMemCalc_run_78_28_0.down
theorem row_78_28 : Rows 78 28 29 := single run_78_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_21_0 : PLift (rest 79 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_21_0 : rest 79 21 0 = true := vizMemCalc_run_79_21_0.down
theorem row_79_21 : Rows 79 21 22 := single run_79_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_46_0 : PLift (rest 79 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_46_0 : rest 79 46 0 = true := vizMemCalc_run_79_46_0.down
theorem row_79_46 : Rows 79 46 47 := single run_79_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_8 : PLift (many 81 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_8 : many 81 8 2 = true := vizMemCalc_run_81_8.down
theorem row_81_8 : Rows 81 8 10 := block run_81_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_69 : PLift (many 81 69 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_69 : many 81 69 2 = true := vizMemCalc_run_81_69.down
theorem row_81_69 : Rows 81 69 71 := block run_81_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_76_0 : PLift (cut 82 76 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_76_0 : cut 82 76 0 3 = true := vizMemCalc_run_82_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_76_1 : PLift (cut 82 76 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_76_1 : cut 82 76 3 3 = true := vizMemCalc_run_82_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_76_2 : PLift (cut 82 76 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_76_2 : cut 82 76 6 4 = true := vizMemCalc_run_82_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_76_3 : PLift (rest 82 76 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_76_3 : rest 82 76 10 = true := vizMemCalc_run_82_76_3.down
theorem row_82_76 : Rows 82 76 77 := single (bind run_82_76_0 (bind run_82_76_1 (bind run_82_76_2 run_82_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_0 : PLift (cut 84 34 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_34_0 : cut 84 34 0 10 = true := vizMemCalc_run_84_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_1 : PLift (cut 84 34 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_34_1 : cut 84 34 10 7 = true := vizMemCalc_run_84_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_2 : PLift (cut 84 34 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_34_2 : cut 84 34 17 5 = true := vizMemCalc_run_84_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_3 : PLift (cut 84 34 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_34_3 : cut 84 34 22 8 = true := vizMemCalc_run_84_34_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_4 : PLift (cut 84 34 30 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_34_4 : cut 84 34 30 4 = true := vizMemCalc_run_84_34_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_34_5 : PLift (rest 84 34 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_34_5 : rest 84 34 34 = true := vizMemCalc_run_84_34_5.down
theorem row_84_34 : Rows 84 34 35 := single (bind run_84_34_0 (bind run_84_34_1 (bind run_84_34_2 (bind run_84_34_3 (bind run_84_34_4 run_84_34_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_93_0 : PLift (cut 84 93 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_93_0 : cut 84 93 0 7 = true := vizMemCalc_run_84_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_93_1 : PLift (rest 84 93 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_93_1 : rest 84 93 7 = true := vizMemCalc_run_84_93_1.down
theorem row_84_93 : Rows 84 93 94 := single (bind run_84_93_0 run_84_93_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_11 : PLift (many 86 11 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_11 : many 86 11 4 = true := vizMemCalc_run_86_11.down
theorem row_86_11 : Rows 86 11 15 := block run_86_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_61_0 : PLift (rest 86 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_61_0 : rest 86 61 0 = true := vizMemCalc_run_86_61_0.down
theorem row_86_61 : Rows 86 61 62 := single run_86_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_56_0 : PLift (cut 87 56 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_56_0 : cut 87 56 0 17 = true := vizMemCalc_run_87_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_56_1 : PLift (cut 87 56 17 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_56_1 : cut 87 56 17 16 = true := vizMemCalc_run_87_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_56_2 : PLift (cut 87 56 33 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_56_2 : cut 87 56 33 5 = true := vizMemCalc_run_87_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_56_3 : PLift (rest 87 56 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_56_3 : rest 87 56 38 = true := vizMemCalc_run_87_56_3.down
theorem row_87_56 : Rows 87 56 57 := single (bind run_87_56_0 (bind run_87_56_1 (bind run_87_56_2 run_87_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_13_0 : PLift (cut 89 13 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_13_0 : cut 89 13 0 8 = true := vizMemCalc_run_89_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_13_1 : PLift (cut 89 13 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_13_1 : cut 89 13 8 6 = true := vizMemCalc_run_89_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_13_2 : PLift (rest 89 13 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_13_2 : rest 89 13 14 = true := vizMemCalc_run_89_13_2.down
theorem row_89_13 : Rows 89 13 14 := single (bind run_89_13_0 (bind run_89_13_1 run_89_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_97_0 : PLift (cut 89 97 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_97_0 : cut 89 97 0 6 = true := vizMemCalc_run_89_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_97_1 : PLift (cut 89 97 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_97_1 : cut 89 97 6 5 = true := vizMemCalc_run_89_97_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_97_2 : PLift (rest 89 97 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_97_2 : rest 89 97 11 = true := vizMemCalc_run_89_97_2.down
theorem row_89_97 : Rows 89 97 98 := single (bind run_89_97_0 (bind run_89_97_1 run_89_97_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_69_0 : PLift (cut 90 69 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_69_0 : cut 90 69 0 15 = true := vizMemCalc_run_90_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_69_1 : PLift (rest 90 69 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_69_1 : rest 90 69 15 = true := vizMemCalc_run_90_69_1.down
theorem row_90_69 : Rows 90 69 70 := single (bind run_90_69_0 run_90_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_87_0 : PLift (cut 90 87 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_87_0 : cut 90 87 0 22 = true := vizMemCalc_run_90_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_87_1 : PLift (rest 90 87 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_87_1 : rest 90 87 22 = true := vizMemCalc_run_90_87_1.down
theorem row_90_87 : Rows 90 87 88 := single (bind run_90_87_0 run_90_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_77_0 : PLift (cut 97 77 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_77_0 : cut 97 77 0 9 = true := vizMemCalc_run_97_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_77_1 : PLift (rest 97 77 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_77_1 : rest 97 77 9 = true := vizMemCalc_run_97_77_1.down
theorem row_97_77 : Rows 97 77 78 := single (bind run_97_77_0 run_97_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_79_0 : PLift (cut 97 79 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_79_0 : cut 97 79 0 15 = true := vizMemCalc_run_97_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_79_1 : PLift (rest 97 79 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_79_1 : rest 97 79 15 = true := vizMemCalc_run_97_79_1.down
theorem row_97_79 : Rows 97 79 80 := single (bind run_97_79_0 run_97_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_35_0 : PLift (cut 98 35 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_35_0 : cut 98 35 0 22 = true := vizMemCalc_run_98_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_35_1 : PLift (cut 98 35 22 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_35_1 : cut 98 35 22 17 = true := vizMemCalc_run_98_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_35_2 : PLift (rest 98 35 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_35_2 : rest 98 35 39 = true := vizMemCalc_run_98_35_2.down
theorem row_98_35 : Rows 98 35 36 := single (bind run_98_35_0 (bind run_98_35_1 run_98_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_4_0 : PLift (rest 100 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_4_0 : rest 100 4 0 = true := vizMemCalc_run_100_4_0.down
theorem row_100_4 : Rows 100 4 5 := single run_100_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_36_0 : PLift (cut 101 36 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_36_0 : cut 101 36 0 24 = true := vizMemCalc_run_101_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_36_1 : PLift (rest 101 36 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_36_1 : rest 101 36 24 = true := vizMemCalc_run_101_36_1.down
theorem row_101_36 : Rows 101 36 37 := single (bind run_101_36_0 run_101_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_49_0 : PLift (cut 101 49 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_49_0 : cut 101 49 0 28 = true := vizMemCalc_run_101_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_49_1 : PLift (rest 101 49 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_49_1 : rest 101 49 28 = true := vizMemCalc_run_101_49_1.down
theorem row_101_49 : Rows 101 49 50 := single (bind run_101_49_0 run_101_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_77_0 : PLift (cut 102 77 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_77_0 : cut 102 77 0 2 = true := vizMemCalc_run_102_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_77_1 : PLift (cut 102 77 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_77_1 : cut 102 77 2 3 = true := vizMemCalc_run_102_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_77_2 : PLift (cut 102 77 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_77_2 : cut 102 77 5 2 = true := vizMemCalc_run_102_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_77_3 : PLift (rest 102 77 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_77_3 : rest 102 77 7 = true := vizMemCalc_run_102_77_3.down
theorem row_102_77 : Rows 102 77 78 := single (bind run_102_77_0 (bind run_102_77_1 (bind run_102_77_2 run_102_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_87_0 : PLift (cut 102 87 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_87_0 : cut 102 87 0 8 = true := vizMemCalc_run_102_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_87_1 : PLift (cut 102 87 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_87_1 : cut 102 87 8 6 = true := vizMemCalc_run_102_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_87_2 : PLift (rest 102 87 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_87_2 : rest 102 87 14 = true := vizMemCalc_run_102_87_2.down
theorem row_102_87 : Rows 102 87 88 := single (bind run_102_87_0 (bind run_102_87_1 run_102_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_101 : PLift (many 103 101 17 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_101 : many 103 101 17 = true := vizMemCalc_run_103_101.down
theorem row_103_101 : Rows 103 101 118 := block run_103_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_26_0 : PLift (rest 104 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_26_0 : rest 104 26 0 = true := vizMemCalc_run_104_26_0.down
theorem row_104_26 : Rows 104 26 27 := single run_104_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_70_0 : PLift (cut 105 70 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_70_0 : cut 105 70 0 15 = true := vizMemCalc_run_105_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_70_1 : PLift (rest 105 70 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_70_1 : rest 105 70 15 = true := vizMemCalc_run_105_70_1.down
theorem row_105_70 : Rows 105 70 71 := single (bind run_105_70_0 run_105_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_93_0 : PLift (cut 105 93 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_93_0 : cut 105 93 0 15 = true := vizMemCalc_run_105_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_93_1 : PLift (cut 105 93 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_93_1 : cut 105 93 15 7 = true := vizMemCalc_run_105_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_93_2 : PLift (cut 105 93 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_93_2 : cut 105 93 22 4 = true := vizMemCalc_run_105_93_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_93_3 : PLift (rest 105 93 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_93_3 : rest 105 93 26 = true := vizMemCalc_run_105_93_3.down
theorem row_105_93 : Rows 105 93 94 := single (bind run_105_93_0 (bind run_105_93_1 (bind run_105_93_2 run_105_93_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_18_0 : PLift (rest 113 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_18_0 : rest 113 18 0 = true := vizMemCalc_run_113_18_0.down
theorem row_113_18 : Rows 113 18 19 := single run_113_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_59_0 : PLift (cut 118 59 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_59_0 : cut 118 59 0 8 = true := vizMemCalc_run_118_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_59_1 : PLift (cut 118 59 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_59_1 : cut 118 59 8 1 = true := vizMemCalc_run_118_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_59_2 : PLift (cut 118 59 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_59_2 : cut 118 59 9 6 = true := vizMemCalc_run_118_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_59_3 : PLift (cut 118 59 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_59_3 : cut 118 59 15 14 = true := vizMemCalc_run_118_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_59_4 : PLift (rest 118 59 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_59_4 : rest 118 59 29 = true := vizMemCalc_run_118_59_4.down
theorem row_118_59 : Rows 118 59 60 := single (bind run_118_59_0 (bind run_118_59_1 (bind run_118_59_2 (bind run_118_59_3 run_118_59_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_90_0 : PLift (rest 118 90 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_90_0 : rest 118 90 0 = true := vizMemCalc_run_118_90_0.down
theorem row_118_90 : Rows 118 90 91 := single run_118_90_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_30_0 : PLift (cut 119 30 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_30_0 : cut 119 30 0 25 = true := vizMemCalc_run_119_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_30_1 : PLift (cut 119 30 25 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_30_1 : cut 119 30 25 16 = true := vizMemCalc_run_119_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_30_2 : PLift (rest 119 30 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_30_2 : rest 119 30 41 = true := vizMemCalc_run_119_30_2.down
theorem row_119_30 : Rows 119 30 31 := single (bind run_119_30_0 (bind run_119_30_1 run_119_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_61_0 : PLift (rest 122 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_61_0 : rest 122 61 0 = true := vizMemCalc_run_122_61_0.down
theorem row_122_61 : Rows 122 61 62 := single run_122_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_0 : PLift (cut 123 35 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_35_0 : cut 123 35 0 1 = true := vizMemCalc_run_123_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_1 : PLift (cut 123 35 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_35_1 : cut 123 35 1 3 = true := vizMemCalc_run_123_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_2 : PLift (cut 123 35 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_35_2 : cut 123 35 4 1 = true := vizMemCalc_run_123_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_3 : PLift (cut 123 35 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_35_3 : cut 123 35 5 2 = true := vizMemCalc_run_123_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_4 : PLift (cut 123 35 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_35_4 : cut 123 35 7 1 = true := vizMemCalc_run_123_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_35_5 : PLift (rest 123 35 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_35_5 : rest 123 35 8 = true := vizMemCalc_run_123_35_5.down
theorem row_123_35 : Rows 123 35 36 := single (bind run_123_35_0 (bind run_123_35_1 (bind run_123_35_2 (bind run_123_35_3 (bind run_123_35_4 run_123_35_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_9_0 : PLift (cut 127 9 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_9_0 : cut 127 9 0 11 = true := vizMemCalc_run_127_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_9_1 : PLift (rest 127 9 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_9_1 : rest 127 9 11 = true := vizMemCalc_run_127_9_1.down
theorem row_127_9 : Rows 127 9 10 := single (bind run_127_9_0 run_127_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_16 : PLift (many 127 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_16 : many 127 16 2 = true := vizMemCalc_run_127_16.down
theorem row_127_16 : Rows 127 16 18 := block run_127_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_28_0 : PLift (cut 127 28 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_28_0 : cut 127 28 0 8 = true := vizMemCalc_run_127_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_28_1 : PLift (cut 127 28 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_28_1 : cut 127 28 8 6 = true := vizMemCalc_run_127_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_28_2 : PLift (cut 127 28 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_28_2 : cut 127 28 14 7 = true := vizMemCalc_run_127_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_28_3 : PLift (cut 127 28 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_28_3 : cut 127 28 21 4 = true := vizMemCalc_run_127_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_28_4 : PLift (rest 127 28 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_28_4 : rest 127 28 25 = true := vizMemCalc_run_127_28_4.down
theorem row_127_28 : Rows 127 28 29 := single (bind run_127_28_0 (bind run_127_28_1 (bind run_127_28_2 (bind run_127_28_3 run_127_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_67 : PLift (many 127 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_67 : many 127 67 2 = true := vizMemCalc_run_127_67.down
theorem row_127_67 : Rows 127 67 69 := block run_127_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_1_0 : PLift (rest 128 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_1_0 : rest 128 1 0 = true := vizMemCalc_run_128_1_0.down
theorem row_128_1 : Rows 128 1 2 := single run_128_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_114_0 : PLift (rest 129 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_114_0 : rest 129 114 0 = true := vizMemCalc_run_129_114_0.down
theorem row_129_114 : Rows 129 114 115 := single run_129_114_0


end KTen.SupportBatch
