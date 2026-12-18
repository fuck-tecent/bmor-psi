import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_2_0 : PLift (cut 15 2 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_15_2_0 : cut 15 2 0 6 = true := vizMemCalc_run_15_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_2_1 : PLift (cut 15 2 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_15_2_1 : cut 15 2 6 4 = true := vizMemCalc_run_15_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_2_2 : PLift (rest 15 2 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_15_2_2 : rest 15 2 10 = true := vizMemCalc_run_15_2_2.down
theorem row_15_2 : Rows 15 2 3 := single (bind run_15_2_0 (bind run_15_2_1 run_15_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_18_0 : PLift (cut 25 18 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_18_0 : cut 25 18 0 10 = true := vizMemCalc_run_25_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_18_1 : PLift (cut 25 18 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_18_1 : cut 25 18 10 8 = true := vizMemCalc_run_25_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_18_2 : PLift (cut 25 18 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_18_2 : cut 25 18 18 5 = true := vizMemCalc_run_25_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_18_3 : PLift (cut 25 18 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_18_3 : cut 25 18 23 4 = true := vizMemCalc_run_25_18_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_18_4 : PLift (rest 25 18 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_18_4 : rest 25 18 27 = true := vizMemCalc_run_25_18_4.down
theorem row_25_18 : Rows 25 18 19 := single (bind run_25_18_0 (bind run_25_18_1 (bind run_25_18_2 (bind run_25_18_3 run_25_18_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_32_0 : PLift (rest 36 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_32_0 : rest 36 32 0 = true := vizMemCalc_run_36_32_0.down
theorem row_36_32 : Rows 36 32 33 := single run_36_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_21_0 : PLift (rest 44 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_21_0 : rest 44 21 0 = true := vizMemCalc_run_44_21_0.down
theorem row_44_21 : Rows 44 21 22 := single run_44_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_0 : PLift (cut 45 43 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_0 : cut 45 43 0 7 = true := vizMemCalc_run_45_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_1 : PLift (cut 45 43 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_1 : cut 45 43 7 8 = true := vizMemCalc_run_45_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_2 : PLift (cut 45 43 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_2 : cut 45 43 15 1 = true := vizMemCalc_run_45_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_3 : PLift (cut 45 43 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_3 : cut 45 43 16 4 = true := vizMemCalc_run_45_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_4 : PLift (cut 45 43 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_4 : cut 45 43 20 4 = true := vizMemCalc_run_45_43_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_5 : PLift (cut 45 43 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_43_5 : cut 45 43 24 4 = true := vizMemCalc_run_45_43_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_43_6 : PLift (rest 45 43 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_43_6 : rest 45 43 28 = true := vizMemCalc_run_45_43_6.down
theorem row_45_43 : Rows 45 43 44 := single (bind run_45_43_0 (bind run_45_43_1 (bind run_45_43_2 (bind run_45_43_3 (bind run_45_43_4 (bind run_45_43_5 run_45_43_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_66_0 : PLift (rest 46 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_66_0 : rest 46 66 0 = true := vizMemCalc_run_46_66_0.down
theorem row_46_66 : Rows 46 66 67 := single run_46_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_80_0 : PLift (cut 46 80 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_80_0 : cut 46 80 0 13 = true := vizMemCalc_run_46_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_80_1 : PLift (rest 46 80 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_80_1 : rest 46 80 13 = true := vizMemCalc_run_46_80_1.down
theorem row_46_80 : Rows 46 80 81 := single (bind run_46_80_0 run_46_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_97_0 : PLift (cut 46 97 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_97_0 : cut 46 97 0 7 = true := vizMemCalc_run_46_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_97_1 : PLift (rest 46 97 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_97_1 : rest 46 97 7 = true := vizMemCalc_run_46_97_1.down
theorem row_46_97 : Rows 46 97 98 := single (bind run_46_97_0 run_46_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_99 : PLift (many 46 99 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_99 : many 46 99 2 = true := vizMemCalc_run_46_99.down
theorem row_46_99 : Rows 46 99 101 := block run_46_99

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_55_0 : PLift (cut 47 55 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_55_0 : cut 47 55 0 14 = true := vizMemCalc_run_47_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_55_1 : PLift (cut 47 55 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_55_1 : cut 47 55 14 6 = true := vizMemCalc_run_47_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_55_2 : PLift (cut 47 55 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_55_2 : cut 47 55 20 11 = true := vizMemCalc_run_47_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_55_3 : PLift (cut 47 55 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_55_3 : cut 47 55 31 1 = true := vizMemCalc_run_47_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_55_4 : PLift (rest 47 55 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_55_4 : rest 47 55 32 = true := vizMemCalc_run_47_55_4.down
theorem row_47_55 : Rows 47 55 56 := single (bind run_47_55_0 (bind run_47_55_1 (bind run_47_55_2 (bind run_47_55_3 run_47_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_23_0 : PLift (cut 48 23 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_23_0 : cut 48 23 0 24 = true := vizMemCalc_run_48_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_23_1 : PLift (rest 48 23 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_23_1 : rest 48 23 24 = true := vizMemCalc_run_48_23_1.down
theorem row_48_23 : Rows 48 23 24 := single (bind run_48_23_0 run_48_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_17_0 : PLift (cut 49 17 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_17_0 : cut 49 17 0 9 = true := vizMemCalc_run_49_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_17_1 : PLift (cut 49 17 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_17_1 : cut 49 17 9 9 = true := vizMemCalc_run_49_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_17_2 : PLift (rest 49 17 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_17_2 : rest 49 17 18 = true := vizMemCalc_run_49_17_2.down
theorem row_49_17 : Rows 49 17 18 := single (bind run_49_17_0 (bind run_49_17_1 run_49_17_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_88_0 : PLift (cut 49 88 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_88_0 : cut 49 88 0 15 = true := vizMemCalc_run_49_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_88_1 : PLift (cut 49 88 15 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_88_1 : cut 49 88 15 8 = true := vizMemCalc_run_49_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_88_2 : PLift (rest 49 88 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_88_2 : rest 49 88 23 = true := vizMemCalc_run_49_88_2.down
theorem row_49_88 : Rows 49 88 89 := single (bind run_49_88_0 (bind run_49_88_1 run_49_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_16_0 : PLift (rest 50 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_16_0 : rest 50 16 0 = true := vizMemCalc_run_50_16_0.down
theorem row_50_16 : Rows 50 16 17 := single run_50_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_1_0 : PLift (rest 51 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_1_0 : rest 51 1 0 = true := vizMemCalc_run_51_1_0.down
theorem row_51_1 : Rows 51 1 2 := single run_51_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_13_0 : PLift (cut 52 13 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_13_0 : cut 52 13 0 11 = true := vizMemCalc_run_52_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_13_1 : PLift (rest 52 13 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_13_1 : rest 52 13 11 = true := vizMemCalc_run_52_13_1.down
theorem row_52_13 : Rows 52 13 14 := single (bind run_52_13_0 run_52_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_17_0 : PLift (rest 52 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_17_0 : rest 52 17 0 = true := vizMemCalc_run_52_17_0.down
theorem row_52_17 : Rows 52 17 18 := single run_52_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_0 : PLift (cut 52 82 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_82_0 : cut 52 82 0 4 = true := vizMemCalc_run_52_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_1 : PLift (cut 52 82 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_82_1 : cut 52 82 4 5 = true := vizMemCalc_run_52_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_2 : PLift (cut 52 82 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_82_2 : cut 52 82 9 7 = true := vizMemCalc_run_52_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_3 : PLift (cut 52 82 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_82_3 : cut 52 82 16 4 = true := vizMemCalc_run_52_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_4 : PLift (cut 52 82 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_82_4 : cut 52 82 20 1 = true := vizMemCalc_run_52_82_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_82_5 : PLift (rest 52 82 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_82_5 : rest 52 82 21 = true := vizMemCalc_run_52_82_5.down
theorem row_52_82 : Rows 52 82 83 := single (bind run_52_82_0 (bind run_52_82_1 (bind run_52_82_2 (bind run_52_82_3 (bind run_52_82_4 run_52_82_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_52_0 : PLift (cut 54 52 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_52_0 : cut 54 52 0 14 = true := vizMemCalc_run_54_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_52_1 : PLift (cut 54 52 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_52_1 : cut 54 52 14 8 = true := vizMemCalc_run_54_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_52_2 : PLift (cut 54 52 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_52_2 : cut 54 52 22 8 = true := vizMemCalc_run_54_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_52_3 : PLift (rest 54 52 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_52_3 : rest 54 52 30 = true := vizMemCalc_run_54_52_3.down
theorem row_54_52 : Rows 54 52 53 := single (bind run_54_52_0 (bind run_54_52_1 (bind run_54_52_2 run_54_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_81_0 : PLift (cut 54 81 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_81_0 : cut 54 81 0 9 = true := vizMemCalc_run_54_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_81_1 : PLift (cut 54 81 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_81_1 : cut 54 81 9 10 = true := vizMemCalc_run_54_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_81_2 : PLift (rest 54 81 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_81_2 : rest 54 81 19 = true := vizMemCalc_run_54_81_2.down
theorem row_54_81 : Rows 54 81 82 := single (bind run_54_81_0 (bind run_54_81_1 run_54_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_106 : PLift (many 55 106 26 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_106 : many 55 106 26 = true := vizMemCalc_run_55_106.down
theorem row_55_106 : Rows 55 106 132 := block run_55_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_82_0 : PLift (cut 58 82 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_82_0 : cut 58 82 0 11 = true := vizMemCalc_run_58_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_82_1 : PLift (cut 58 82 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_82_1 : cut 58 82 11 11 = true := vizMemCalc_run_58_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_82_2 : PLift (rest 58 82 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_82_2 : rest 58 82 22 = true := vizMemCalc_run_58_82_2.down
theorem row_58_82 : Rows 58 82 83 := single (bind run_58_82_0 (bind run_58_82_1 run_58_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_7 : PLift (many 60 7 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_7 : many 60 7 3 = true := vizMemCalc_run_60_7.down
theorem row_60_7 : Rows 60 7 10 := block run_60_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_34_0 : PLift (cut 63 34 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_34_0 : cut 63 34 0 10 = true := vizMemCalc_run_63_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_34_1 : PLift (rest 63 34 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_34_1 : rest 63 34 10 = true := vizMemCalc_run_63_34_1.down
theorem row_63_34 : Rows 63 34 35 := single (bind run_63_34_0 run_63_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_6 : PLift (many 66 6 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_6 : many 66 6 3 = true := vizMemCalc_run_66_6.down
theorem row_66_6 : Rows 66 6 9 := block run_66_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_30_0 : PLift (cut 69 30 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_30_0 : cut 69 30 0 21 = true := vizMemCalc_run_69_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_30_1 : PLift (rest 69 30 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_30_1 : rest 69 30 21 = true := vizMemCalc_run_69_30_1.down
theorem row_69_30 : Rows 69 30 31 := single (bind run_69_30_0 run_69_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_64_0 : PLift (rest 71 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_64_0 : rest 71 64 0 = true := vizMemCalc_run_71_64_0.down
theorem row_71_64 : Rows 71 64 65 := single run_71_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_97_0 : PLift (rest 72 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_97_0 : rest 72 97 0 = true := vizMemCalc_run_72_97_0.down
theorem row_72_97 : Rows 72 97 98 := single run_72_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_5_0 : PLift (rest 73 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_5_0 : rest 73 5 0 = true := vizMemCalc_run_73_5_0.down
theorem row_73_5 : Rows 73 5 6 := single run_73_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_14_0 : PLift (rest 74 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_14_0 : rest 74 14 0 = true := vizMemCalc_run_74_14_0.down
theorem row_74_14 : Rows 74 14 15 := single run_74_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_19 : PLift (many 74 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_74_19 : many 74 19 2 = true := vizMemCalc_run_74_19.down
theorem row_74_19 : Rows 74 19 21 := block run_74_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_116_0 : PLift (rest 74 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_116_0 : rest 74 116 0 = true := vizMemCalc_run_74_116_0.down
theorem row_74_116 : Rows 74 116 117 := single run_74_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_60_0 : PLift (cut 75 60 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_60_0 : cut 75 60 0 7 = true := vizMemCalc_run_75_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_60_1 : PLift (cut 75 60 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_60_1 : cut 75 60 7 3 = true := vizMemCalc_run_75_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_60_2 : PLift (cut 75 60 10 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_60_2 : cut 75 60 10 30 = true := vizMemCalc_run_75_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_60_3 : PLift (rest 75 60 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_60_3 : rest 75 60 40 = true := vizMemCalc_run_75_60_3.down
theorem row_75_60 : Rows 75 60 61 := single (bind run_75_60_0 (bind run_75_60_1 (bind run_75_60_2 run_75_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_115_0 : PLift (rest 75 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_115_0 : rest 75 115 0 = true := vizMemCalc_run_75_115_0.down
theorem row_75_115 : Rows 75 115 116 := single run_75_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_29_0 : PLift (rest 77 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_29_0 : rest 77 29 0 = true := vizMemCalc_run_77_29_0.down
theorem row_77_29 : Rows 77 29 30 := single run_77_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_0_0 : PLift (rest 79 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_0_0 : rest 79 0 0 = true := vizMemCalc_run_79_0_0.down
theorem row_79_0 : Rows 79 0 1 := single run_79_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_31_0 : PLift (cut 79 31 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_31_0 : cut 79 31 0 21 = true := vizMemCalc_run_79_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_31_1 : PLift (rest 79 31 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_31_1 : rest 79 31 21 = true := vizMemCalc_run_79_31_1.down
theorem row_79_31 : Rows 79 31 32 := single (bind run_79_31_0 run_79_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_0_0 : PLift (cut 80 0 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_0_0 : cut 80 0 0 19 = true := vizMemCalc_run_80_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_0_1 : PLift (rest 80 0 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_0_1 : rest 80 0 19 = true := vizMemCalc_run_80_0_1.down
theorem row_80_0 : Rows 80 0 1 := single (bind run_80_0_0 run_80_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_79_0 : PLift (cut 80 79 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_79_0 : cut 80 79 0 10 = true := vizMemCalc_run_80_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_79_1 : PLift (rest 80 79 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_79_1 : rest 80 79 10 = true := vizMemCalc_run_80_79_1.down
theorem row_80_79 : Rows 80 79 80 := single (bind run_80_79_0 run_80_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_39_0 : PLift (cut 81 39 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_39_0 : cut 81 39 0 10 = true := vizMemCalc_run_81_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_39_1 : PLift (cut 81 39 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_39_1 : cut 81 39 10 3 = true := vizMemCalc_run_81_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_39_2 : PLift (rest 81 39 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_39_2 : rest 81 39 13 = true := vizMemCalc_run_81_39_2.down
theorem row_81_39 : Rows 81 39 40 := single (bind run_81_39_0 (bind run_81_39_1 run_81_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_77_0 : PLift (cut 81 77 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_77_0 : cut 81 77 0 7 = true := vizMemCalc_run_81_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_77_1 : PLift (rest 81 77 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_77_1 : rest 81 77 7 = true := vizMemCalc_run_81_77_1.down
theorem row_81_77 : Rows 81 77 78 := single (bind run_81_77_0 run_81_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_14 : PLift (many 82 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_82_14 : many 82 14 2 = true := vizMemCalc_run_82_14.down
theorem row_82_14 : Rows 82 14 16 := block run_82_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_102_0 : PLift (cut 82 102 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_102_0 : cut 82 102 0 4 = true := vizMemCalc_run_82_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_102_1 : PLift (cut 82 102 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_102_1 : cut 82 102 4 7 = true := vizMemCalc_run_82_102_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_102_2 : PLift (rest 82 102 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_102_2 : rest 82 102 11 = true := vizMemCalc_run_82_102_2.down
theorem row_82_102 : Rows 82 102 103 := single (bind run_82_102_0 (bind run_82_102_1 run_82_102_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_109_0 : PLift (cut 82 109 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_109_0 : cut 82 109 0 4 = true := vizMemCalc_run_82_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_109_1 : PLift (rest 82 109 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_109_1 : rest 82 109 4 = true := vizMemCalc_run_82_109_1.down
theorem row_82_109 : Rows 82 109 110 := single (bind run_82_109_0 run_82_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_3_0 : PLift (rest 85 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_3_0 : rest 85 3 0 = true := vizMemCalc_run_85_3_0.down
theorem row_85_3 : Rows 85 3 4 := single run_85_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_20_0 : PLift (cut 85 20 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_20_0 : cut 85 20 0 9 = true := vizMemCalc_run_85_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_20_1 : PLift (cut 85 20 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_20_1 : cut 85 20 9 5 = true := vizMemCalc_run_85_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_20_2 : PLift (cut 85 20 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_20_2 : cut 85 20 14 1 = true := vizMemCalc_run_85_20_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_20_3 : PLift (rest 85 20 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_20_3 : rest 85 20 15 = true := vizMemCalc_run_85_20_3.down
theorem row_85_20 : Rows 85 20 21 := single (bind run_85_20_0 (bind run_85_20_1 (bind run_85_20_2 run_85_20_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_22_0 : PLift (cut 86 22 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_22_0 : cut 86 22 0 13 = true := vizMemCalc_run_86_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_22_1 : PLift (rest 86 22 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_22_1 : rest 86 22 13 = true := vizMemCalc_run_86_22_1.down
theorem row_86_22 : Rows 86 22 23 := single (bind run_86_22_0 run_86_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_35_0 : PLift (cut 87 35 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_35_0 : cut 87 35 0 25 = true := vizMemCalc_run_87_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_35_1 : PLift (rest 87 35 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_35_1 : rest 87 35 25 = true := vizMemCalc_run_87_35_1.down
theorem row_87_35 : Rows 87 35 36 := single (bind run_87_35_0 run_87_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_91_0 : PLift (rest 87 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_91_0 : rest 87 91 0 = true := vizMemCalc_run_87_91_0.down
theorem row_87_91 : Rows 87 91 92 := single run_87_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_47_0 : PLift (rest 88 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_47_0 : rest 88 47 0 = true := vizMemCalc_run_88_47_0.down
theorem row_88_47 : Rows 88 47 48 := single run_88_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_29_0 : PLift (cut 89 29 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_29_0 : cut 89 29 0 11 = true := vizMemCalc_run_89_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_29_1 : PLift (cut 89 29 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_29_1 : cut 89 29 11 8 = true := vizMemCalc_run_89_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_29_2 : PLift (cut 89 29 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_29_2 : cut 89 29 19 3 = true := vizMemCalc_run_89_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_29_3 : PLift (cut 89 29 22 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_29_3 : cut 89 29 22 9 = true := vizMemCalc_run_89_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_29_4 : PLift (rest 89 29 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_29_4 : rest 89 29 31 = true := vizMemCalc_run_89_29_4.down
theorem row_89_29 : Rows 89 29 30 := single (bind run_89_29_0 (bind run_89_29_1 (bind run_89_29_2 (bind run_89_29_3 run_89_29_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_0 : PLift (cut 90 52 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_0 : cut 90 52 0 8 = true := vizMemCalc_run_90_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_1 : PLift (cut 90 52 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_1 : cut 90 52 8 9 = true := vizMemCalc_run_90_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_2 : PLift (cut 90 52 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_2 : cut 90 52 17 7 = true := vizMemCalc_run_90_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_3 : PLift (cut 90 52 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_3 : cut 90 52 24 9 = true := vizMemCalc_run_90_52_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_4 : PLift (cut 90 52 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_4 : cut 90 52 33 3 = true := vizMemCalc_run_90_52_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_5 : PLift (cut 90 52 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_52_5 : cut 90 52 36 3 = true := vizMemCalc_run_90_52_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_52_6 : PLift (rest 90 52 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_52_6 : rest 90 52 39 = true := vizMemCalc_run_90_52_6.down
theorem row_90_52 : Rows 90 52 53 := single (bind run_90_52_0 (bind run_90_52_1 (bind run_90_52_2 (bind run_90_52_3 (bind run_90_52_4 (bind run_90_52_5 run_90_52_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_80_0 : PLift (cut 90 80 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_80_0 : cut 90 80 0 8 = true := vizMemCalc_run_90_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_80_1 : PLift (cut 90 80 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_80_1 : cut 90 80 8 11 = true := vizMemCalc_run_90_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_80_2 : PLift (rest 90 80 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_80_2 : rest 90 80 19 = true := vizMemCalc_run_90_80_2.down
theorem row_90_80 : Rows 90 80 81 := single (bind run_90_80_0 (bind run_90_80_1 run_90_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_124_0 : PLift (cut 90 124 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_124_0 : cut 90 124 0 3 = true := vizMemCalc_run_90_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_124_1 : PLift (cut 90 124 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_124_1 : cut 90 124 3 5 = true := vizMemCalc_run_90_124_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_124_2 : PLift (rest 90 124 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_124_2 : rest 90 124 8 = true := vizMemCalc_run_90_124_2.down
theorem row_90_124 : Rows 90 124 125 := single (bind run_90_124_0 (bind run_90_124_1 run_90_124_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_24_0 : PLift (cut 97 24 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_24_0 : cut 97 24 0 18 = true := vizMemCalc_run_97_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_24_1 : PLift (cut 97 24 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_24_1 : cut 97 24 18 10 = true := vizMemCalc_run_97_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_24_2 : PLift (rest 97 24 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_24_2 : rest 97 24 28 = true := vizMemCalc_run_97_24_2.down
theorem row_97_24 : Rows 97 24 25 := single (bind run_97_24_0 (bind run_97_24_1 run_97_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_31_0 : PLift (cut 97 31 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_31_0 : cut 97 31 0 23 = true := vizMemCalc_run_97_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_31_1 : PLift (rest 97 31 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_31_1 : rest 97 31 23 = true := vizMemCalc_run_97_31_1.down
theorem row_97_31 : Rows 97 31 32 := single (bind run_97_31_0 run_97_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_84_0 : PLift (cut 97 84 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_84_0 : cut 97 84 0 8 = true := vizMemCalc_run_97_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_84_1 : PLift (cut 97 84 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_84_1 : cut 97 84 8 3 = true := vizMemCalc_run_97_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_84_2 : PLift (cut 97 84 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_84_2 : cut 97 84 11 5 = true := vizMemCalc_run_97_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_84_3 : PLift (rest 97 84 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_84_3 : rest 97 84 16 = true := vizMemCalc_run_97_84_3.down
theorem row_97_84 : Rows 97 84 85 := single (bind run_97_84_0 (bind run_97_84_1 (bind run_97_84_2 run_97_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_6_0 : PLift (cut 98 6 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_6_0 : cut 98 6 0 27 = true := vizMemCalc_run_98_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_6_1 : PLift (rest 98 6 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_6_1 : rest 98 6 27 = true := vizMemCalc_run_98_6_1.down
theorem row_98_6 : Rows 98 6 7 := single (bind run_98_6_0 run_98_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_23_0 : PLift (cut 98 23 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_23_0 : cut 98 23 0 22 = true := vizMemCalc_run_98_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_23_1 : PLift (rest 98 23 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_23_1 : rest 98 23 22 = true := vizMemCalc_run_98_23_1.down
theorem row_98_23 : Rows 98 23 24 := single (bind run_98_23_0 run_98_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_11_0 : PLift (cut 100 11 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_11_0 : cut 100 11 0 7 = true := vizMemCalc_run_100_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_11_1 : PLift (rest 100 11 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_11_1 : rest 100 11 7 = true := vizMemCalc_run_100_11_1.down
theorem row_100_11 : Rows 100 11 12 := single (bind run_100_11_0 run_100_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_20_0 : PLift (rest 100 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_20_0 : rest 100 20 0 = true := vizMemCalc_run_100_20_0.down
theorem row_100_20 : Rows 100 20 21 := single run_100_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_27_0 : PLift (cut 100 27 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_27_0 : cut 100 27 0 15 = true := vizMemCalc_run_100_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_27_1 : PLift (rest 100 27 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_27_1 : rest 100 27 15 = true := vizMemCalc_run_100_27_1.down
theorem row_100_27 : Rows 100 27 28 := single (bind run_100_27_0 run_100_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_68_0 : PLift (rest 102 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_68_0 : rest 102 68 0 = true := vizMemCalc_run_102_68_0.down
theorem row_102_68 : Rows 102 68 69 := single run_102_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_14 : PLift (many 103 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_14 : many 103 14 2 = true := vizMemCalc_run_103_14.down
theorem row_103_14 : Rows 103 14 16 := block run_103_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_32_0 : PLift (cut 105 32 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_32_0 : cut 105 32 0 19 = true := vizMemCalc_run_105_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_32_1 : PLift (cut 105 32 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_32_1 : cut 105 32 19 12 = true := vizMemCalc_run_105_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_32_2 : PLift (rest 105 32 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_32_2 : rest 105 32 31 = true := vizMemCalc_run_105_32_2.down
theorem row_105_32 : Rows 105 32 33 := single (bind run_105_32_0 (bind run_105_32_1 run_105_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_46_0 : PLift (cut 105 46 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_46_0 : cut 105 46 0 14 = true := vizMemCalc_run_105_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_46_1 : PLift (cut 105 46 14 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_46_1 : cut 105 46 14 14 = true := vizMemCalc_run_105_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_46_2 : PLift (rest 105 46 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_46_2 : rest 105 46 28 = true := vizMemCalc_run_105_46_2.down
theorem row_105_46 : Rows 105 46 47 := single (bind run_105_46_0 (bind run_105_46_1 run_105_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_38_0 : PLift (rest 109 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_38_0 : rest 109 38 0 = true := vizMemCalc_run_109_38_0.down
theorem row_109_38 : Rows 109 38 39 := single run_109_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_21 : PLift (many 115 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_21 : many 115 21 2 = true := vizMemCalc_run_115_21.down
theorem row_115_21 : Rows 115 21 23 := block run_115_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_12_0 : PLift (cut 118 12 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_12_0 : cut 118 12 0 22 = true := vizMemCalc_run_118_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_12_1 : PLift (rest 118 12 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_12_1 : rest 118 12 22 = true := vizMemCalc_run_118_12_1.down
theorem row_118_12 : Rows 118 12 13 := single (bind run_118_12_0 run_118_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_69_0 : PLift (rest 119 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_69_0 : rest 119 69 0 = true := vizMemCalc_run_119_69_0.down
theorem row_119_69 : Rows 119 69 70 := single run_119_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_60_0 : PLift (cut 124 60 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_60_0 : cut 124 60 0 3 = true := vizMemCalc_run_124_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_60_1 : PLift (cut 124 60 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_60_1 : cut 124 60 3 1 = true := vizMemCalc_run_124_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_60_2 : PLift (rest 124 60 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_60_2 : rest 124 60 4 = true := vizMemCalc_run_124_60_2.down
theorem row_124_60 : Rows 124 60 61 := single (bind run_124_60_0 (bind run_124_60_1 run_124_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_63_0 : PLift (rest 125 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_63_0 : rest 125 63 0 = true := vizMemCalc_run_125_63_0.down
theorem row_125_63 : Rows 125 63 64 := single run_125_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_92_0 : PLift (rest 125 92 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_92_0 : rest 125 92 0 = true := vizMemCalc_run_125_92_0.down
theorem row_125_92 : Rows 125 92 93 := single run_125_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_76_0 : PLift (cut 127 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_76_0 : cut 127 76 0 9 = true := vizMemCalc_run_127_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_76_1 : PLift (rest 127 76 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_76_1 : rest 127 76 9 = true := vizMemCalc_run_127_76_1.down
theorem row_127_76 : Rows 127 76 77 := single (bind run_127_76_0 run_127_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_0 : PLift (cut 128 64 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_64_0 : cut 128 64 0 2 = true := vizMemCalc_run_128_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_1 : PLift (cut 128 64 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_64_1 : cut 128 64 2 2 = true := vizMemCalc_run_128_64_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_2 : PLift (cut 128 64 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_64_2 : cut 128 64 4 3 = true := vizMemCalc_run_128_64_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_3 : PLift (cut 128 64 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_64_3 : cut 128 64 7 1 = true := vizMemCalc_run_128_64_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_4 : PLift (cut 128 64 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_64_4 : cut 128 64 8 4 = true := vizMemCalc_run_128_64_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_64_5 : PLift (rest 128 64 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_64_5 : rest 128 64 12 = true := vizMemCalc_run_128_64_5.down
theorem row_128_64 : Rows 128 64 65 := single (bind run_128_64_0 (bind run_128_64_1 (bind run_128_64_2 (bind run_128_64_3 (bind run_128_64_4 run_128_64_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_13_0 : PLift (cut 129 13 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_13_0 : cut 129 13 0 24 = true := vizMemCalc_run_129_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_13_1 : PLift (rest 129 13 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_13_1 : rest 129 13 24 = true := vizMemCalc_run_129_13_1.down
theorem row_129_13 : Rows 129 13 14 := single (bind run_129_13_0 run_129_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_87_0 : PLift (cut 129 87 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_87_0 : cut 129 87 0 10 = true := vizMemCalc_run_129_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_87_1 : PLift (cut 129 87 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_87_1 : cut 129 87 10 7 = true := vizMemCalc_run_129_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_87_2 : PLift (rest 129 87 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_87_2 : rest 129 87 17 = true := vizMemCalc_run_129_87_2.down
theorem row_129_87 : Rows 129 87 88 := single (bind run_129_87_0 (bind run_129_87_1 run_129_87_2))


end KTen.SupportBatch
