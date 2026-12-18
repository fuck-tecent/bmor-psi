import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_9 : PLift (many 13 9 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_13_9 : many 13 9 3 = true := vizMemCalc_run_13_9.down
theorem row_13_9 : Rows 13 9 12 := block run_13_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_0_0 : PLift (rest 20 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_0_0 : rest 20 0 0 = true := vizMemCalc_run_20_0_0.down
theorem row_20_0 : Rows 20 0 1 := single run_20_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_6 : PLift (many 20 6 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_6 : many 20 6 3 = true := vizMemCalc_run_20_6.down
theorem row_20_6 : Rows 20 6 9 := block run_20_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_10_0 : PLift (rest 20 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_10_0 : rest 20 10 0 = true := vizMemCalc_run_20_10_0.down
theorem row_20_10 : Rows 20 10 11 := single run_20_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_3 : PLift (many 35 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_35_3 : many 35 3 2 = true := vizMemCalc_run_35_3.down
theorem row_35_3 : Rows 35 3 5 := block run_35_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_38 : PLift (many 37 38 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_38 : many 37 38 4 = true := vizMemCalc_run_37_38.down
theorem row_37_38 : Rows 37 38 42 := block run_37_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_12_0 : PLift (cut 43 12 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_43_12_0 : cut 43 12 0 3 = true := vizMemCalc_run_43_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_12_1 : PLift (rest 43 12 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_43_12_1 : rest 43 12 3 = true := vizMemCalc_run_43_12_1.down
theorem row_43_12 : Rows 43 12 13 := single (bind run_43_12_0 run_43_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_0 : PLift (cut 45 44 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_0 : cut 45 44 0 2 = true := vizMemCalc_run_45_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_1 : PLift (cut 45 44 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_1 : cut 45 44 2 3 = true := vizMemCalc_run_45_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_2 : PLift (cut 45 44 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_2 : cut 45 44 5 5 = true := vizMemCalc_run_45_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_3 : PLift (cut 45 44 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_3 : cut 45 44 10 4 = true := vizMemCalc_run_45_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_4 : PLift (cut 45 44 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_4 : cut 45 44 14 1 = true := vizMemCalc_run_45_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_5 : PLift (cut 45 44 15 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_5 : cut 45 44 15 3 = true := vizMemCalc_run_45_44_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_6 : PLift (cut 45 44 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_6 : cut 45 44 18 5 = true := vizMemCalc_run_45_44_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_7 : PLift (cut 45 44 23 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_44_7 : cut 45 44 23 1 = true := vizMemCalc_run_45_44_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_44_8 : PLift (rest 45 44 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_44_8 : rest 45 44 24 = true := vizMemCalc_run_45_44_8.down
theorem row_45_44 : Rows 45 44 45 := single (bind run_45_44_0 (bind run_45_44_1 (bind run_45_44_2 (bind run_45_44_3 (bind run_45_44_4 (bind run_45_44_5 (bind run_45_44_6 (bind run_45_44_7 run_45_44_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_13_0 : PLift (cut 46 13 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_13_0 : cut 46 13 0 1 = true := vizMemCalc_run_46_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_13_1 : PLift (rest 46 13 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_13_1 : rest 46 13 1 = true := vizMemCalc_run_46_13_1.down
theorem row_46_13 : Rows 46 13 14 := single (bind run_46_13_0 run_46_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_44_0 : PLift (cut 46 44 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_44_0 : cut 46 44 0 22 = true := vizMemCalc_run_46_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_44_1 : PLift (rest 46 44 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_44_1 : rest 46 44 22 = true := vizMemCalc_run_46_44_1.down
theorem row_46_44 : Rows 46 44 45 := single (bind run_46_44_0 run_46_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_25_0 : PLift (cut 47 25 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_25_0 : cut 47 25 0 26 = true := vizMemCalc_run_47_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_25_1 : PLift (rest 47 25 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_25_1 : rest 47 25 26 = true := vizMemCalc_run_47_25_1.down
theorem row_47_25 : Rows 47 25 26 := single (bind run_47_25_0 run_47_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_34_0 : PLift (cut 48 34 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_34_0 : cut 48 34 0 31 = true := vizMemCalc_run_48_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_34_1 : PLift (rest 48 34 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_34_1 : rest 48 34 31 = true := vizMemCalc_run_48_34_1.down
theorem row_48_34 : Rows 48 34 35 := single (bind run_48_34_0 run_48_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_58_0 : PLift (cut 48 58 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_58_0 : cut 48 58 0 21 = true := vizMemCalc_run_48_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_58_1 : PLift (cut 48 58 21 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_58_1 : cut 48 58 21 16 = true := vizMemCalc_run_48_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_58_2 : PLift (rest 48 58 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_58_2 : rest 48 58 37 = true := vizMemCalc_run_48_58_2.down
theorem row_48_58 : Rows 48 58 59 := single (bind run_48_58_0 (bind run_48_58_1 run_48_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_63_0 : PLift (rest 48 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_63_0 : rest 48 63 0 = true := vizMemCalc_run_48_63_0.down
theorem row_48_63 : Rows 48 63 64 := single run_48_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_60_0 : PLift (cut 50 60 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_60_0 : cut 50 60 0 24 = true := vizMemCalc_run_50_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_60_1 : PLift (cut 50 60 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_60_1 : cut 50 60 24 7 = true := vizMemCalc_run_50_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_60_2 : PLift (cut 50 60 31 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_60_2 : cut 50 60 31 12 = true := vizMemCalc_run_50_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_60_3 : PLift (rest 50 60 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_60_3 : rest 50 60 43 = true := vizMemCalc_run_50_60_3.down
theorem row_50_60 : Rows 50 60 61 := single (bind run_50_60_0 (bind run_50_60_1 (bind run_50_60_2 run_50_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_14_0 : PLift (rest 51 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_14_0 : rest 51 14 0 = true := vizMemCalc_run_51_14_0.down
theorem row_51_14 : Rows 51 14 15 := single run_51_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_23_0 : PLift (cut 51 23 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_23_0 : cut 51 23 0 23 = true := vizMemCalc_run_51_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_23_1 : PLift (rest 51 23 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_23_1 : rest 51 23 23 = true := vizMemCalc_run_51_23_1.down
theorem row_51_23 : Rows 51 23 24 := single (bind run_51_23_0 run_51_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_43_0 : PLift (rest 51 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_43_0 : rest 51 43 0 = true := vizMemCalc_run_51_43_0.down
theorem row_51_43 : Rows 51 43 44 := single run_51_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_84_0 : PLift (cut 52 84 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_84_0 : cut 52 84 0 9 = true := vizMemCalc_run_52_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_84_1 : PLift (cut 52 84 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_84_1 : cut 52 84 9 3 = true := vizMemCalc_run_52_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_84_2 : PLift (cut 52 84 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_84_2 : cut 52 84 12 3 = true := vizMemCalc_run_52_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_84_3 : PLift (rest 52 84 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_84_3 : rest 52 84 15 = true := vizMemCalc_run_52_84_3.down
theorem row_52_84 : Rows 52 84 85 := single (bind run_52_84_0 (bind run_52_84_1 (bind run_52_84_2 run_52_84_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_87_0 : PLift (cut 52 87 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_87_0 : cut 52 87 0 13 = true := vizMemCalc_run_52_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_87_1 : PLift (cut 52 87 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_87_1 : cut 52 87 13 10 = true := vizMemCalc_run_52_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_87_2 : PLift (rest 52 87 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_87_2 : rest 52 87 23 = true := vizMemCalc_run_52_87_2.down
theorem row_52_87 : Rows 52 87 88 := single (bind run_52_87_0 (bind run_52_87_1 run_52_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_0 : PLift (cut 52 91 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_91_0 : cut 52 91 0 5 = true := vizMemCalc_run_52_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_1 : PLift (cut 52 91 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_91_1 : cut 52 91 5 2 = true := vizMemCalc_run_52_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_2 : PLift (cut 52 91 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_91_2 : cut 52 91 7 4 = true := vizMemCalc_run_52_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_3 : PLift (cut 52 91 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_91_3 : cut 52 91 11 8 = true := vizMemCalc_run_52_91_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_4 : PLift (cut 52 91 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_91_4 : cut 52 91 19 6 = true := vizMemCalc_run_52_91_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_91_5 : PLift (rest 52 91 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_91_5 : rest 52 91 25 = true := vizMemCalc_run_52_91_5.down
theorem row_52_91 : Rows 52 91 92 := single (bind run_52_91_0 (bind run_52_91_1 (bind run_52_91_2 (bind run_52_91_3 (bind run_52_91_4 run_52_91_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_103_0 : PLift (rest 52 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_103_0 : rest 52 103 0 = true := vizMemCalc_run_52_103_0.down
theorem row_52_103 : Rows 52 103 104 := single run_52_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_129_0 : PLift (cut 52 129 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_129_0 : cut 52 129 0 9 = true := vizMemCalc_run_52_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_129_1 : PLift (rest 52 129 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_129_1 : rest 52 129 9 = true := vizMemCalc_run_52_129_1.down
theorem row_52_129 : Rows 52 129 130 := single (bind run_52_129_0 run_52_129_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_17_0 : PLift (rest 54 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_17_0 : rest 54 17 0 = true := vizMemCalc_run_54_17_0.down
theorem row_54_17 : Rows 54 17 18 := single run_54_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_4_0 : PLift (cut 55 4 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_4_0 : cut 55 4 0 13 = true := vizMemCalc_run_55_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_4_1 : PLift (rest 55 4 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_4_1 : rest 55 4 13 = true := vizMemCalc_run_55_4_1.down
theorem row_55_4 : Rows 55 4 5 := single (bind run_55_4_0 run_55_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_95_0 : PLift (cut 55 95 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_95_0 : cut 55 95 0 8 = true := vizMemCalc_run_55_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_95_1 : PLift (rest 55 95 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_95_1 : rest 55 95 8 = true := vizMemCalc_run_55_95_1.down
theorem row_55_95 : Rows 55 95 96 := single (bind run_55_95_0 run_55_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_73_0 : PLift (cut 58 73 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_73_0 : cut 58 73 0 15 = true := vizMemCalc_run_58_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_73_1 : PLift (rest 58 73 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_73_1 : rest 58 73 15 = true := vizMemCalc_run_58_73_1.down
theorem row_58_73 : Rows 58 73 74 := single (bind run_58_73_0 run_58_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_103_0 : PLift (cut 58 103 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_103_0 : cut 58 103 0 12 = true := vizMemCalc_run_58_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_103_1 : PLift (rest 58 103 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_103_1 : rest 58 103 12 = true := vizMemCalc_run_58_103_1.down
theorem row_58_103 : Rows 58 103 104 := single (bind run_58_103_0 run_58_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_4_0 : PLift (cut 59 4 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_4_0 : cut 59 4 0 8 = true := vizMemCalc_run_59_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_4_1 : PLift (cut 59 4 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_4_1 : cut 59 4 8 7 = true := vizMemCalc_run_59_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_4_2 : PLift (cut 59 4 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_4_2 : cut 59 4 15 2 = true := vizMemCalc_run_59_4_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_4_3 : PLift (cut 59 4 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_4_3 : cut 59 4 17 10 = true := vizMemCalc_run_59_4_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_4_4 : PLift (rest 59 4 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_4_4 : rest 59 4 27 = true := vizMemCalc_run_59_4_4.down
theorem row_59_4 : Rows 59 4 5 := single (bind run_59_4_0 (bind run_59_4_1 (bind run_59_4_2 (bind run_59_4_3 run_59_4_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_50_0 : PLift (cut 59 50 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_50_0 : cut 59 50 0 40 = true := vizMemCalc_run_59_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_50_1 : PLift (rest 59 50 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_50_1 : rest 59 50 40 = true := vizMemCalc_run_59_50_1.down
theorem row_59_50 : Rows 59 50 51 := single (bind run_59_50_0 run_59_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_127_0 : PLift (rest 59 127 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_127_0 : rest 59 127 0 = true := vizMemCalc_run_59_127_0.down
theorem row_59_127 : Rows 59 127 128 := single run_59_127_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_12 : PLift (many 63 12 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_12 : many 63 12 3 = true := vizMemCalc_run_63_12.down
theorem row_63_12 : Rows 63 12 15 := block run_63_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_87_0 : PLift (rest 69 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_87_0 : rest 69 87 0 = true := vizMemCalc_run_69_87_0.down
theorem row_69_87 : Rows 69 87 88 := single run_69_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_50_0 : PLift (cut 70 50 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_50_0 : cut 70 50 0 23 = true := vizMemCalc_run_70_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_50_1 : PLift (cut 70 50 23 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_50_1 : cut 70 50 23 13 = true := vizMemCalc_run_70_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_50_2 : PLift (rest 70 50 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_50_2 : rest 70 50 36 = true := vizMemCalc_run_70_50_2.down
theorem row_70_50 : Rows 70 50 51 := single (bind run_70_50_0 (bind run_70_50_1 run_70_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_62_0 : PLift (rest 70 62 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_62_0 : rest 70 62 0 = true := vizMemCalc_run_70_62_0.down
theorem row_70_62 : Rows 70 62 63 := single run_70_62_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_7_0 : PLift (rest 71 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_7_0 : rest 71 7 0 = true := vizMemCalc_run_71_7_0.down
theorem row_71_7 : Rows 71 7 8 := single run_71_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_9 : PLift (many 75 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_9 : many 75 9 2 = true := vizMemCalc_run_75_9.down
theorem row_75_9 : Rows 75 9 11 := block run_75_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_68_0 : PLift (cut 76 68 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_68_0 : cut 76 68 0 18 = true := vizMemCalc_run_76_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_68_1 : PLift (rest 76 68 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_68_1 : rest 76 68 18 = true := vizMemCalc_run_76_68_1.down
theorem row_76_68 : Rows 76 68 69 := single (bind run_76_68_0 run_76_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_111_0 : PLift (cut 76 111 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_111_0 : cut 76 111 0 4 = true := vizMemCalc_run_76_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_111_1 : PLift (rest 76 111 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_111_1 : rest 76 111 4 = true := vizMemCalc_run_76_111_1.down
theorem row_76_111 : Rows 76 111 112 := single (bind run_76_111_0 run_76_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_44_0 : PLift (cut 79 44 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_44_0 : cut 79 44 0 13 = true := vizMemCalc_run_79_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_44_1 : PLift (cut 79 44 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_44_1 : cut 79 44 13 6 = true := vizMemCalc_run_79_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_44_2 : PLift (rest 79 44 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_44_2 : rest 79 44 19 = true := vizMemCalc_run_79_44_2.down
theorem row_79_44 : Rows 79 44 45 := single (bind run_79_44_0 (bind run_79_44_1 run_79_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_98_0 : PLift (cut 80 98 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_98_0 : cut 80 98 0 4 = true := vizMemCalc_run_80_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_98_1 : PLift (rest 80 98 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_98_1 : rest 80 98 4 = true := vizMemCalc_run_80_98_1.down
theorem row_80_98 : Rows 80 98 99 := single (bind run_80_98_0 run_80_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_17_0 : PLift (rest 81 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_17_0 : rest 81 17 0 = true := vizMemCalc_run_81_17_0.down
theorem row_81_17 : Rows 81 17 18 := single run_81_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_20_0 : PLift (cut 81 20 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_20_0 : cut 81 20 0 2 = true := vizMemCalc_run_81_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_20_1 : PLift (cut 81 20 2 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_20_1 : cut 81 20 2 4 = true := vizMemCalc_run_81_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_20_2 : PLift (rest 81 20 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_20_2 : rest 81 20 6 = true := vizMemCalc_run_81_20_2.down
theorem row_81_20 : Rows 81 20 21 := single (bind run_81_20_0 (bind run_81_20_1 run_81_20_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_75_0 : PLift (rest 82 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_75_0 : rest 82 75 0 = true := vizMemCalc_run_82_75_0.down
theorem row_82_75 : Rows 82 75 76 := single run_82_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_78_0 : PLift (rest 82 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_78_0 : rest 82 78 0 = true := vizMemCalc_run_82_78_0.down
theorem row_82_78 : Rows 82 78 79 := single run_82_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_35_0 : PLift (cut 84 35 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_35_0 : cut 84 35 0 21 = true := vizMemCalc_run_84_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_35_1 : PLift (cut 84 35 21 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_35_1 : cut 84 35 21 11 = true := vizMemCalc_run_84_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_35_2 : PLift (rest 84 35 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_35_2 : rest 84 35 32 = true := vizMemCalc_run_84_35_2.down
theorem row_84_35 : Rows 84 35 36 := single (bind run_84_35_0 (bind run_84_35_1 run_84_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_39_0 : PLift (cut 84 39 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_39_0 : cut 84 39 0 20 = true := vizMemCalc_run_84_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_39_1 : PLift (rest 84 39 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_39_1 : rest 84 39 20 = true := vizMemCalc_run_84_39_1.down
theorem row_84_39 : Rows 84 39 40 := single (bind run_84_39_0 run_84_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_76_0 : PLift (cut 84 76 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_76_0 : cut 84 76 0 8 = true := vizMemCalc_run_84_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_76_1 : PLift (rest 84 76 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_76_1 : rest 84 76 8 = true := vizMemCalc_run_84_76_1.down
theorem row_84_76 : Rows 84 76 77 := single (bind run_84_76_0 run_84_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_16_0 : PLift (cut 85 16 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_16_0 : cut 85 16 0 7 = true := vizMemCalc_run_85_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_16_1 : PLift (cut 85 16 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_16_1 : cut 85 16 7 4 = true := vizMemCalc_run_85_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_16_2 : PLift (rest 85 16 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_16_2 : rest 85 16 11 = true := vizMemCalc_run_85_16_2.down
theorem row_85_16 : Rows 85 16 17 := single (bind run_85_16_0 (bind run_85_16_1 run_85_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_29_0 : PLift (cut 87 29 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_29_0 : cut 87 29 0 14 = true := vizMemCalc_run_87_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_29_1 : PLift (cut 87 29 14 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_29_1 : cut 87 29 14 16 = true := vizMemCalc_run_87_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_29_2 : PLift (rest 87 29 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_29_2 : rest 87 29 30 = true := vizMemCalc_run_87_29_2.down
theorem row_87_29 : Rows 87 29 30 := single (bind run_87_29_0 (bind run_87_29_1 run_87_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_42_0 : PLift (cut 87 42 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_42_0 : cut 87 42 0 18 = true := vizMemCalc_run_87_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_42_1 : PLift (cut 87 42 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_42_1 : cut 87 42 18 10 = true := vizMemCalc_run_87_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_42_2 : PLift (cut 87 42 28 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_42_2 : cut 87 42 28 5 = true := vizMemCalc_run_87_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_42_3 : PLift (rest 87 42 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_42_3 : rest 87 42 33 = true := vizMemCalc_run_87_42_3.down
theorem row_87_42 : Rows 87 42 43 := single (bind run_87_42_0 (bind run_87_42_1 (bind run_87_42_2 run_87_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_0 : PLift (cut 87 51 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_51_0 : cut 87 51 0 16 = true := vizMemCalc_run_87_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_1 : PLift (cut 87 51 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_51_1 : cut 87 51 16 1 = true := vizMemCalc_run_87_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_2 : PLift (cut 87 51 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_51_2 : cut 87 51 17 4 = true := vizMemCalc_run_87_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_3 : PLift (cut 87 51 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_51_3 : cut 87 51 21 1 = true := vizMemCalc_run_87_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_4 : PLift (cut 87 51 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_51_4 : cut 87 51 22 1 = true := vizMemCalc_run_87_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_51_5 : PLift (rest 87 51 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_51_5 : rest 87 51 23 = true := vizMemCalc_run_87_51_5.down
theorem row_87_51 : Rows 87 51 52 := single (bind run_87_51_0 (bind run_87_51_1 (bind run_87_51_2 (bind run_87_51_3 (bind run_87_51_4 run_87_51_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_74_0 : PLift (rest 90 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_74_0 : rest 90 74 0 = true := vizMemCalc_run_90_74_0.down
theorem row_90_74 : Rows 90 74 75 := single run_90_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_109_0 : PLift (cut 98 109 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_109_0 : cut 98 109 0 11 = true := vizMemCalc_run_98_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_109_1 : PLift (rest 98 109 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_109_1 : rest 98 109 11 = true := vizMemCalc_run_98_109_1.down
theorem row_98_109 : Rows 98 109 110 := single (bind run_98_109_0 run_98_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_8_0 : PLift (cut 100 8 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_8_0 : cut 100 8 0 8 = true := vizMemCalc_run_100_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_8_1 : PLift (rest 100 8 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_8_1 : rest 100 8 8 = true := vizMemCalc_run_100_8_1.down
theorem row_100_8 : Rows 100 8 9 := single (bind run_100_8_0 run_100_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_86_0 : PLift (cut 102 86 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_86_0 : cut 102 86 0 6 = true := vizMemCalc_run_102_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_86_1 : PLift (cut 102 86 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_86_1 : cut 102 86 6 5 = true := vizMemCalc_run_102_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_86_2 : PLift (rest 102 86 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_86_2 : rest 102 86 11 = true := vizMemCalc_run_102_86_2.down
theorem row_102_86 : Rows 102 86 87 := single (bind run_102_86_0 (bind run_102_86_1 run_102_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_100_0 : PLift (rest 102 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_100_0 : rest 102 100 0 = true := vizMemCalc_run_102_100_0.down
theorem row_102_100 : Rows 102 100 101 := single run_102_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_18_0 : PLift (cut 103 18 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_18_0 : cut 103 18 0 3 = true := vizMemCalc_run_103_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_18_1 : PLift (cut 103 18 3 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_18_1 : cut 103 18 3 8 = true := vizMemCalc_run_103_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_18_2 : PLift (rest 103 18 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_18_2 : rest 103 18 11 = true := vizMemCalc_run_103_18_2.down
theorem row_103_18 : Rows 103 18 19 := single (bind run_103_18_0 (bind run_103_18_1 run_103_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_36_0 : PLift (cut 103 36 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_36_0 : cut 103 36 0 8 = true := vizMemCalc_run_103_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_36_1 : PLift (cut 103 36 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_36_1 : cut 103 36 8 6 = true := vizMemCalc_run_103_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_36_2 : PLift (cut 103 36 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_36_2 : cut 103 36 14 5 = true := vizMemCalc_run_103_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_36_3 : PLift (rest 103 36 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_36_3 : rest 103 36 19 = true := vizMemCalc_run_103_36_3.down
theorem row_103_36 : Rows 103 36 37 := single (bind run_103_36_0 (bind run_103_36_1 (bind run_103_36_2 run_103_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_69_0 : PLift (rest 103 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_69_0 : rest 103 69 0 = true := vizMemCalc_run_103_69_0.down
theorem row_103_69 : Rows 103 69 70 := single run_103_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_5_0 : PLift (rest 104 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_5_0 : rest 104 5 0 = true := vizMemCalc_run_104_5_0.down
theorem row_104_5 : Rows 104 5 6 := single run_104_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_16 : PLift (many 104 16 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_16 : many 104 16 3 = true := vizMemCalc_run_104_16.down
theorem row_104_16 : Rows 104 16 19 := block run_104_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_29_0 : PLift (cut 105 29 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_29_0 : cut 105 29 0 12 = true := vizMemCalc_run_105_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_29_1 : PLift (cut 105 29 12 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_29_1 : cut 105 29 12 11 = true := vizMemCalc_run_105_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_29_2 : PLift (cut 105 29 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_29_2 : cut 105 29 23 9 = true := vizMemCalc_run_105_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_29_3 : PLift (cut 105 29 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_29_3 : cut 105 29 32 9 = true := vizMemCalc_run_105_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_29_4 : PLift (rest 105 29 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_29_4 : rest 105 29 41 = true := vizMemCalc_run_105_29_4.down
theorem row_105_29 : Rows 105 29 30 := single (bind run_105_29_0 (bind run_105_29_1 (bind run_105_29_2 (bind run_105_29_3 run_105_29_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_83_0 : PLift (cut 105 83 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_83_0 : cut 105 83 0 20 = true := vizMemCalc_run_105_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_83_1 : PLift (rest 105 83 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_83_1 : rest 105 83 20 = true := vizMemCalc_run_105_83_1.down
theorem row_105_83 : Rows 105 83 84 := single (bind run_105_83_0 run_105_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_96_0 : PLift (rest 105 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_96_0 : rest 105 96 0 = true := vizMemCalc_run_105_96_0.down
theorem row_105_96 : Rows 105 96 97 := single run_105_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_109_0 : PLift (rest 105 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_109_0 : rest 105 109 0 = true := vizMemCalc_run_105_109_0.down
theorem row_105_109 : Rows 105 109 110 := single run_105_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_28_0 : PLift (rest 109 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_28_0 : rest 109 28 0 = true := vizMemCalc_run_109_28_0.down
theorem row_109_28 : Rows 109 28 29 := single run_109_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_8 : PLift (many 113 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_8 : many 113 8 2 = true := vizMemCalc_run_113_8.down
theorem row_113_8 : Rows 113 8 10 := block run_113_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_22_0 : PLift (cut 118 22 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_22_0 : cut 118 22 0 23 = true := vizMemCalc_run_118_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_22_1 : PLift (rest 118 22 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_22_1 : rest 118 22 23 = true := vizMemCalc_run_118_22_1.down
theorem row_118_22 : Rows 118 22 23 := single (bind run_118_22_0 run_118_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_41_0 : PLift (rest 118 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_41_0 : rest 118 41 0 = true := vizMemCalc_run_118_41_0.down
theorem row_118_41 : Rows 118 41 42 := single run_118_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_82_0 : PLift (cut 118 82 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_82_0 : cut 118 82 0 15 = true := vizMemCalc_run_118_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_82_1 : PLift (cut 118 82 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_82_1 : cut 118 82 15 5 = true := vizMemCalc_run_118_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_82_2 : PLift (rest 118 82 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_82_2 : rest 118 82 20 = true := vizMemCalc_run_118_82_2.down
theorem row_118_82 : Rows 118 82 83 := single (bind run_118_82_0 (bind run_118_82_1 run_118_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_88_0 : PLift (cut 119 88 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_88_0 : cut 119 88 0 17 = true := vizMemCalc_run_119_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_88_1 : PLift (cut 119 88 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_88_1 : cut 119 88 17 6 = true := vizMemCalc_run_119_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_88_2 : PLift (rest 119 88 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_88_2 : rest 119 88 23 = true := vizMemCalc_run_119_88_2.down
theorem row_119_88 : Rows 119 88 89 := single (bind run_119_88_0 (bind run_119_88_1 run_119_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_14_0 : PLift (cut 122 14 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_14_0 : cut 122 14 0 3 = true := vizMemCalc_run_122_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_14_1 : PLift (cut 122 14 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_14_1 : cut 122 14 3 3 = true := vizMemCalc_run_122_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_14_2 : PLift (cut 122 14 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_14_2 : cut 122 14 6 6 = true := vizMemCalc_run_122_14_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_14_3 : PLift (rest 122 14 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_14_3 : rest 122 14 12 = true := vizMemCalc_run_122_14_3.down
theorem row_122_14 : Rows 122 14 15 := single (bind run_122_14_0 (bind run_122_14_1 (bind run_122_14_2 run_122_14_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_0 : PLift (cut 122 32 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_32_0 : cut 122 32 0 10 = true := vizMemCalc_run_122_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_1 : PLift (cut 122 32 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_32_1 : cut 122 32 10 5 = true := vizMemCalc_run_122_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_2 : PLift (cut 122 32 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_32_2 : cut 122 32 15 5 = true := vizMemCalc_run_122_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_3 : PLift (cut 122 32 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_32_3 : cut 122 32 20 2 = true := vizMemCalc_run_122_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_4 : PLift (cut 122 32 22 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_32_4 : cut 122 32 22 7 = true := vizMemCalc_run_122_32_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_32_5 : PLift (rest 122 32 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_32_5 : rest 122 32 29 = true := vizMemCalc_run_122_32_5.down
theorem row_122_32 : Rows 122 32 33 := single (bind run_122_32_0 (bind run_122_32_1 (bind run_122_32_2 (bind run_122_32_3 (bind run_122_32_4 run_122_32_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_3_0 : PLift (rest 123 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_3_0 : rest 123 3 0 = true := vizMemCalc_run_123_3_0.down
theorem row_123_3 : Rows 123 3 4 := single run_123_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_47_0 : PLift (cut 128 47 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_47_0 : cut 128 47 0 4 = true := vizMemCalc_run_128_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_47_1 : PLift (cut 128 47 4 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_47_1 : cut 128 47 4 8 = true := vizMemCalc_run_128_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_47_2 : PLift (rest 128 47 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_47_2 : rest 128 47 12 = true := vizMemCalc_run_128_47_2.down
theorem row_128_47 : Rows 128 47 48 := single (bind run_128_47_0 (bind run_128_47_1 run_128_47_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_73_0 : PLift (cut 129 73 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_73_0 : cut 129 73 0 7 = true := vizMemCalc_run_129_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_73_1 : PLift (cut 129 73 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_73_1 : cut 129 73 7 5 = true := vizMemCalc_run_129_73_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_73_2 : PLift (cut 129 73 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_73_2 : cut 129 73 12 6 = true := vizMemCalc_run_129_73_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_73_3 : PLift (rest 129 73 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_73_3 : rest 129 73 18 = true := vizMemCalc_run_129_73_3.down
theorem row_129_73 : Rows 129 73 74 := single (bind run_129_73_0 (bind run_129_73_1 (bind run_129_73_2 run_129_73_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_112_0 : PLift (rest 129 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_112_0 : rest 129 112 0 = true := vizMemCalc_run_129_112_0.down
theorem row_129_112 : Rows 129 112 113 := single run_129_112_0


end KTen.SupportBatch
