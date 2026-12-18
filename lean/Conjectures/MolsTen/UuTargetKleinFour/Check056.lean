import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_25_0 : PLift (cut 20 25 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_25_0 : cut 20 25 0 6 = true := vizMemCalc_run_20_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_25_1 : PLift (rest 20 25 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_25_1 : rest 20 25 6 = true := vizMemCalc_run_20_25_1.down
theorem row_20_25 : Rows 20 25 26 := single (bind run_20_25_0 run_20_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_15_0 : PLift (cut 23 15 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_15_0 : cut 23 15 0 16 = true := vizMemCalc_run_23_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_15_1 : PLift (cut 23 15 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_15_1 : cut 23 15 16 9 = true := vizMemCalc_run_23_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_15_2 : PLift (rest 23 15 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_15_2 : rest 23 15 25 = true := vizMemCalc_run_23_15_2.down
theorem row_23_15 : Rows 23 15 16 := single (bind run_23_15_0 (bind run_23_15_1 run_23_15_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_63 : PLift (many 28 63 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_63 : many 28 63 23 = true := vizMemCalc_run_28_63.down
theorem row_28_63 : Rows 28 63 86 := block run_28_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_5 : PLift (many 35 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_35_5 : many 35 5 2 = true := vizMemCalc_run_35_5.down
theorem row_35_5 : Rows 35 5 7 := block run_35_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_4_0 : PLift (rest 36 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_4_0 : rest 36 4 0 = true := vizMemCalc_run_36_4_0.down
theorem row_36_4 : Rows 36 4 5 := single run_36_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_52 : PLift (many 37 52 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_52 : many 37 52 2 = true := vizMemCalc_run_37_52.down
theorem row_37_52 : Rows 37 52 54 := block run_37_52

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_70 : PLift (many 45 70 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_70 : many 45 70 5 = true := vizMemCalc_run_45_70.down
theorem row_45_70 : Rows 45 70 75 := block run_45_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_83_0 : PLift (cut 45 83 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_83_0 : cut 45 83 0 8 = true := vizMemCalc_run_45_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_83_1 : PLift (cut 45 83 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_83_1 : cut 45 83 8 6 = true := vizMemCalc_run_45_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_83_2 : PLift (cut 45 83 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_83_2 : cut 45 83 14 5 = true := vizMemCalc_run_45_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_83_3 : PLift (rest 45 83 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_83_3 : rest 45 83 19 = true := vizMemCalc_run_45_83_3.down
theorem row_45_83 : Rows 45 83 84 := single (bind run_45_83_0 (bind run_45_83_1 (bind run_45_83_2 run_45_83_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_53_0 : PLift (cut 46 53 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_53_0 : cut 46 53 0 19 = true := vizMemCalc_run_46_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_53_1 : PLift (rest 46 53 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_53_1 : rest 46 53 19 = true := vizMemCalc_run_46_53_1.down
theorem row_46_53 : Rows 46 53 54 := single (bind run_46_53_0 run_46_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_59_0 : PLift (cut 46 59 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_59_0 : cut 46 59 0 7 = true := vizMemCalc_run_46_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_59_1 : PLift (cut 46 59 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_59_1 : cut 46 59 7 8 = true := vizMemCalc_run_46_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_59_2 : PLift (cut 46 59 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_59_2 : cut 46 59 15 14 = true := vizMemCalc_run_46_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_59_3 : PLift (rest 46 59 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_59_3 : rest 46 59 29 = true := vizMemCalc_run_46_59_3.down
theorem row_46_59 : Rows 46 59 60 := single (bind run_46_59_0 (bind run_46_59_1 (bind run_46_59_2 run_46_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_34_0 : PLift (rest 47 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_34_0 : rest 47 34 0 = true := vizMemCalc_run_47_34_0.down
theorem row_47_34 : Rows 47 34 35 := single run_47_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_52_0 : PLift (cut 48 52 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_52_0 : cut 48 52 0 39 = true := vizMemCalc_run_48_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_52_1 : PLift (rest 48 52 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_52_1 : rest 48 52 39 = true := vizMemCalc_run_48_52_1.down
theorem row_48_52 : Rows 48 52 53 := single (bind run_48_52_0 run_48_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_78_0 : PLift (rest 48 78 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_78_0 : rest 48 78 0 = true := vizMemCalc_run_48_78_0.down
theorem row_48_78 : Rows 48 78 79 := single run_48_78_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_40_0 : PLift (cut 49 40 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_40_0 : cut 49 40 0 20 = true := vizMemCalc_run_49_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_40_1 : PLift (cut 49 40 20 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_40_1 : cut 49 40 20 16 = true := vizMemCalc_run_49_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_40_2 : PLift (rest 49 40 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_40_2 : rest 49 40 36 = true := vizMemCalc_run_49_40_2.down
theorem row_49_40 : Rows 49 40 41 := single (bind run_49_40_0 (bind run_49_40_1 run_49_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_61_0 : PLift (cut 49 61 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_61_0 : cut 49 61 0 13 = true := vizMemCalc_run_49_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_61_1 : PLift (cut 49 61 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_61_1 : cut 49 61 13 7 = true := vizMemCalc_run_49_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_61_2 : PLift (cut 49 61 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_61_2 : cut 49 61 20 6 = true := vizMemCalc_run_49_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_61_3 : PLift (cut 49 61 26 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_61_3 : cut 49 61 26 9 = true := vizMemCalc_run_49_61_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_61_4 : PLift (rest 49 61 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_61_4 : rest 49 61 35 = true := vizMemCalc_run_49_61_4.down
theorem row_49_61 : Rows 49 61 62 := single (bind run_49_61_0 (bind run_49_61_1 (bind run_49_61_2 (bind run_49_61_3 run_49_61_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_42_0 : PLift (cut 51 42 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_42_0 : cut 51 42 0 15 = true := vizMemCalc_run_51_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_42_1 : PLift (cut 51 42 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_42_1 : cut 51 42 15 9 = true := vizMemCalc_run_51_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_42_2 : PLift (cut 51 42 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_42_2 : cut 51 42 24 8 = true := vizMemCalc_run_51_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_42_3 : PLift (rest 51 42 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_42_3 : rest 51 42 32 = true := vizMemCalc_run_51_42_3.down
theorem row_51_42 : Rows 51 42 43 := single (bind run_51_42_0 (bind run_51_42_1 (bind run_51_42_2 run_51_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_45_0 : PLift (cut 51 45 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_45_0 : cut 51 45 0 21 = true := vizMemCalc_run_51_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_45_1 : PLift (rest 51 45 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_45_1 : rest 51 45 21 = true := vizMemCalc_run_51_45_1.down
theorem row_51_45 : Rows 51 45 46 := single (bind run_51_45_0 run_51_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_94_0 : PLift (rest 51 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_94_0 : rest 51 94 0 = true := vizMemCalc_run_51_94_0.down
theorem row_51_94 : Rows 51 94 95 := single run_51_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_0 : PLift (many 55 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_0 : many 55 0 2 = true := vizMemCalc_run_55_0.down
theorem row_55_0 : Rows 55 0 2 := block run_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_33_0 : PLift (cut 55 33 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_33_0 : cut 55 33 0 21 = true := vizMemCalc_run_55_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_33_1 : PLift (cut 55 33 21 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_33_1 : cut 55 33 21 11 = true := vizMemCalc_run_55_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_33_2 : PLift (rest 55 33 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_33_2 : rest 55 33 32 = true := vizMemCalc_run_55_33_2.down
theorem row_55_33 : Rows 55 33 34 := single (bind run_55_33_0 (bind run_55_33_1 run_55_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_34_0 : PLift (cut 55 34 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_34_0 : cut 55 34 0 33 = true := vizMemCalc_run_55_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_34_1 : PLift (rest 55 34 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_34_1 : rest 55 34 33 = true := vizMemCalc_run_55_34_1.down
theorem row_55_34 : Rows 55 34 35 := single (bind run_55_34_0 run_55_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_58_0 : PLift (cut 55 58 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_58_0 : cut 55 58 0 26 = true := vizMemCalc_run_55_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_58_1 : PLift (rest 55 58 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_58_1 : rest 55 58 26 = true := vizMemCalc_run_55_58_1.down
theorem row_55_58 : Rows 55 58 59 := single (bind run_55_58_0 run_55_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_69 : PLift (many 58 69 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_58_69 : many 58 69 2 = true := vizMemCalc_run_58_69.down
theorem row_58_69 : Rows 58 69 71 := block run_58_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_115_0 : PLift (cut 58 115 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_115_0 : cut 58 115 0 8 = true := vizMemCalc_run_58_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_115_1 : PLift (cut 58 115 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_115_1 : cut 58 115 8 3 = true := vizMemCalc_run_58_115_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_115_2 : PLift (rest 58 115 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_115_2 : rest 58 115 11 = true := vizMemCalc_run_58_115_2.down
theorem row_58_115 : Rows 58 115 116 := single (bind run_58_115_0 (bind run_58_115_1 run_58_115_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_35_0 : PLift (cut 59 35 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_35_0 : cut 59 35 0 30 = true := vizMemCalc_run_59_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_35_1 : PLift (rest 59 35 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_35_1 : rest 59 35 30 = true := vizMemCalc_run_59_35_1.down
theorem row_59_35 : Rows 59 35 36 := single (bind run_59_35_0 run_59_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_0 : PLift (cut 59 47 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_0 : cut 59 47 0 13 = true := vizMemCalc_run_59_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_1 : PLift (cut 59 47 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_1 : cut 59 47 13 9 = true := vizMemCalc_run_59_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_2 : PLift (cut 59 47 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_2 : cut 59 47 22 4 = true := vizMemCalc_run_59_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_3 : PLift (cut 59 47 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_3 : cut 59 47 26 5 = true := vizMemCalc_run_59_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_4 : PLift (cut 59 47 31 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_4 : cut 59 47 31 7 = true := vizMemCalc_run_59_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_5 : PLift (cut 59 47 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_5 : cut 59 47 38 2 = true := vizMemCalc_run_59_47_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_6 : PLift (cut 59 47 40 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_47_6 : cut 59 47 40 4 = true := vizMemCalc_run_59_47_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_47_7 : PLift (rest 59 47 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_47_7 : rest 59 47 44 = true := vizMemCalc_run_59_47_7.down
theorem row_59_47 : Rows 59 47 48 := single (bind run_59_47_0 (bind run_59_47_1 (bind run_59_47_2 (bind run_59_47_3 (bind run_59_47_4 (bind run_59_47_5 (bind run_59_47_6 run_59_47_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_96_0 : PLift (rest 59 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_96_0 : rest 59 96 0 = true := vizMemCalc_run_59_96_0.down
theorem row_59_96 : Rows 59 96 97 := single run_59_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_117_0 : PLift (cut 59 117 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_117_0 : cut 59 117 0 8 = true := vizMemCalc_run_59_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_117_1 : PLift (rest 59 117 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_117_1 : rest 59 117 8 = true := vizMemCalc_run_59_117_1.down
theorem row_59_117 : Rows 59 117 118 := single (bind run_59_117_0 run_59_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_15_0 : PLift (cut 62 15 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_62_15_0 : cut 62 15 0 6 = true := vizMemCalc_run_62_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_15_1 : PLift (rest 62 15 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_15_1 : rest 62 15 6 = true := vizMemCalc_run_62_15_1.down
theorem row_62_15 : Rows 62 15 16 := single (bind run_62_15_0 run_62_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_42 : PLift (many 62 42 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_42 : many 62 42 8 = true := vizMemCalc_run_62_42.down
theorem row_62_42 : Rows 62 42 50 := block run_62_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_36_0 : PLift (cut 70 36 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_36_0 : cut 70 36 0 14 = true := vizMemCalc_run_70_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_36_1 : PLift (cut 70 36 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_36_1 : cut 70 36 14 10 = true := vizMemCalc_run_70_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_36_2 : PLift (cut 70 36 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_36_2 : cut 70 36 24 5 = true := vizMemCalc_run_70_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_36_3 : PLift (rest 70 36 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_36_3 : rest 70 36 29 = true := vizMemCalc_run_70_36_3.down
theorem row_70_36 : Rows 70 36 37 := single (bind run_70_36_0 (bind run_70_36_1 (bind run_70_36_2 run_70_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_74_0 : PLift (cut 70 74 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_74_0 : cut 70 74 0 17 = true := vizMemCalc_run_70_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_74_1 : PLift (rest 70 74 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_74_1 : rest 70 74 17 = true := vizMemCalc_run_70_74_1.down
theorem row_70_74 : Rows 70 74 75 := single (bind run_70_74_0 run_70_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_83_0 : PLift (cut 72 83 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_83_0 : cut 72 83 0 10 = true := vizMemCalc_run_72_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_83_1 : PLift (cut 72 83 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_83_1 : cut 72 83 10 2 = true := vizMemCalc_run_72_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_83_2 : PLift (cut 72 83 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_83_2 : cut 72 83 12 8 = true := vizMemCalc_run_72_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_83_3 : PLift (cut 72 83 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_83_3 : cut 72 83 20 5 = true := vizMemCalc_run_72_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_83_4 : PLift (rest 72 83 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_83_4 : rest 72 83 25 = true := vizMemCalc_run_72_83_4.down
theorem row_72_83 : Rows 72 83 84 := single (bind run_72_83_0 (bind run_72_83_1 (bind run_72_83_2 (bind run_72_83_3 run_72_83_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_119_0 : PLift (rest 72 119 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_119_0 : rest 72 119 0 = true := vizMemCalc_run_72_119_0.down
theorem row_72_119 : Rows 72 119 120 := single run_72_119_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_64_0 : PLift (cut 73 64 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_64_0 : cut 73 64 0 15 = true := vizMemCalc_run_73_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_64_1 : PLift (rest 73 64 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_64_1 : rest 73 64 15 = true := vizMemCalc_run_73_64_1.down
theorem row_73_64 : Rows 73 64 65 := single (bind run_73_64_0 run_73_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_76_0 : PLift (cut 73 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_76_0 : cut 73 76 0 9 = true := vizMemCalc_run_73_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_76_1 : PLift (cut 73 76 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_76_1 : cut 73 76 9 6 = true := vizMemCalc_run_73_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_76_2 : PLift (cut 73 76 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_76_2 : cut 73 76 15 10 = true := vizMemCalc_run_73_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_76_3 : PLift (rest 73 76 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_76_3 : rest 73 76 25 = true := vizMemCalc_run_73_76_3.down
theorem row_73_76 : Rows 73 76 77 := single (bind run_73_76_0 (bind run_73_76_1 (bind run_73_76_2 run_73_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_116_0 : PLift (rest 73 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_116_0 : rest 73 116 0 = true := vizMemCalc_run_73_116_0.down
theorem row_73_116 : Rows 73 116 117 := single run_73_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_67_0 : PLift (rest 74 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_67_0 : rest 74 67 0 = true := vizMemCalc_run_74_67_0.down
theorem row_74_67 : Rows 74 67 68 := single run_74_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_6_0 : PLift (rest 75 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_6_0 : rest 75 6 0 = true := vizMemCalc_run_75_6_0.down
theorem row_75_6 : Rows 75 6 7 := single run_75_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_42_0 : PLift (cut 75 42 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_42_0 : cut 75 42 0 21 = true := vizMemCalc_run_75_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_42_1 : PLift (cut 75 42 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_42_1 : cut 75 42 21 12 = true := vizMemCalc_run_75_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_42_2 : PLift (rest 75 42 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_42_2 : rest 75 42 33 = true := vizMemCalc_run_75_42_2.down
theorem row_75_42 : Rows 75 42 43 := single (bind run_75_42_0 (bind run_75_42_1 run_75_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_109_0 : PLift (cut 76 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_109_0 : cut 76 109 0 7 = true := vizMemCalc_run_76_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_109_1 : PLift (rest 76 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_109_1 : rest 76 109 7 = true := vizMemCalc_run_76_109_1.down
theorem row_76_109 : Rows 76 109 110 := single (bind run_76_109_0 run_76_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_24 : PLift (many 77 24 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_24 : many 77 24 2 = true := vizMemCalc_run_77_24.down
theorem row_77_24 : Rows 77 24 26 := block run_77_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_12_0 : PLift (cut 78 12 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_12_0 : cut 78 12 0 5 = true := vizMemCalc_run_78_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_12_1 : PLift (rest 78 12 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_12_1 : rest 78 12 5 = true := vizMemCalc_run_78_12_1.down
theorem row_78_12 : Rows 78 12 13 := single (bind run_78_12_0 run_78_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_60 : PLift (many 79 60 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_60 : many 79 60 5 = true := vizMemCalc_run_79_60.down
theorem row_79_60 : Rows 79 60 65 := block run_79_60

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_0 : PLift (cut 80 50 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_0 : cut 80 50 0 7 = true := vizMemCalc_run_80_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_1 : PLift (cut 80 50 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_1 : cut 80 50 7 6 = true := vizMemCalc_run_80_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_2 : PLift (cut 80 50 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_2 : cut 80 50 13 6 = true := vizMemCalc_run_80_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_3 : PLift (cut 80 50 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_3 : cut 80 50 19 1 = true := vizMemCalc_run_80_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_4 : PLift (cut 80 50 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_4 : cut 80 50 20 3 = true := vizMemCalc_run_80_50_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_5 : PLift (cut 80 50 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_50_5 : cut 80 50 23 8 = true := vizMemCalc_run_80_50_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_50_6 : PLift (rest 80 50 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_50_6 : rest 80 50 31 = true := vizMemCalc_run_80_50_6.down
theorem row_80_50 : Rows 80 50 51 := single (bind run_80_50_0 (bind run_80_50_1 (bind run_80_50_2 (bind run_80_50_3 (bind run_80_50_4 (bind run_80_50_5 run_80_50_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_46_0 : PLift (cut 81 46 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_46_0 : cut 81 46 0 18 = true := vizMemCalc_run_81_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_46_1 : PLift (rest 81 46 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_46_1 : rest 81 46 18 = true := vizMemCalc_run_81_46_1.down
theorem row_81_46 : Rows 81 46 47 := single (bind run_81_46_0 run_81_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_57_0 : PLift (rest 81 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_57_0 : rest 81 57 0 = true := vizMemCalc_run_81_57_0.down
theorem row_81_57 : Rows 81 57 58 := single run_81_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_71 : PLift (many 86 71 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_71 : many 86 71 6 = true := vizMemCalc_run_86_71.down
theorem row_86_71 : Rows 86 71 77 := block run_86_71

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_53_0 : PLift (cut 87 53 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_53_0 : cut 87 53 0 15 = true := vizMemCalc_run_87_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_53_1 : PLift (cut 87 53 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_53_1 : cut 87 53 15 2 = true := vizMemCalc_run_87_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_53_2 : PLift (cut 87 53 17 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_53_2 : cut 87 53 17 11 = true := vizMemCalc_run_87_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_53_3 : PLift (rest 87 53 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_53_3 : rest 87 53 28 = true := vizMemCalc_run_87_53_3.down
theorem row_87_53 : Rows 87 53 54 := single (bind run_87_53_0 (bind run_87_53_1 (bind run_87_53_2 run_87_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_13_0 : PLift (rest 88 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_13_0 : rest 88 13 0 = true := vizMemCalc_run_88_13_0.down
theorem row_88_13 : Rows 88 13 14 := single run_88_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_20_0 : PLift (cut 90 20 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_20_0 : cut 90 20 0 40 = true := vizMemCalc_run_90_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_20_1 : PLift (rest 90 20 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_20_1 : rest 90 20 40 = true := vizMemCalc_run_90_20_1.down
theorem row_90_20 : Rows 90 20 21 := single (bind run_90_20_0 run_90_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_33_0 : PLift (cut 90 33 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_33_0 : cut 90 33 0 29 = true := vizMemCalc_run_90_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_33_1 : PLift (cut 90 33 29 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_33_1 : cut 90 33 29 20 = true := vizMemCalc_run_90_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_33_2 : PLift (rest 90 33 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_33_2 : rest 90 33 49 = true := vizMemCalc_run_90_33_2.down
theorem row_90_33 : Rows 90 33 34 := single (bind run_90_33_0 (bind run_90_33_1 run_90_33_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_70_0 : PLift (cut 90 70 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_70_0 : cut 90 70 0 9 = true := vizMemCalc_run_90_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_70_1 : PLift (cut 90 70 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_70_1 : cut 90 70 9 10 = true := vizMemCalc_run_90_70_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_70_2 : PLift (rest 90 70 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_70_2 : rest 90 70 19 = true := vizMemCalc_run_90_70_2.down
theorem row_90_70 : Rows 90 70 71 := single (bind run_90_70_0 (bind run_90_70_1 run_90_70_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_91_0 : PLift (rest 90 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_91_0 : rest 90 91 0 = true := vizMemCalc_run_90_91_0.down
theorem row_90_91 : Rows 90 91 92 := single run_90_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_42_0 : PLift (cut 97 42 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_42_0 : cut 97 42 0 19 = true := vizMemCalc_run_97_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_42_1 : PLift (rest 97 42 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_42_1 : rest 97 42 19 = true := vizMemCalc_run_97_42_1.down
theorem row_97_42 : Rows 97 42 43 := single (bind run_97_42_0 run_97_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_10 : PLift (many 98 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_10 : many 98 10 2 = true := vizMemCalc_run_98_10.down
theorem row_98_10 : Rows 98 10 12 := block run_98_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_0_0 : PLift (cut 100 0 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_0_0 : cut 100 0 0 3 = true := vizMemCalc_run_100_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_0_1 : PLift (rest 100 0 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_0_1 : rest 100 0 3 = true := vizMemCalc_run_100_0_1.down
theorem row_100_0 : Rows 100 0 1 := single (bind run_100_0_0 run_100_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_17_0 : PLift (cut 100 17 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_17_0 : cut 100 17 0 6 = true := vizMemCalc_run_100_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_17_1 : PLift (cut 100 17 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_17_1 : cut 100 17 6 1 = true := vizMemCalc_run_100_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_17_2 : PLift (cut 100 17 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_17_2 : cut 100 17 7 2 = true := vizMemCalc_run_100_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_17_3 : PLift (rest 100 17 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_17_3 : rest 100 17 9 = true := vizMemCalc_run_100_17_3.down
theorem row_100_17 : Rows 100 17 18 := single (bind run_100_17_0 (bind run_100_17_1 (bind run_100_17_2 run_100_17_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_10 : PLift (many 101 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_10 : many 101 10 2 = true := vizMemCalc_run_101_10.down
theorem row_101_10 : Rows 101 10 12 := block run_101_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_23_0 : PLift (cut 102 23 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_23_0 : cut 102 23 0 12 = true := vizMemCalc_run_102_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_23_1 : PLift (cut 102 23 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_23_1 : cut 102 23 12 14 = true := vizMemCalc_run_102_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_23_2 : PLift (rest 102 23 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_23_2 : rest 102 23 26 = true := vizMemCalc_run_102_23_2.down
theorem row_102_23 : Rows 102 23 24 := single (bind run_102_23_0 (bind run_102_23_1 run_102_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_33_0 : PLift (cut 102 33 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_33_0 : cut 102 33 0 8 = true := vizMemCalc_run_102_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_33_1 : PLift (cut 102 33 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_33_1 : cut 102 33 8 5 = true := vizMemCalc_run_102_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_33_2 : PLift (cut 102 33 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_33_2 : cut 102 33 13 7 = true := vizMemCalc_run_102_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_33_3 : PLift (cut 102 33 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_33_3 : cut 102 33 20 6 = true := vizMemCalc_run_102_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_33_4 : PLift (rest 102 33 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_33_4 : rest 102 33 26 = true := vizMemCalc_run_102_33_4.down
theorem row_102_33 : Rows 102 33 34 := single (bind run_102_33_0 (bind run_102_33_1 (bind run_102_33_2 (bind run_102_33_3 run_102_33_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_104_0 : PLift (rest 102 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_104_0 : rest 102 104 0 = true := vizMemCalc_run_102_104_0.down
theorem row_102_104 : Rows 102 104 105 := single run_102_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_82_0 : PLift (cut 105 82 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_82_0 : cut 105 82 0 14 = true := vizMemCalc_run_105_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_82_1 : PLift (rest 105 82 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_82_1 : rest 105 82 14 = true := vizMemCalc_run_105_82_1.down
theorem row_105_82 : Rows 105 82 83 := single (bind run_105_82_0 run_105_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_20 : PLift (many 107 20 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_20 : many 107 20 4 = true := vizMemCalc_run_107_20.down
theorem row_107_20 : Rows 107 20 24 := block run_107_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_74_0 : PLift (rest 118 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_74_0 : rest 118 74 0 = true := vizMemCalc_run_118_74_0.down
theorem row_118_74 : Rows 118 74 75 := single run_118_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_31 : PLift (many 121 31 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_31 : many 121 31 2 = true := vizMemCalc_run_121_31.down
theorem row_121_31 : Rows 121 31 33 := block run_121_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_0_0 : PLift (cut 123 0 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_0_0 : cut 123 0 0 2 = true := vizMemCalc_run_123_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_0_1 : PLift (cut 123 0 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_0_1 : cut 123 0 2 3 = true := vizMemCalc_run_123_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_0_2 : PLift (rest 123 0 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_0_2 : rest 123 0 5 = true := vizMemCalc_run_123_0_2.down
theorem row_123_0 : Rows 123 0 1 := single (bind run_123_0_0 (bind run_123_0_1 run_123_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_83 : PLift (many 124 83 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_83 : many 124 83 11 = true := vizMemCalc_run_124_83.down
theorem row_124_83 : Rows 124 83 94 := block run_124_83

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_8_0 : PLift (cut 125 8 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_8_0 : cut 125 8 0 11 = true := vizMemCalc_run_125_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_8_1 : PLift (cut 125 8 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_8_1 : cut 125 8 11 2 = true := vizMemCalc_run_125_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_8_2 : PLift (rest 125 8 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_8_2 : rest 125 8 13 = true := vizMemCalc_run_125_8_2.down
theorem row_125_8 : Rows 125 8 9 := single (bind run_125_8_0 (bind run_125_8_1 run_125_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_40_0 : PLift (cut 125 40 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_40_0 : cut 125 40 0 33 = true := vizMemCalc_run_125_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_40_1 : PLift (rest 125 40 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_40_1 : rest 125 40 33 = true := vizMemCalc_run_125_40_1.down
theorem row_125_40 : Rows 125 40 41 := single (bind run_125_40_0 run_125_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_7_0 : PLift (rest 126 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_7_0 : rest 126 7 0 = true := vizMemCalc_run_126_7_0.down
theorem row_126_7 : Rows 126 7 8 := single run_126_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_41_0 : PLift (cut 127 41 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_41_0 : cut 127 41 0 6 = true := vizMemCalc_run_127_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_41_1 : PLift (cut 127 41 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_41_1 : cut 127 41 6 2 = true := vizMemCalc_run_127_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_41_2 : PLift (cut 127 41 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_41_2 : cut 127 41 8 3 = true := vizMemCalc_run_127_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_41_3 : PLift (cut 127 41 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_41_3 : cut 127 41 11 1 = true := vizMemCalc_run_127_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_41_4 : PLift (rest 127 41 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_41_4 : rest 127 41 12 = true := vizMemCalc_run_127_41_4.down
theorem row_127_41 : Rows 127 41 42 := single (bind run_127_41_0 (bind run_127_41_1 (bind run_127_41_2 (bind run_127_41_3 run_127_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_55_0 : PLift (rest 128 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_55_0 : rest 128 55 0 = true := vizMemCalc_run_128_55_0.down
theorem row_128_55 : Rows 128 55 56 := single run_128_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_28_0 : PLift (cut 129 28 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_28_0 : cut 129 28 0 22 = true := vizMemCalc_run_129_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_28_1 : PLift (cut 129 28 22 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_28_1 : cut 129 28 22 13 = true := vizMemCalc_run_129_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_28_2 : PLift (rest 129 28 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_28_2 : rest 129 28 35 = true := vizMemCalc_run_129_28_2.down
theorem row_129_28 : Rows 129 28 29 := single (bind run_129_28_0 (bind run_129_28_1 run_129_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_38_0 : PLift (cut 129 38 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_38_0 : cut 129 38 0 15 = true := vizMemCalc_run_129_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_38_1 : PLift (cut 129 38 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_38_1 : cut 129 38 15 12 = true := vizMemCalc_run_129_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_38_2 : PLift (rest 129 38 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_38_2 : rest 129 38 27 = true := vizMemCalc_run_129_38_2.down
theorem row_129_38 : Rows 129 38 39 := single (bind run_129_38_0 (bind run_129_38_1 run_129_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_80_0 : PLift (cut 129 80 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_80_0 : cut 129 80 0 17 = true := vizMemCalc_run_129_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_80_1 : PLift (cut 129 80 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_80_1 : cut 129 80 17 12 = true := vizMemCalc_run_129_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_80_2 : PLift (rest 129 80 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_80_2 : rest 129 80 29 = true := vizMemCalc_run_129_80_2.down
theorem row_129_80 : Rows 129 80 81 := single (bind run_129_80_0 (bind run_129_80_1 run_129_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_100_0 : PLift (cut 129 100 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_100_0 : cut 129 100 0 8 = true := vizMemCalc_run_129_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_100_1 : PLift (rest 129 100 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_100_1 : rest 129 100 8 = true := vizMemCalc_run_129_100_1.down
theorem row_129_100 : Rows 129 100 101 := single (bind run_129_100_0 run_129_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_22_0 : PLift (cut 130 22 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_22_0 : cut 130 22 0 8 = true := vizMemCalc_run_130_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_22_1 : PLift (rest 130 22 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_22_1 : rest 130 22 8 = true := vizMemCalc_run_130_22_1.down
theorem row_130_22 : Rows 130 22 23 := single (bind run_130_22_0 run_130_22_1)


end KTen.SupportBatch
