import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_6_0 : PLift (cut 6 6 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_6_0 : cut 6 6 0 4 = true := vizMemCalc_run_6_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_6_1 : PLift (rest 6 6 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_6_1 : rest 6 6 4 = true := vizMemCalc_run_6_6_1.down
theorem row_6_6 : Rows 6 6 7 := single (bind run_6_6_0 run_6_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_14_0 : PLift (rest 21 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_14_0 : rest 21 14 0 = true := vizMemCalc_run_21_14_0.down
theorem row_21_14 : Rows 21 14 15 := single run_21_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_17 : PLift (many 22 17 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_17 : many 22 17 3 = true := vizMemCalc_run_22_17.down
theorem row_22_17 : Rows 22 17 20 := block run_22_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_17_0 : PLift (cut 37 17 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_17_0 : cut 37 17 0 16 = true := vizMemCalc_run_37_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_17_1 : PLift (cut 37 17 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_17_1 : cut 37 17 16 5 = true := vizMemCalc_run_37_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_17_2 : PLift (cut 37 17 21 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_17_2 : cut 37 17 21 13 = true := vizMemCalc_run_37_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_17_3 : PLift (cut 37 17 34 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_17_3 : cut 37 17 34 3 = true := vizMemCalc_run_37_17_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_17_4 : PLift (rest 37 17 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_17_4 : rest 37 17 37 = true := vizMemCalc_run_37_17_4.down
theorem row_37_17 : Rows 37 17 18 := single (bind run_37_17_0 (bind run_37_17_1 (bind run_37_17_2 (bind run_37_17_3 run_37_17_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_45 : PLift (many 37 45 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_45 : many 37 45 2 = true := vizMemCalc_run_37_45.down
theorem row_37_45 : Rows 37 45 47 := block run_37_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_62_0 : PLift (cut 45 62 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_62_0 : cut 45 62 0 19 = true := vizMemCalc_run_45_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_62_1 : PLift (cut 45 62 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_62_1 : cut 45 62 19 9 = true := vizMemCalc_run_45_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_62_2 : PLift (rest 45 62 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_62_2 : rest 45 62 28 = true := vizMemCalc_run_45_62_2.down
theorem row_45_62 : Rows 45 62 63 := single (bind run_45_62_0 (bind run_45_62_1 run_45_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_0 : PLift (cut 46 45 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_45_0 : cut 46 45 0 8 = true := vizMemCalc_run_46_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_1 : PLift (cut 46 45 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_45_1 : cut 46 45 8 7 = true := vizMemCalc_run_46_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_2 : PLift (cut 46 45 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_45_2 : cut 46 45 15 5 = true := vizMemCalc_run_46_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_3 : PLift (cut 46 45 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_45_3 : cut 46 45 20 1 = true := vizMemCalc_run_46_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_4 : PLift (cut 46 45 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_45_4 : cut 46 45 21 5 = true := vizMemCalc_run_46_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_45_5 : PLift (rest 46 45 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_45_5 : rest 46 45 26 = true := vizMemCalc_run_46_45_5.down
theorem row_46_45 : Rows 46 45 46 := single (bind run_46_45_0 (bind run_46_45_1 (bind run_46_45_2 (bind run_46_45_3 (bind run_46_45_4 run_46_45_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_88 : PLift (many 46 88 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_88 : many 46 88 4 = true := vizMemCalc_run_46_88.down
theorem row_46_88 : Rows 46 88 92 := block run_46_88

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_48 : PLift (many 48 48 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_48 : many 48 48 2 = true := vizMemCalc_run_48_48.down
theorem row_48_48 : Rows 48 48 50 := block run_48_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_28_0 : PLift (cut 49 28 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_28_0 : cut 49 28 0 25 = true := vizMemCalc_run_49_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_28_1 : PLift (rest 49 28 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_28_1 : rest 49 28 25 = true := vizMemCalc_run_49_28_1.down
theorem row_49_28 : Rows 49 28 29 := single (bind run_49_28_0 run_49_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_47_0 : PLift (cut 49 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_47_0 : cut 49 47 0 11 = true := vizMemCalc_run_49_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_47_1 : PLift (cut 49 47 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_47_1 : cut 49 47 11 5 = true := vizMemCalc_run_49_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_47_2 : PLift (cut 49 47 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_47_2 : cut 49 47 16 6 = true := vizMemCalc_run_49_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_47_3 : PLift (cut 49 47 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_47_3 : cut 49 47 22 8 = true := vizMemCalc_run_49_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_47_4 : PLift (rest 49 47 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_47_4 : rest 49 47 30 = true := vizMemCalc_run_49_47_4.down
theorem row_49_47 : Rows 49 47 48 := single (bind run_49_47_0 (bind run_49_47_1 (bind run_49_47_2 (bind run_49_47_3 run_49_47_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_115_0 : PLift (rest 49 115 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_115_0 : rest 49 115 0 = true := vizMemCalc_run_49_115_0.down
theorem row_49_115 : Rows 49 115 116 := single run_49_115_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_9_0 : PLift (cut 50 9 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_9_0 : cut 50 9 0 29 = true := vizMemCalc_run_50_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_9_1 : PLift (rest 50 9 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_9_1 : rest 50 9 29 = true := vizMemCalc_run_50_9_1.down
theorem row_50_9 : Rows 50 9 10 := single (bind run_50_9_0 run_50_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_61_0 : PLift (cut 50 61 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_61_0 : cut 50 61 0 33 = true := vizMemCalc_run_50_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_61_1 : PLift (rest 50 61 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_61_1 : rest 50 61 33 = true := vizMemCalc_run_50_61_1.down
theorem row_50_61 : Rows 50 61 62 := single (bind run_50_61_0 run_50_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_80_0 : PLift (cut 50 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_80_0 : cut 50 80 0 11 = true := vizMemCalc_run_50_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_80_1 : PLift (cut 50 80 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_80_1 : cut 50 80 11 3 = true := vizMemCalc_run_50_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_80_2 : PLift (cut 50 80 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_80_2 : cut 50 80 14 10 = true := vizMemCalc_run_50_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_80_3 : PLift (cut 50 80 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_80_3 : cut 50 80 24 3 = true := vizMemCalc_run_50_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_80_4 : PLift (rest 50 80 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_80_4 : rest 50 80 27 = true := vizMemCalc_run_50_80_4.down
theorem row_50_80 : Rows 50 80 81 := single (bind run_50_80_0 (bind run_50_80_1 (bind run_50_80_2 (bind run_50_80_3 run_50_80_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_102 : PLift (many 50 102 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_102 : many 50 102 2 = true := vizMemCalc_run_50_102.down
theorem row_50_102 : Rows 50 102 104 := block run_50_102

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_55_0 : PLift (cut 51 55 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_55_0 : cut 51 55 0 9 = true := vizMemCalc_run_51_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_55_1 : PLift (cut 51 55 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_55_1 : cut 51 55 9 12 = true := vizMemCalc_run_51_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_55_2 : PLift (cut 51 55 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_55_2 : cut 51 55 21 9 = true := vizMemCalc_run_51_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_55_3 : PLift (rest 51 55 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_55_3 : rest 51 55 30 = true := vizMemCalc_run_51_55_3.down
theorem row_51_55 : Rows 51 55 56 := single (bind run_51_55_0 (bind run_51_55_1 (bind run_51_55_2 run_51_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_34_0 : PLift (cut 52 34 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_34_0 : cut 52 34 0 14 = true := vizMemCalc_run_52_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_34_1 : PLift (cut 52 34 14 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_34_1 : cut 52 34 14 28 = true := vizMemCalc_run_52_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_34_2 : PLift (rest 52 34 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_34_2 : rest 52 34 42 = true := vizMemCalc_run_52_34_2.down
theorem row_52_34 : Rows 52 34 35 := single (bind run_52_34_0 (bind run_52_34_1 run_52_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_63_0 : PLift (rest 52 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_63_0 : rest 52 63 0 = true := vizMemCalc_run_52_63_0.down
theorem row_52_63 : Rows 52 63 64 := single run_52_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_21_0 : PLift (cut 55 21 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_21_0 : cut 55 21 0 14 = true := vizMemCalc_run_55_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_21_1 : PLift (rest 55 21 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_21_1 : rest 55 21 14 = true := vizMemCalc_run_55_21_1.down
theorem row_55_21 : Rows 55 21 22 := single (bind run_55_21_0 run_55_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_53_0 : PLift (cut 55 53 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_53_0 : cut 55 53 0 25 = true := vizMemCalc_run_55_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_53_1 : PLift (rest 55 53 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_53_1 : rest 55 53 25 = true := vizMemCalc_run_55_53_1.down
theorem row_55_53 : Rows 55 53 54 := single (bind run_55_53_0 run_55_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_56_0 : PLift (cut 58 56 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_56_0 : cut 58 56 0 36 = true := vizMemCalc_run_58_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_56_1 : PLift (rest 58 56 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_56_1 : rest 58 56 36 = true := vizMemCalc_run_58_56_1.down
theorem row_58_56 : Rows 58 56 57 := single (bind run_58_56_0 run_58_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_62_0 : PLift (cut 58 62 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_62_0 : cut 58 62 0 19 = true := vizMemCalc_run_58_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_62_1 : PLift (cut 58 62 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_62_1 : cut 58 62 19 8 = true := vizMemCalc_run_58_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_62_2 : PLift (cut 58 62 27 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_62_2 : cut 58 62 27 12 = true := vizMemCalc_run_58_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_62_3 : PLift (rest 58 62 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_62_3 : rest 58 62 39 = true := vizMemCalc_run_58_62_3.down
theorem row_58_62 : Rows 58 62 63 := single (bind run_58_62_0 (bind run_58_62_1 (bind run_58_62_2 run_58_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_33_0 : PLift (cut 67 33 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_33_0 : cut 67 33 0 8 = true := vizMemCalc_run_67_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_33_1 : PLift (rest 67 33 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_33_1 : rest 67 33 8 = true := vizMemCalc_run_67_33_1.down
theorem row_67_33 : Rows 67 33 34 := single (bind run_67_33_0 run_67_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_3 : PLift (many 68 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_3 : many 68 3 2 = true := vizMemCalc_run_68_3.down
theorem row_68_3 : Rows 68 3 5 := block run_68_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_15_0 : PLift (rest 68 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_15_0 : rest 68 15 0 = true := vizMemCalc_run_68_15_0.down
theorem row_68_15 : Rows 68 15 16 := single run_68_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_1_0 : PLift (rest 69 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_1_0 : rest 69 1 0 = true := vizMemCalc_run_69_1_0.down
theorem row_69_1 : Rows 69 1 2 := single run_69_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_105_0 : PLift (cut 69 105 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_105_0 : cut 69 105 0 5 = true := vizMemCalc_run_69_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_105_1 : PLift (cut 69 105 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_105_1 : cut 69 105 5 5 = true := vizMemCalc_run_69_105_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_105_2 : PLift (rest 69 105 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_105_2 : rest 69 105 10 = true := vizMemCalc_run_69_105_2.down
theorem row_69_105 : Rows 69 105 106 := single (bind run_69_105_0 (bind run_69_105_1 run_69_105_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_34_0 : PLift (rest 70 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_34_0 : rest 70 34 0 = true := vizMemCalc_run_70_34_0.down
theorem row_70_34 : Rows 70 34 35 := single run_70_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_21_0 : PLift (cut 71 21 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_21_0 : cut 71 21 0 14 = true := vizMemCalc_run_71_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_21_1 : PLift (cut 71 21 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_21_1 : cut 71 21 14 8 = true := vizMemCalc_run_71_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_21_2 : PLift (cut 71 21 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_21_2 : cut 71 21 22 11 = true := vizMemCalc_run_71_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_21_3 : PLift (rest 71 21 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_21_3 : rest 71 21 33 = true := vizMemCalc_run_71_21_3.down
theorem row_71_21 : Rows 71 21 22 := single (bind run_71_21_0 (bind run_71_21_1 (bind run_71_21_2 run_71_21_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_32_0 : PLift (rest 71 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_32_0 : rest 71 32 0 = true := vizMemCalc_run_71_32_0.down
theorem row_71_32 : Rows 71 32 33 := single run_71_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_39_0 : PLift (cut 71 39 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_39_0 : cut 71 39 0 15 = true := vizMemCalc_run_71_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_39_1 : PLift (cut 71 39 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_39_1 : cut 71 39 15 12 = true := vizMemCalc_run_71_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_39_2 : PLift (rest 71 39 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_39_2 : rest 71 39 27 = true := vizMemCalc_run_71_39_2.down
theorem row_71_39 : Rows 71 39 40 := single (bind run_71_39_0 (bind run_71_39_1 run_71_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_25_0 : PLift (cut 72 25 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_25_0 : cut 72 25 0 13 = true := vizMemCalc_run_72_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_25_1 : PLift (rest 72 25 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_25_1 : rest 72 25 13 = true := vizMemCalc_run_72_25_1.down
theorem row_72_25 : Rows 72 25 26 := single (bind run_72_25_0 run_72_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_0 : PLift (cut 72 57 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_0 : cut 72 57 0 12 = true := vizMemCalc_run_72_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_1 : PLift (cut 72 57 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_1 : cut 72 57 12 6 = true := vizMemCalc_run_72_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_2 : PLift (cut 72 57 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_2 : cut 72 57 18 2 = true := vizMemCalc_run_72_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_3 : PLift (cut 72 57 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_3 : cut 72 57 20 5 = true := vizMemCalc_run_72_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_4 : PLift (cut 72 57 25 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_4 : cut 72 57 25 6 = true := vizMemCalc_run_72_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_5 : PLift (cut 72 57 31 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_57_5 : cut 72 57 31 7 = true := vizMemCalc_run_72_57_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_57_6 : PLift (rest 72 57 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_57_6 : rest 72 57 38 = true := vizMemCalc_run_72_57_6.down
theorem row_72_57 : Rows 72 57 58 := single (bind run_72_57_0 (bind run_72_57_1 (bind run_72_57_2 (bind run_72_57_3 (bind run_72_57_4 (bind run_72_57_5 run_72_57_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_110_0 : PLift (cut 73 110 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_110_0 : cut 73 110 0 9 = true := vizMemCalc_run_73_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_110_1 : PLift (rest 73 110 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_110_1 : rest 73 110 9 = true := vizMemCalc_run_73_110_1.down
theorem row_73_110 : Rows 73 110 111 := single (bind run_73_110_0 run_73_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_50_0 : PLift (cut 75 50 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_50_0 : cut 75 50 0 23 = true := vizMemCalc_run_75_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_50_1 : PLift (cut 75 50 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_50_1 : cut 75 50 23 8 = true := vizMemCalc_run_75_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_50_2 : PLift (rest 75 50 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_50_2 : rest 75 50 31 = true := vizMemCalc_run_75_50_2.down
theorem row_75_50 : Rows 75 50 51 := single (bind run_75_50_0 (bind run_75_50_1 run_75_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_62_0 : PLift (cut 75 62 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_62_0 : cut 75 62 0 10 = true := vizMemCalc_run_75_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_62_1 : PLift (cut 75 62 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_62_1 : cut 75 62 10 9 = true := vizMemCalc_run_75_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_62_2 : PLift (cut 75 62 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_62_2 : cut 75 62 19 6 = true := vizMemCalc_run_75_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_62_3 : PLift (rest 75 62 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_62_3 : rest 75 62 25 = true := vizMemCalc_run_75_62_3.down
theorem row_75_62 : Rows 75 62 63 := single (bind run_75_62_0 (bind run_75_62_1 (bind run_75_62_2 run_75_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_105 : PLift (many 75 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_105 : many 75 105 2 = true := vizMemCalc_run_75_105.down
theorem row_75_105 : Rows 75 105 107 := block run_75_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_73_0 : PLift (rest 76 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_73_0 : rest 76 73 0 = true := vizMemCalc_run_76_73_0.down
theorem row_76_73 : Rows 76 73 74 := single run_76_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_1_0 : PLift (rest 77 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_1_0 : rest 77 1 0 = true := vizMemCalc_run_77_1_0.down
theorem row_77_1 : Rows 77 1 2 := single run_77_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_1_0 : PLift (rest 79 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_1_0 : rest 79 1 0 = true := vizMemCalc_run_79_1_0.down
theorem row_79_1 : Rows 79 1 2 := single run_79_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_10_0 : PLift (cut 79 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_10_0 : cut 79 10 0 5 = true := vizMemCalc_run_79_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_10_1 : PLift (rest 79 10 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_10_1 : rest 79 10 5 = true := vizMemCalc_run_79_10_1.down
theorem row_79_10 : Rows 79 10 11 := single (bind run_79_10_0 run_79_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_83_0 : PLift (cut 80 83 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_83_0 : cut 80 83 0 9 = true := vizMemCalc_run_80_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_83_1 : PLift (cut 80 83 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_83_1 : cut 80 83 9 8 = true := vizMemCalc_run_80_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_83_2 : PLift (rest 80 83 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_83_2 : rest 80 83 17 = true := vizMemCalc_run_80_83_2.down
theorem row_80_83 : Rows 80 83 84 := single (bind run_80_83_0 (bind run_80_83_1 run_80_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_60_0 : PLift (rest 81 60 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_60_0 : rest 81 60 0 = true := vizMemCalc_run_81_60_0.down
theorem row_81_60 : Rows 81 60 61 := single run_81_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_104_0 : PLift (cut 82 104 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_104_0 : cut 82 104 0 7 = true := vizMemCalc_run_82_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_104_1 : PLift (cut 82 104 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_104_1 : cut 82 104 7 3 = true := vizMemCalc_run_82_104_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_104_2 : PLift (rest 82 104 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_104_2 : rest 82 104 10 = true := vizMemCalc_run_82_104_2.down
theorem row_82_104 : Rows 82 104 105 := single (bind run_82_104_0 (bind run_82_104_1 run_82_104_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_13_0 : PLift (cut 84 13 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_13_0 : cut 84 13 0 7 = true := vizMemCalc_run_84_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_13_1 : PLift (rest 84 13 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_13_1 : rest 84 13 7 = true := vizMemCalc_run_84_13_1.down
theorem row_84_13 : Rows 84 13 14 := single (bind run_84_13_0 run_84_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_43_0 : PLift (rest 84 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_43_0 : rest 84 43 0 = true := vizMemCalc_run_84_43_0.down
theorem row_84_43 : Rows 84 43 44 := single run_84_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_58_0 : PLift (cut 84 58 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_58_0 : cut 84 58 0 17 = true := vizMemCalc_run_84_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_58_1 : PLift (cut 84 58 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_58_1 : cut 84 58 17 3 = true := vizMemCalc_run_84_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_58_2 : PLift (cut 84 58 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_58_2 : cut 84 58 20 1 = true := vizMemCalc_run_84_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_58_3 : PLift (cut 84 58 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_58_3 : cut 84 58 21 1 = true := vizMemCalc_run_84_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_58_4 : PLift (rest 84 58 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_58_4 : rest 84 58 22 = true := vizMemCalc_run_84_58_4.down
theorem row_84_58 : Rows 84 58 59 := single (bind run_84_58_0 (bind run_84_58_1 (bind run_84_58_2 (bind run_84_58_3 run_84_58_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_43_0 : PLift (rest 86 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_43_0 : rest 86 43 0 = true := vizMemCalc_run_86_43_0.down
theorem row_86_43 : Rows 86 43 44 := single run_86_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_51_0 : PLift (rest 86 51 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_51_0 : rest 86 51 0 = true := vizMemCalc_run_86_51_0.down
theorem row_86_51 : Rows 86 51 52 := single run_86_51_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_55_0 : PLift (cut 88 55 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_55_0 : cut 88 55 0 20 = true := vizMemCalc_run_88_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_55_1 : PLift (cut 88 55 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_55_1 : cut 88 55 20 12 = true := vizMemCalc_run_88_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_55_2 : PLift (rest 88 55 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_55_2 : rest 88 55 32 = true := vizMemCalc_run_88_55_2.down
theorem row_88_55 : Rows 88 55 56 := single (bind run_88_55_0 (bind run_88_55_1 run_88_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_63_0 : PLift (cut 90 63 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_63_0 : cut 90 63 0 13 = true := vizMemCalc_run_90_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_63_1 : PLift (rest 90 63 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_63_1 : rest 90 63 13 = true := vizMemCalc_run_90_63_1.down
theorem row_90_63 : Rows 90 63 64 := single (bind run_90_63_0 run_90_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_130_0 : PLift (cut 90 130 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_130_0 : cut 90 130 0 10 = true := vizMemCalc_run_90_130_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_130_1 : PLift (rest 90 130 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_130_1 : rest 90 130 10 = true := vizMemCalc_run_90_130_1.down
theorem row_90_130 : Rows 90 130 131 := single (bind run_90_130_0 run_90_130_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_89_0 : PLift (cut 98 89 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_89_0 : cut 98 89 0 15 = true := vizMemCalc_run_98_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_89_1 : PLift (cut 98 89 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_89_1 : cut 98 89 15 9 = true := vizMemCalc_run_98_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_89_2 : PLift (rest 98 89 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_89_2 : rest 98 89 24 = true := vizMemCalc_run_98_89_2.down
theorem row_98_89 : Rows 98 89 90 := single (bind run_98_89_0 (bind run_98_89_1 run_98_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_96 : PLift (many 98 96 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_96 : many 98 96 2 = true := vizMemCalc_run_98_96.down
theorem row_98_96 : Rows 98 96 98 := block run_98_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_110_0 : PLift (cut 98 110 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_110_0 : cut 98 110 0 11 = true := vizMemCalc_run_98_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_110_1 : PLift (rest 98 110 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_110_1 : rest 98 110 11 = true := vizMemCalc_run_98_110_1.down
theorem row_98_110 : Rows 98 110 111 := single (bind run_98_110_0 run_98_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_121 : PLift (many 98 121 25 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_121 : many 98 121 25 = true := vizMemCalc_run_98_121.down
theorem row_98_121 : Rows 98 121 146 := block run_98_121

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_12_0 : PLift (rest 100 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_12_0 : rest 100 12 0 = true := vizMemCalc_run_100_12_0.down
theorem row_100_12 : Rows 100 12 13 := single run_100_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_39_0 : PLift (cut 101 39 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_39_0 : cut 101 39 0 10 = true := vizMemCalc_run_101_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_39_1 : PLift (rest 101 39 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_39_1 : rest 101 39 10 = true := vizMemCalc_run_101_39_1.down
theorem row_101_39 : Rows 101 39 40 := single (bind run_101_39_0 run_101_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_71_0 : PLift (cut 102 71 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_71_0 : cut 102 71 0 9 = true := vizMemCalc_run_102_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_71_1 : PLift (rest 102 71 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_71_1 : rest 102 71 9 = true := vizMemCalc_run_102_71_1.down
theorem row_102_71 : Rows 102 71 72 := single (bind run_102_71_0 run_102_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_111_0 : PLift (rest 102 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_111_0 : rest 102 111 0 = true := vizMemCalc_run_102_111_0.down
theorem row_102_111 : Rows 102 111 112 := single run_102_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_38_0 : PLift (cut 103 38 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_38_0 : cut 103 38 0 17 = true := vizMemCalc_run_103_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_38_1 : PLift (rest 103 38 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_38_1 : rest 103 38 17 = true := vizMemCalc_run_103_38_1.down
theorem row_103_38 : Rows 103 38 39 := single (bind run_103_38_0 run_103_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_23_0 : PLift (cut 105 23 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_23_0 : cut 105 23 0 21 = true := vizMemCalc_run_105_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_23_1 : PLift (rest 105 23 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_23_1 : rest 105 23 21 = true := vizMemCalc_run_105_23_1.down
theorem row_105_23 : Rows 105 23 24 := single (bind run_105_23_0 run_105_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_0 : PLift (cut 105 49 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_0 : cut 105 49 0 16 = true := vizMemCalc_run_105_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_1 : PLift (cut 105 49 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_1 : cut 105 49 16 5 = true := vizMemCalc_run_105_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_2 : PLift (cut 105 49 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_2 : cut 105 49 21 3 = true := vizMemCalc_run_105_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_3 : PLift (cut 105 49 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_3 : cut 105 49 24 5 = true := vizMemCalc_run_105_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_4 : PLift (cut 105 49 29 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_4 : cut 105 49 29 9 = true := vizMemCalc_run_105_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_5 : PLift (cut 105 49 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_49_5 : cut 105 49 38 2 = true := vizMemCalc_run_105_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_49_6 : PLift (rest 105 49 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_49_6 : rest 105 49 40 = true := vizMemCalc_run_105_49_6.down
theorem row_105_49 : Rows 105 49 50 := single (bind run_105_49_0 (bind run_105_49_1 (bind run_105_49_2 (bind run_105_49_3 (bind run_105_49_4 (bind run_105_49_5 run_105_49_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_74_0 : PLift (rest 105 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_74_0 : rest 105 74 0 = true := vizMemCalc_run_105_74_0.down
theorem row_105_74 : Rows 105 74 75 := single run_105_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_106_0 : PLift (cut 105 106 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_106_0 : cut 105 106 0 7 = true := vizMemCalc_run_105_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_106_1 : PLift (rest 105 106 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_106_1 : rest 105 106 7 = true := vizMemCalc_run_105_106_1.down
theorem row_105_106 : Rows 105 106 107 := single (bind run_105_106_0 run_105_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_10_0 : PLift (cut 109 10 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_109_10_0 : cut 109 10 0 10 = true := vizMemCalc_run_109_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_10_1 : PLift (rest 109 10 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_10_1 : rest 109 10 10 = true := vizMemCalc_run_109_10_1.down
theorem row_109_10 : Rows 109 10 11 := single (bind run_109_10_0 run_109_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_5_0 : PLift (rest 110 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_110_5_0 : rest 110 5 0 = true := vizMemCalc_run_110_5_0.down
theorem row_110_5 : Rows 110 5 6 := single run_110_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_50_0 : PLift (cut 118 50 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_50_0 : cut 118 50 0 21 = true := vizMemCalc_run_118_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_50_1 : PLift (cut 118 50 21 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_50_1 : cut 118 50 21 18 = true := vizMemCalc_run_118_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_50_2 : PLift (rest 118 50 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_50_2 : rest 118 50 39 = true := vizMemCalc_run_118_50_2.down
theorem row_118_50 : Rows 118 50 51 := single (bind run_118_50_0 (bind run_118_50_1 run_118_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_78_0 : PLift (cut 119 78 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_78_0 : cut 119 78 0 22 = true := vizMemCalc_run_119_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_78_1 : PLift (rest 119 78 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_78_1 : rest 119 78 22 = true := vizMemCalc_run_119_78_1.down
theorem row_119_78 : Rows 119 78 79 := single (bind run_119_78_0 run_119_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_75_0 : PLift (rest 122 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_75_0 : rest 122 75 0 = true := vizMemCalc_run_122_75_0.down
theorem row_122_75 : Rows 122 75 76 := single run_122_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_34_0 : PLift (rest 123 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_34_0 : rest 123 34 0 = true := vizMemCalc_run_123_34_0.down
theorem row_123_34 : Rows 123 34 35 := single run_123_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_10 : PLift (many 125 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_125_10 : many 125 10 2 = true := vizMemCalc_run_125_10.down
theorem row_125_10 : Rows 125 10 12 := block run_125_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_105_0 : PLift (rest 125 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_105_0 : rest 125 105 0 = true := vizMemCalc_run_125_105_0.down
theorem row_125_105 : Rows 125 105 106 := single run_125_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_21_0 : PLift (cut 126 21 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_21_0 : cut 126 21 0 10 = true := vizMemCalc_run_126_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_21_1 : PLift (rest 126 21 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_21_1 : rest 126 21 10 = true := vizMemCalc_run_126_21_1.down
theorem row_126_21 : Rows 126 21 22 := single (bind run_126_21_0 run_126_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_30_0 : PLift (cut 127 30 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_30_0 : cut 127 30 0 11 = true := vizMemCalc_run_127_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_30_1 : PLift (cut 127 30 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_30_1 : cut 127 30 11 14 = true := vizMemCalc_run_127_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_30_2 : PLift (rest 127 30 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_30_2 : rest 127 30 25 = true := vizMemCalc_run_127_30_2.down
theorem row_127_30 : Rows 127 30 31 := single (bind run_127_30_0 (bind run_127_30_1 run_127_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_56_0 : PLift (cut 129 56 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_56_0 : cut 129 56 0 28 = true := vizMemCalc_run_129_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_56_1 : PLift (cut 129 56 28 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_56_1 : cut 129 56 28 13 = true := vizMemCalc_run_129_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_56_2 : PLift (rest 129 56 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_56_2 : rest 129 56 41 = true := vizMemCalc_run_129_56_2.down
theorem row_129_56 : Rows 129 56 57 := single (bind run_129_56_0 (bind run_129_56_1 run_129_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_86_0 : PLift (cut 129 86 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_86_0 : cut 129 86 0 10 = true := vizMemCalc_run_129_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_86_1 : PLift (cut 129 86 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_86_1 : cut 129 86 10 5 = true := vizMemCalc_run_129_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_86_2 : PLift (cut 129 86 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_86_2 : cut 129 86 15 10 = true := vizMemCalc_run_129_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_86_3 : PLift (rest 129 86 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_86_3 : rest 129 86 25 = true := vizMemCalc_run_129_86_3.down
theorem row_129_86 : Rows 129 86 87 := single (bind run_129_86_0 (bind run_129_86_1 (bind run_129_86_2 run_129_86_3)))


end KTen.SupportBatch
