import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_0_0 : PLift (rest 11 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_11_0_0 : rest 11 0 0 = true := vizMemCalc_run_11_0_0.down
theorem row_11_0 : Rows 11 0 1 := single run_11_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_1_0 : PLift (rest 11 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_11_1_0 : rest 11 1 0 = true := vizMemCalc_run_11_1_0.down
theorem row_11_1 : Rows 11 1 2 := single run_11_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_2_0 : PLift (cut 13 2 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_13_2_0 : cut 13 2 0 2 = true := vizMemCalc_run_13_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_13_2_1 : PLift (rest 13 2 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_13_2_1 : rest 13 2 2 = true := vizMemCalc_run_13_2_1.down
theorem row_13_2 : Rows 13 2 3 := single (bind run_13_2_0 run_13_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_8 : PLift (many 24 8 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_24_8 : many 24 8 10 = true := vizMemCalc_run_24_8.down
theorem row_24_8 : Rows 24 8 18 := block run_24_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_43 : PLift (many 28 43 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_43 : many 28 43 9 = true := vizMemCalc_run_28_43.down
theorem row_28_43 : Rows 28 43 52 := block run_28_43

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_30_0 : PLift (cut 45 30 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_30_0 : cut 45 30 0 22 = true := vizMemCalc_run_45_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_30_1 : PLift (rest 45 30 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_30_1 : rest 45 30 22 = true := vizMemCalc_run_45_30_1.down
theorem row_45_30 : Rows 45 30 31 := single (bind run_45_30_0 run_45_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_50_0 : PLift (cut 45 50 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_50_0 : cut 45 50 0 7 = true := vizMemCalc_run_45_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_50_1 : PLift (cut 45 50 7 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_50_1 : cut 45 50 7 15 = true := vizMemCalc_run_45_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_50_2 : PLift (cut 45 50 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_50_2 : cut 45 50 22 10 = true := vizMemCalc_run_45_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_50_3 : PLift (rest 45 50 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_50_3 : rest 45 50 32 = true := vizMemCalc_run_45_50_3.down
theorem row_45_50 : Rows 45 50 51 := single (bind run_45_50_0 (bind run_45_50_1 (bind run_45_50_2 run_45_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_49_0 : PLift (cut 49 49 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_49_0 : cut 49 49 0 30 = true := vizMemCalc_run_49_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_49_1 : PLift (rest 49 49 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_49_1 : rest 49 49 30 = true := vizMemCalc_run_49_49_1.down
theorem row_49_49 : Rows 49 49 50 := single (bind run_49_49_0 run_49_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_94_0 : PLift (rest 50 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_94_0 : rest 50 94 0 = true := vizMemCalc_run_50_94_0.down
theorem row_50_94 : Rows 50 94 95 := single run_50_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_52_0 : PLift (rest 51 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_52_0 : rest 51 52 0 = true := vizMemCalc_run_51_52_0.down
theorem row_51_52 : Rows 51 52 53 := single run_51_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_28_0 : PLift (cut 52 28 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_28_0 : cut 52 28 0 25 = true := vizMemCalc_run_52_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_28_1 : PLift (rest 52 28 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_28_1 : rest 52 28 25 = true := vizMemCalc_run_52_28_1.down
theorem row_52_28 : Rows 52 28 29 := single (bind run_52_28_0 run_52_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_60_0 : PLift (cut 55 60 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_60_0 : cut 55 60 0 20 = true := vizMemCalc_run_55_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_60_1 : PLift (cut 55 60 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_60_1 : cut 55 60 20 13 = true := vizMemCalc_run_55_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_60_2 : PLift (rest 55 60 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_60_2 : rest 55 60 33 = true := vizMemCalc_run_55_60_2.down
theorem row_55_60 : Rows 55 60 61 := single (bind run_55_60_0 (bind run_55_60_1 run_55_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_1_0 : PLift (cut 58 1 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_1_0 : cut 58 1 0 8 = true := vizMemCalc_run_58_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_1_1 : PLift (cut 58 1 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_1_1 : cut 58 1 8 11 = true := vizMemCalc_run_58_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_1_2 : PLift (rest 58 1 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_1_2 : rest 58 1 19 = true := vizMemCalc_run_58_1_2.down
theorem row_58_1 : Rows 58 1 2 := single (bind run_58_1_0 (bind run_58_1_1 run_58_1_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_75_0 : PLift (cut 58 75 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_75_0 : cut 58 75 0 6 = true := vizMemCalc_run_58_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_75_1 : PLift (cut 58 75 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_75_1 : cut 58 75 6 5 = true := vizMemCalc_run_58_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_75_2 : PLift (rest 58 75 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_75_2 : rest 58 75 11 = true := vizMemCalc_run_58_75_2.down
theorem row_58_75 : Rows 58 75 76 := single (bind run_58_75_0 (bind run_58_75_1 run_58_75_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_34_0 : PLift (cut 59 34 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_34_0 : cut 59 34 0 27 = true := vizMemCalc_run_59_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_34_1 : PLift (rest 59 34 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_34_1 : rest 59 34 27 = true := vizMemCalc_run_59_34_1.down
theorem row_59_34 : Rows 59 34 35 := single (bind run_59_34_0 run_59_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_13 : PLift (many 65 13 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_13 : many 65 13 4 = true := vizMemCalc_run_65_13.down
theorem row_65_13 : Rows 65 13 17 := block run_65_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_14 : PLift (many 70 14 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_14 : many 70 14 3 = true := vizMemCalc_run_70_14.down
theorem row_70_14 : Rows 70 14 17 := block run_70_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_26_0 : PLift (rest 70 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_26_0 : rest 70 26 0 = true := vizMemCalc_run_70_26_0.down
theorem row_70_26 : Rows 70 26 27 := single run_70_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_33_0 : PLift (rest 70 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_33_0 : rest 70 33 0 = true := vizMemCalc_run_70_33_0.down
theorem row_70_33 : Rows 70 33 34 := single run_70_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_54_0 : PLift (cut 71 54 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_54_0 : cut 71 54 0 23 = true := vizMemCalc_run_71_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_54_1 : PLift (cut 71 54 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_54_1 : cut 71 54 23 15 = true := vizMemCalc_run_71_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_54_2 : PLift (rest 71 54 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_54_2 : rest 71 54 38 = true := vizMemCalc_run_71_54_2.down
theorem row_71_54 : Rows 71 54 55 := single (bind run_71_54_0 (bind run_71_54_1 run_71_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_29_0 : PLift (cut 72 29 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_29_0 : cut 72 29 0 11 = true := vizMemCalc_run_72_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_29_1 : PLift (cut 72 29 11 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_29_1 : cut 72 29 11 12 = true := vizMemCalc_run_72_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_29_2 : PLift (rest 72 29 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_29_2 : rest 72 29 23 = true := vizMemCalc_run_72_29_2.down
theorem row_72_29 : Rows 72 29 30 := single (bind run_72_29_0 (bind run_72_29_1 run_72_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_44_0 : PLift (cut 72 44 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_44_0 : cut 72 44 0 10 = true := vizMemCalc_run_72_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_44_1 : PLift (cut 72 44 10 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_44_1 : cut 72 44 10 19 = true := vizMemCalc_run_72_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_44_2 : PLift (rest 72 44 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_44_2 : rest 72 44 29 = true := vizMemCalc_run_72_44_2.down
theorem row_72_44 : Rows 72 44 45 := single (bind run_72_44_0 (bind run_72_44_1 run_72_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_92_0 : PLift (cut 72 92 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_92_0 : cut 72 92 0 10 = true := vizMemCalc_run_72_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_92_1 : PLift (cut 72 92 10 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_92_1 : cut 72 92 10 8 = true := vizMemCalc_run_72_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_92_2 : PLift (cut 72 92 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_92_2 : cut 72 92 18 5 = true := vizMemCalc_run_72_92_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_92_3 : PLift (rest 72 92 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_92_3 : rest 72 92 23 = true := vizMemCalc_run_72_92_3.down
theorem row_72_92 : Rows 72 92 93 := single (bind run_72_92_0 (bind run_72_92_1 (bind run_72_92_2 run_72_92_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_121_0 : PLift (cut 72 121 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_121_0 : cut 72 121 0 9 = true := vizMemCalc_run_72_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_121_1 : PLift (rest 72 121 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_121_1 : rest 72 121 9 = true := vizMemCalc_run_72_121_1.down
theorem row_72_121 : Rows 72 121 122 := single (bind run_72_121_0 run_72_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_47_0 : PLift (cut 73 47 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_47_0 : cut 73 47 0 13 = true := vizMemCalc_run_73_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_47_1 : PLift (cut 73 47 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_47_1 : cut 73 47 13 10 = true := vizMemCalc_run_73_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_47_2 : PLift (cut 73 47 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_47_2 : cut 73 47 23 5 = true := vizMemCalc_run_73_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_47_3 : PLift (rest 73 47 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_47_3 : rest 73 47 28 = true := vizMemCalc_run_73_47_3.down
theorem row_73_47 : Rows 73 47 48 := single (bind run_73_47_0 (bind run_73_47_1 (bind run_73_47_2 run_73_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_89_0 : PLift (cut 73 89 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_89_0 : cut 73 89 0 13 = true := vizMemCalc_run_73_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_89_1 : PLift (cut 73 89 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_89_1 : cut 73 89 13 11 = true := vizMemCalc_run_73_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_89_2 : PLift (rest 73 89 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_89_2 : rest 73 89 24 = true := vizMemCalc_run_73_89_2.down
theorem row_73_89 : Rows 73 89 90 := single (bind run_73_89_0 (bind run_73_89_1 run_73_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_94_0 : PLift (rest 73 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_94_0 : rest 73 94 0 = true := vizMemCalc_run_73_94_0.down
theorem row_73_94 : Rows 73 94 95 := single run_73_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_115_0 : PLift (cut 73 115 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_115_0 : cut 73 115 0 8 = true := vizMemCalc_run_73_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_115_1 : PLift (rest 73 115 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_115_1 : rest 73 115 8 = true := vizMemCalc_run_73_115_1.down
theorem row_73_115 : Rows 73 115 116 := single (bind run_73_115_0 run_73_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_119_0 : PLift (cut 74 119 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_119_0 : cut 74 119 0 8 = true := vizMemCalc_run_74_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_119_1 : PLift (rest 74 119 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_119_1 : rest 74 119 8 = true := vizMemCalc_run_74_119_1.down
theorem row_74_119 : Rows 74 119 120 := single (bind run_74_119_0 run_74_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_127_0 : PLift (cut 74 127 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_127_0 : cut 74 127 0 10 = true := vizMemCalc_run_74_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_127_1 : PLift (rest 74 127 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_127_1 : rest 74 127 10 = true := vizMemCalc_run_74_127_1.down
theorem row_74_127 : Rows 74 127 128 := single (bind run_74_127_0 run_74_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_19_0 : PLift (rest 75 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_19_0 : rest 75 19 0 = true := vizMemCalc_run_75_19_0.down
theorem row_75_19 : Rows 75 19 20 := single run_75_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_15_0 : PLift (cut 76 15 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_15_0 : cut 76 15 0 17 = true := vizMemCalc_run_76_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_15_1 : PLift (rest 76 15 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_15_1 : rest 76 15 17 = true := vizMemCalc_run_76_15_1.down
theorem row_76_15 : Rows 76 15 16 := single (bind run_76_15_0 run_76_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_66_0 : PLift (rest 76 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_66_0 : rest 76 66 0 = true := vizMemCalc_run_76_66_0.down
theorem row_76_66 : Rows 76 66 67 := single run_76_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_89_0 : PLift (cut 76 89 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_89_0 : cut 76 89 0 8 = true := vizMemCalc_run_76_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_89_1 : PLift (cut 76 89 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_89_1 : cut 76 89 8 6 = true := vizMemCalc_run_76_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_89_2 : PLift (cut 76 89 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_89_2 : cut 76 89 14 8 = true := vizMemCalc_run_76_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_89_3 : PLift (rest 76 89 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_89_3 : rest 76 89 22 = true := vizMemCalc_run_76_89_3.down
theorem row_76_89 : Rows 76 89 90 := single (bind run_76_89_0 (bind run_76_89_1 (bind run_76_89_2 run_76_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_0 : PLift (cut 76 96 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_0 : cut 76 96 0 9 = true := vizMemCalc_run_76_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_1 : PLift (cut 76 96 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_1 : cut 76 96 9 3 = true := vizMemCalc_run_76_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_2 : PLift (cut 76 96 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_2 : cut 76 96 12 2 = true := vizMemCalc_run_76_96_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_3 : PLift (cut 76 96 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_3 : cut 76 96 14 7 = true := vizMemCalc_run_76_96_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_4 : PLift (cut 76 96 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_4 : cut 76 96 21 5 = true := vizMemCalc_run_76_96_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_5 : PLift (cut 76 96 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_96_5 : cut 76 96 26 2 = true := vizMemCalc_run_76_96_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_96_6 : PLift (rest 76 96 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_96_6 : rest 76 96 28 = true := vizMemCalc_run_76_96_6.down
theorem row_76_96 : Rows 76 96 97 := single (bind run_76_96_0 (bind run_76_96_1 (bind run_76_96_2 (bind run_76_96_3 (bind run_76_96_4 (bind run_76_96_5 run_76_96_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_6 : PLift (many 78 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_6 : many 78 6 2 = true := vizMemCalc_run_78_6.down
theorem row_78_6 : Rows 78 6 8 := block run_78_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_29_0 : PLift (rest 78 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_29_0 : rest 78 29 0 = true := vizMemCalc_run_78_29_0.down
theorem row_78_29 : Rows 78 29 30 := single run_78_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_0 : PLift (cut 80 57 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_57_0 : cut 80 57 0 13 = true := vizMemCalc_run_80_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_1 : PLift (cut 80 57 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_57_1 : cut 80 57 13 5 = true := vizMemCalc_run_80_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_2 : PLift (cut 80 57 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_57_2 : cut 80 57 18 5 = true := vizMemCalc_run_80_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_3 : PLift (cut 80 57 23 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_57_3 : cut 80 57 23 11 = true := vizMemCalc_run_80_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_4 : PLift (cut 80 57 34 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_57_4 : cut 80 57 34 3 = true := vizMemCalc_run_80_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_57_5 : PLift (rest 80 57 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_57_5 : rest 80 57 37 = true := vizMemCalc_run_80_57_5.down
theorem row_80_57 : Rows 80 57 58 := single (bind run_80_57_0 (bind run_80_57_1 (bind run_80_57_2 (bind run_80_57_3 (bind run_80_57_4 run_80_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_78_0 : PLift (cut 80 78 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_78_0 : cut 80 78 0 9 = true := vizMemCalc_run_80_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_78_1 : PLift (cut 80 78 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_78_1 : cut 80 78 9 8 = true := vizMemCalc_run_80_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_78_2 : PLift (rest 80 78 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_78_2 : rest 80 78 17 = true := vizMemCalc_run_80_78_2.down
theorem row_80_78 : Rows 80 78 79 := single (bind run_80_78_0 (bind run_80_78_1 run_80_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_19_0 : PLift (cut 84 19 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_19_0 : cut 84 19 0 11 = true := vizMemCalc_run_84_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_19_1 : PLift (rest 84 19 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_19_1 : rest 84 19 11 = true := vizMemCalc_run_84_19_1.down
theorem row_84_19 : Rows 84 19 20 := single (bind run_84_19_0 run_84_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_52_0 : PLift (cut 84 52 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_52_0 : cut 84 52 0 23 = true := vizMemCalc_run_84_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_52_1 : PLift (rest 84 52 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_52_1 : rest 84 52 23 = true := vizMemCalc_run_84_52_1.down
theorem row_84_52 : Rows 84 52 53 := single (bind run_84_52_0 run_84_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_10_0 : PLift (cut 86 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_10_0 : cut 86 10 0 5 = true := vizMemCalc_run_86_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_10_1 : PLift (rest 86 10 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_10_1 : rest 86 10 5 = true := vizMemCalc_run_86_10_1.down
theorem row_86_10 : Rows 86 10 11 := single (bind run_86_10_0 run_86_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_33_0 : PLift (rest 87 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_33_0 : rest 87 33 0 = true := vizMemCalc_run_87_33_0.down
theorem row_87_33 : Rows 87 33 34 := single run_87_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_76_0 : PLift (cut 87 76 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_76_0 : cut 87 76 0 5 = true := vizMemCalc_run_87_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_76_1 : PLift (rest 87 76 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_76_1 : rest 87 76 5 = true := vizMemCalc_run_87_76_1.down
theorem row_87_76 : Rows 87 76 77 := single (bind run_87_76_0 run_87_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_7_0 : PLift (cut 88 7 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_7_0 : cut 88 7 0 17 = true := vizMemCalc_run_88_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_7_1 : PLift (cut 88 7 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_7_1 : cut 88 7 17 7 = true := vizMemCalc_run_88_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_7_2 : PLift (rest 88 7 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_7_2 : rest 88 7 24 = true := vizMemCalc_run_88_7_2.down
theorem row_88_7 : Rows 88 7 8 := single (bind run_88_7_0 (bind run_88_7_1 run_88_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_31_0 : PLift (cut 88 31 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_31_0 : cut 88 31 0 15 = true := vizMemCalc_run_88_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_31_1 : PLift (cut 88 31 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_31_1 : cut 88 31 15 12 = true := vizMemCalc_run_88_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_31_2 : PLift (cut 88 31 27 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_31_2 : cut 88 31 27 18 = true := vizMemCalc_run_88_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_31_3 : PLift (rest 88 31 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_31_3 : rest 88 31 45 = true := vizMemCalc_run_88_31_3.down
theorem row_88_31 : Rows 88 31 32 := single (bind run_88_31_0 (bind run_88_31_1 (bind run_88_31_2 run_88_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_83_0 : PLift (rest 88 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_83_0 : rest 88 83 0 = true := vizMemCalc_run_88_83_0.down
theorem row_88_83 : Rows 88 83 84 := single run_88_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_24_0 : PLift (rest 89 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_24_0 : rest 89 24 0 = true := vizMemCalc_run_89_24_0.down
theorem row_89_24 : Rows 89 24 25 := single run_89_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_36_0 : PLift (cut 89 36 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_36_0 : cut 89 36 0 22 = true := vizMemCalc_run_89_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_36_1 : PLift (cut 89 36 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_36_1 : cut 89 36 22 6 = true := vizMemCalc_run_89_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_36_2 : PLift (rest 89 36 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_36_2 : rest 89 36 28 = true := vizMemCalc_run_89_36_2.down
theorem row_89_36 : Rows 89 36 37 := single (bind run_89_36_0 (bind run_89_36_1 run_89_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_89_0 : PLift (rest 89 89 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_89_0 : rest 89 89 0 = true := vizMemCalc_run_89_89_0.down
theorem row_89_89 : Rows 89 89 90 := single run_89_89_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_0 : PLift (cut 90 17 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_0 : cut 90 17 0 1 = true := vizMemCalc_run_90_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_1 : PLift (cut 90 17 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_1 : cut 90 17 1 3 = true := vizMemCalc_run_90_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_2 : PLift (cut 90 17 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_2 : cut 90 17 4 7 = true := vizMemCalc_run_90_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_3 : PLift (cut 90 17 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_3 : cut 90 17 11 9 = true := vizMemCalc_run_90_17_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_4 : PLift (cut 90 17 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_4 : cut 90 17 20 1 = true := vizMemCalc_run_90_17_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_5 : PLift (cut 90 17 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_5 : cut 90 17 21 6 = true := vizMemCalc_run_90_17_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_6 : PLift (cut 90 17 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_17_6 : cut 90 17 27 6 = true := vizMemCalc_run_90_17_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_17_7 : PLift (rest 90 17 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_17_7 : rest 90 17 33 = true := vizMemCalc_run_90_17_7.down
theorem row_90_17 : Rows 90 17 18 := single (bind run_90_17_0 (bind run_90_17_1 (bind run_90_17_2 (bind run_90_17_3 (bind run_90_17_4 (bind run_90_17_5 (bind run_90_17_6 run_90_17_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_38_0 : PLift (cut 90 38 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_38_0 : cut 90 38 0 23 = true := vizMemCalc_run_90_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_38_1 : PLift (cut 90 38 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_38_1 : cut 90 38 23 10 = true := vizMemCalc_run_90_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_38_2 : PLift (rest 90 38 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_38_2 : rest 90 38 33 = true := vizMemCalc_run_90_38_2.down
theorem row_90_38 : Rows 90 38 39 := single (bind run_90_38_0 (bind run_90_38_1 run_90_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_0 : PLift (many 97 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_0 : many 97 0 3 = true := vizMemCalc_run_97_0.down
theorem row_97_0 : Rows 97 0 3 := block run_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_58_0 : PLift (cut 98 58 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_58_0 : cut 98 58 0 27 = true := vizMemCalc_run_98_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_58_1 : PLift (rest 98 58 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_58_1 : rest 98 58 27 = true := vizMemCalc_run_98_58_1.down
theorem row_98_58 : Rows 98 58 59 := single (bind run_98_58_0 run_98_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_58 : PLift (many 103 58 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_58 : many 103 58 2 = true := vizMemCalc_run_103_58.down
theorem row_103_58 : Rows 103 58 60 := block run_103_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_65 : PLift (many 103 65 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_65 : many 103 65 3 = true := vizMemCalc_run_103_65.down
theorem row_103_65 : Rows 103 65 68 := block run_103_65

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_68_0 : PLift (rest 103 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_68_0 : rest 103 68 0 = true := vizMemCalc_run_103_68_0.down
theorem row_103_68 : Rows 103 68 69 := single run_103_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_76_0 : PLift (cut 103 76 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_76_0 : cut 103 76 0 7 = true := vizMemCalc_run_103_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_76_1 : PLift (cut 103 76 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_76_1 : cut 103 76 7 3 = true := vizMemCalc_run_103_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_76_2 : PLift (cut 103 76 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_76_2 : cut 103 76 10 6 = true := vizMemCalc_run_103_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_76_3 : PLift (rest 103 76 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_76_3 : rest 103 76 16 = true := vizMemCalc_run_103_76_3.down
theorem row_103_76 : Rows 103 76 77 := single (bind run_103_76_0 (bind run_103_76_1 (bind run_103_76_2 run_103_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_82 : PLift (many 103 82 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_82 : many 103 82 4 = true := vizMemCalc_run_103_82.down
theorem row_103_82 : Rows 103 82 86 := block run_103_82

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_75_0 : PLift (cut 105 75 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_75_0 : cut 105 75 0 12 = true := vizMemCalc_run_105_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_75_1 : PLift (rest 105 75 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_75_1 : rest 105 75 12 = true := vizMemCalc_run_105_75_1.down
theorem row_105_75 : Rows 105 75 76 := single (bind run_105_75_0 run_105_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_84_0 : PLift (rest 105 84 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_84_0 : rest 105 84 0 = true := vizMemCalc_run_105_84_0.down
theorem row_105_84 : Rows 105 84 85 := single run_105_84_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_85_0 : PLift (cut 105 85 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_85_0 : cut 105 85 0 6 = true := vizMemCalc_run_105_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_85_1 : PLift (cut 105 85 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_85_1 : cut 105 85 6 7 = true := vizMemCalc_run_105_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_85_2 : PLift (cut 105 85 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_85_2 : cut 105 85 13 5 = true := vizMemCalc_run_105_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_85_3 : PLift (cut 105 85 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_85_3 : cut 105 85 18 2 = true := vizMemCalc_run_105_85_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_85_4 : PLift (rest 105 85 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_85_4 : rest 105 85 20 = true := vizMemCalc_run_105_85_4.down
theorem row_105_85 : Rows 105 85 86 := single (bind run_105_85_0 (bind run_105_85_1 (bind run_105_85_2 (bind run_105_85_3 run_105_85_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_116_0 : PLift (cut 105 116 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_116_0 : cut 105 116 0 11 = true := vizMemCalc_run_105_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_116_1 : PLift (rest 105 116 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_116_1 : rest 105 116 11 = true := vizMemCalc_run_105_116_1.down
theorem row_105_116 : Rows 105 116 117 := single (bind run_105_116_0 run_105_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_15 : PLift (many 110 15 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_110_15 : many 110 15 4 = true := vizMemCalc_run_110_15.down
theorem row_110_15 : Rows 110 15 19 := block run_110_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_29 : PLift (many 113 29 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_29 : many 113 29 3 = true := vizMemCalc_run_113_29.down
theorem row_113_29 : Rows 113 29 32 := block run_113_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_65_0 : PLift (cut 118 65 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_65_0 : cut 118 65 0 10 = true := vizMemCalc_run_118_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_65_1 : PLift (rest 118 65 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_65_1 : rest 118 65 10 = true := vizMemCalc_run_118_65_1.down
theorem row_118_65 : Rows 118 65 66 := single (bind run_118_65_0 run_118_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_102_0 : PLift (rest 118 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_102_0 : rest 118 102 0 = true := vizMemCalc_run_118_102_0.down
theorem row_118_102 : Rows 118 102 103 := single run_118_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_74_0 : PLift (cut 119 74 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_74_0 : cut 119 74 0 15 = true := vizMemCalc_run_119_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_74_1 : PLift (rest 119 74 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_74_1 : rest 119 74 15 = true := vizMemCalc_run_119_74_1.down
theorem row_119_74 : Rows 119 74 75 := single (bind run_119_74_0 run_119_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_15_0 : PLift (cut 121 15 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_15_0 : cut 121 15 0 9 = true := vizMemCalc_run_121_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_15_1 : PLift (rest 121 15 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_15_1 : rest 121 15 9 = true := vizMemCalc_run_121_15_1.down
theorem row_121_15 : Rows 121 15 16 := single (bind run_121_15_0 run_121_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_77_0 : PLift (cut 122 77 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_77_0 : cut 122 77 0 12 = true := vizMemCalc_run_122_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_77_1 : PLift (rest 122 77 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_77_1 : rest 122 77 12 = true := vizMemCalc_run_122_77_1.down
theorem row_122_77 : Rows 122 77 78 := single (bind run_122_77_0 run_122_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_21_0 : PLift (cut 127 21 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_21_0 : cut 127 21 0 17 = true := vizMemCalc_run_127_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_21_1 : PLift (rest 127 21 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_21_1 : rest 127 21 17 = true := vizMemCalc_run_127_21_1.down
theorem row_127_21 : Rows 127 21 22 := single (bind run_127_21_0 run_127_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_45_0 : PLift (rest 127 45 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_45_0 : rest 127 45 0 = true := vizMemCalc_run_127_45_0.down
theorem row_127_45 : Rows 127 45 46 := single run_127_45_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_52_0 : PLift (cut 127 52 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_52_0 : cut 127 52 0 10 = true := vizMemCalc_run_127_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_52_1 : PLift (cut 127 52 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_52_1 : cut 127 52 10 9 = true := vizMemCalc_run_127_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_52_2 : PLift (rest 127 52 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_52_2 : rest 127 52 19 = true := vizMemCalc_run_127_52_2.down
theorem row_127_52 : Rows 127 52 53 := single (bind run_127_52_0 (bind run_127_52_1 run_127_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_3_0 : PLift (rest 128 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_3_0 : rest 128 3 0 = true := vizMemCalc_run_128_3_0.down
theorem row_128_3 : Rows 128 3 4 := single run_128_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_24_0 : PLift (rest 129 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_24_0 : rest 129 24 0 = true := vizMemCalc_run_129_24_0.down
theorem row_129_24 : Rows 129 24 25 := single run_129_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_32_0 : PLift (cut 129 32 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_32_0 : cut 129 32 0 11 = true := vizMemCalc_run_129_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_32_1 : PLift (cut 129 32 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_32_1 : cut 129 32 11 7 = true := vizMemCalc_run_129_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_32_2 : PLift (cut 129 32 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_32_2 : cut 129 32 18 10 = true := vizMemCalc_run_129_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_32_3 : PLift (cut 129 32 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_32_3 : cut 129 32 28 9 = true := vizMemCalc_run_129_32_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_32_4 : PLift (rest 129 32 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_32_4 : rest 129 32 37 = true := vizMemCalc_run_129_32_4.down
theorem row_129_32 : Rows 129 32 33 := single (bind run_129_32_0 (bind run_129_32_1 (bind run_129_32_2 (bind run_129_32_3 run_129_32_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_53_0 : PLift (cut 129 53 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_53_0 : cut 129 53 0 16 = true := vizMemCalc_run_129_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_53_1 : PLift (cut 129 53 16 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_53_1 : cut 129 53 16 25 = true := vizMemCalc_run_129_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_53_2 : PLift (rest 129 53 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_53_2 : rest 129 53 41 = true := vizMemCalc_run_129_53_2.down
theorem row_129_53 : Rows 129 53 54 := single (bind run_129_53_0 (bind run_129_53_1 run_129_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_125_0 : PLift (rest 129 125 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_125_0 : rest 129 125 0 = true := vizMemCalc_run_129_125_0.down
theorem row_129_125 : Rows 129 125 126 := single run_129_125_0


end KTen.SupportBatch
