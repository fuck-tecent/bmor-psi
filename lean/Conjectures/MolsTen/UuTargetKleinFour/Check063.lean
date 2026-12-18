import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_19 : PLift (many 17 19 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_17_19 : many 17 19 7 = true := vizMemCalc_run_17_19.down
theorem row_17_19 : Rows 17 19 26 := block run_17_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_1_0 : PLift (rest 28 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_1_0 : rest 28 1 0 = true := vizMemCalc_run_28_1_0.down
theorem row_28_1 : Rows 28 1 2 := single run_28_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_18_0 : PLift (cut 28 18 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_18_0 : cut 28 18 0 28 = true := vizMemCalc_run_28_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_18_1 : PLift (rest 28 18 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_18_1 : rest 28 18 28 = true := vizMemCalc_run_28_18_1.down
theorem row_28_18 : Rows 28 18 19 := single (bind run_28_18_0 run_28_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_17_0 : PLift (cut 36 17 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_17_0 : cut 36 17 0 8 = true := vizMemCalc_run_36_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_17_1 : PLift (cut 36 17 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_17_1 : cut 36 17 8 7 = true := vizMemCalc_run_36_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_17_2 : PLift (rest 36 17 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_17_2 : rest 36 17 15 = true := vizMemCalc_run_36_17_2.down
theorem row_36_17 : Rows 36 17 18 := single (bind run_36_17_0 (bind run_36_17_1 run_36_17_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_46_0 : PLift (rest 47 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_46_0 : rest 47 46 0 = true := vizMemCalc_run_47_46_0.down
theorem row_47_46 : Rows 47 46 47 := single run_47_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_47_0 : PLift (rest 47 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_47_0 : rest 47 47 0 = true := vizMemCalc_run_47_47_0.down
theorem row_47_47 : Rows 47 47 48 := single run_47_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_72 : PLift (many 48 72 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_72 : many 48 72 2 = true := vizMemCalc_run_48_72.down
theorem row_48_72 : Rows 48 72 74 := block run_48_72

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_45_0 : PLift (cut 49 45 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_45_0 : cut 49 45 0 21 = true := vizMemCalc_run_49_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_45_1 : PLift (cut 49 45 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_45_1 : cut 49 45 21 8 = true := vizMemCalc_run_49_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_45_2 : PLift (rest 49 45 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_45_2 : rest 49 45 29 = true := vizMemCalc_run_49_45_2.down
theorem row_49_45 : Rows 49 45 46 := single (bind run_49_45_0 (bind run_49_45_1 run_49_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_104_0 : PLift (rest 50 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_104_0 : rest 50 104 0 = true := vizMemCalc_run_50_104_0.down
theorem row_50_104 : Rows 50 104 105 := single run_50_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_134 : PLift (many 52 134 31 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_52_134 : many 52 134 31 = true := vizMemCalc_run_52_134.down
theorem row_52_134 : Rows 52 134 165 := block run_52_134

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_57_0 : PLift (cut 54 57 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_57_0 : cut 54 57 0 14 = true := vizMemCalc_run_54_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_57_1 : PLift (cut 54 57 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_57_1 : cut 54 57 14 5 = true := vizMemCalc_run_54_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_57_2 : PLift (cut 54 57 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_57_2 : cut 54 57 19 9 = true := vizMemCalc_run_54_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_57_3 : PLift (cut 54 57 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_57_3 : cut 54 57 28 7 = true := vizMemCalc_run_54_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_57_4 : PLift (rest 54 57 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_57_4 : rest 54 57 35 = true := vizMemCalc_run_54_57_4.down
theorem row_54_57 : Rows 54 57 58 := single (bind run_54_57_0 (bind run_54_57_1 (bind run_54_57_2 (bind run_54_57_3 run_54_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_97 : PLift (many 55 97 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_55_97 : many 55 97 2 = true := vizMemCalc_run_55_97.down
theorem row_55_97 : Rows 55 97 99 := block run_55_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_0 : PLift (many 56 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_56_0 : many 56 0 6 = true := vizMemCalc_run_56_0.down
theorem row_56_0 : Rows 56 0 6 := block run_56_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_109_0 : PLift (cut 58 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_109_0 : cut 58 109 0 7 = true := vizMemCalc_run_58_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_109_1 : PLift (rest 58 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_109_1 : rest 58 109 7 = true := vizMemCalc_run_58_109_1.down
theorem row_58_109 : Rows 58 109 110 := single (bind run_58_109_0 run_58_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_57_0 : PLift (cut 59 57 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_57_0 : cut 59 57 0 23 = true := vizMemCalc_run_59_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_57_1 : PLift (cut 59 57 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_57_1 : cut 59 57 23 15 = true := vizMemCalc_run_59_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_57_2 : PLift (rest 59 57 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_57_2 : rest 59 57 38 = true := vizMemCalc_run_59_57_2.down
theorem row_59_57 : Rows 59 57 58 := single (bind run_59_57_0 (bind run_59_57_1 run_59_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_1_0 : PLift (cut 63 1 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_1_0 : cut 63 1 0 5 = true := vizMemCalc_run_63_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_1_1 : PLift (rest 63 1 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_1_1 : rest 63 1 5 = true := vizMemCalc_run_63_1_1.down
theorem row_63_1 : Rows 63 1 2 := single (bind run_63_1_0 run_63_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_2_0 : PLift (cut 63 2 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_2_0 : cut 63 2 0 8 = true := vizMemCalc_run_63_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_2_1 : PLift (rest 63 2 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_2_1 : rest 63 2 8 = true := vizMemCalc_run_63_2_1.down
theorem row_63_2 : Rows 63 2 3 := single (bind run_63_2_0 run_63_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_18_0 : PLift (rest 63 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_18_0 : rest 63 18 0 = true := vizMemCalc_run_63_18_0.down
theorem row_63_18 : Rows 63 18 19 := single run_63_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_58 : PLift (many 63 58 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_58 : many 63 58 2 = true := vizMemCalc_run_63_58.down
theorem row_63_58 : Rows 63 58 60 := block run_63_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_12_0 : PLift (rest 67 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_12_0 : rest 67 12 0 = true := vizMemCalc_run_67_12_0.down
theorem row_67_12 : Rows 67 12 13 := single run_67_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_42_0 : PLift (rest 67 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_42_0 : rest 67 42 0 = true := vizMemCalc_run_67_42_0.down
theorem row_67_42 : Rows 67 42 43 := single run_67_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_50_0 : PLift (cut 68 50 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_68_50_0 : cut 68 50 0 3 = true := vizMemCalc_run_68_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_50_1 : PLift (rest 68 50 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_50_1 : rest 68 50 3 = true := vizMemCalc_run_68_50_1.down
theorem row_68_50 : Rows 68 50 51 := single (bind run_68_50_0 run_68_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_51_0 : PLift (rest 68 51 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_51_0 : rest 68 51 0 = true := vizMemCalc_run_68_51_0.down
theorem row_68_51 : Rows 68 51 52 := single run_68_51_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_11_0 : PLift (rest 70 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_11_0 : rest 70 11 0 = true := vizMemCalc_run_70_11_0.down
theorem row_70_11 : Rows 70 11 12 := single run_70_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_24_0 : PLift (cut 70 24 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_24_0 : cut 70 24 0 19 = true := vizMemCalc_run_70_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_24_1 : PLift (rest 70 24 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_24_1 : rest 70 24 19 = true := vizMemCalc_run_70_24_1.down
theorem row_70_24 : Rows 70 24 25 := single (bind run_70_24_0 run_70_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_112 : PLift (many 70 112 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_112 : many 70 112 23 = true := vizMemCalc_run_70_112.down
theorem row_70_112 : Rows 70 112 135 := block run_70_112

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_41_0 : PLift (cut 71 41 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_41_0 : cut 71 41 0 18 = true := vizMemCalc_run_71_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_41_1 : PLift (cut 71 41 18 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_41_1 : cut 71 41 18 12 = true := vizMemCalc_run_71_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_41_2 : PLift (rest 71 41 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_41_2 : rest 71 41 30 = true := vizMemCalc_run_71_41_2.down
theorem row_71_41 : Rows 71 41 42 := single (bind run_71_41_0 (bind run_71_41_1 run_71_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_72 : PLift (many 71 72 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_72 : many 71 72 2 = true := vizMemCalc_run_71_72.down
theorem row_71_72 : Rows 71 72 74 := block run_71_72

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_28_0 : PLift (cut 72 28 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_28_0 : cut 72 28 0 40 = true := vizMemCalc_run_72_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_28_1 : PLift (rest 72 28 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_28_1 : rest 72 28 40 = true := vizMemCalc_run_72_28_1.down
theorem row_72_28 : Rows 72 28 29 := single (bind run_72_28_0 run_72_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_87_0 : PLift (cut 72 87 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_87_0 : cut 72 87 0 7 = true := vizMemCalc_run_72_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_87_1 : PLift (cut 72 87 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_87_1 : cut 72 87 7 7 = true := vizMemCalc_run_72_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_87_2 : PLift (rest 72 87 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_87_2 : rest 72 87 14 = true := vizMemCalc_run_72_87_2.down
theorem row_72_87 : Rows 72 87 88 := single (bind run_72_87_0 (bind run_72_87_1 run_72_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_112 : PLift (many 72 112 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_112 : many 72 112 2 = true := vizMemCalc_run_72_112.down
theorem row_72_112 : Rows 72 112 114 := block run_72_112

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_8_0 : PLift (cut 73 8 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_8_0 : cut 73 8 0 23 = true := vizMemCalc_run_73_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_8_1 : PLift (rest 73 8 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_8_1 : rest 73 8 23 = true := vizMemCalc_run_73_8_1.down
theorem row_73_8 : Rows 73 8 9 := single (bind run_73_8_0 run_73_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_22_0 : PLift (cut 74 22 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_22_0 : cut 74 22 0 22 = true := vizMemCalc_run_74_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_22_1 : PLift (cut 74 22 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_22_1 : cut 74 22 22 11 = true := vizMemCalc_run_74_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_22_2 : PLift (cut 74 22 33 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_22_2 : cut 74 22 33 8 = true := vizMemCalc_run_74_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_22_3 : PLift (rest 74 22 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_22_3 : rest 74 22 41 = true := vizMemCalc_run_74_22_3.down
theorem row_74_22 : Rows 74 22 23 := single (bind run_74_22_0 (bind run_74_22_1 (bind run_74_22_2 run_74_22_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_41_0 : PLift (cut 74 41 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_41_0 : cut 74 41 0 27 = true := vizMemCalc_run_74_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_41_1 : PLift (cut 74 41 27 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_41_1 : cut 74 41 27 18 = true := vizMemCalc_run_74_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_41_2 : PLift (rest 74 41 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_41_2 : rest 74 41 45 = true := vizMemCalc_run_74_41_2.down
theorem row_74_41 : Rows 74 41 42 := single (bind run_74_41_0 (bind run_74_41_1 run_74_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_15_0 : PLift (rest 75 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_15_0 : rest 75 15 0 = true := vizMemCalc_run_75_15_0.down
theorem row_75_15 : Rows 75 15 16 := single run_75_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_33_0 : PLift (cut 75 33 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_33_0 : cut 75 33 0 10 = true := vizMemCalc_run_75_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_33_1 : PLift (cut 75 33 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_33_1 : cut 75 33 10 16 = true := vizMemCalc_run_75_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_33_2 : PLift (cut 75 33 26 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_33_2 : cut 75 33 26 7 = true := vizMemCalc_run_75_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_33_3 : PLift (rest 75 33 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_33_3 : rest 75 33 33 = true := vizMemCalc_run_75_33_3.down
theorem row_75_33 : Rows 75 33 34 := single (bind run_75_33_0 (bind run_75_33_1 (bind run_75_33_2 run_75_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_0 : PLift (cut 76 50 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_50_0 : cut 76 50 0 23 = true := vizMemCalc_run_76_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_1 : PLift (cut 76 50 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_50_1 : cut 76 50 23 5 = true := vizMemCalc_run_76_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_2 : PLift (cut 76 50 28 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_50_2 : cut 76 50 28 8 = true := vizMemCalc_run_76_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_3 : PLift (cut 76 50 36 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_50_3 : cut 76 50 36 6 = true := vizMemCalc_run_76_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_4 : PLift (cut 76 50 42 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_50_4 : cut 76 50 42 3 = true := vizMemCalc_run_76_50_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_50_5 : PLift (rest 76 50 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_50_5 : rest 76 50 45 = true := vizMemCalc_run_76_50_5.down
theorem row_76_50 : Rows 76 50 51 := single (bind run_76_50_0 (bind run_76_50_1 (bind run_76_50_2 (bind run_76_50_3 (bind run_76_50_4 run_76_50_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_115_0 : PLift (cut 76 115 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_115_0 : cut 76 115 0 6 = true := vizMemCalc_run_76_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_115_1 : PLift (cut 76 115 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_115_1 : cut 76 115 6 5 = true := vizMemCalc_run_76_115_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_115_2 : PLift (rest 76 115 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_115_2 : rest 76 115 11 = true := vizMemCalc_run_76_115_2.down
theorem row_76_115 : Rows 76 115 116 := single (bind run_76_115_0 (bind run_76_115_1 run_76_115_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_32_0 : PLift (rest 79 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_32_0 : rest 79 32 0 = true := vizMemCalc_run_79_32_0.down
theorem row_79_32 : Rows 79 32 33 := single run_79_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_69_0 : PLift (cut 79 69 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_69_0 : cut 79 69 0 6 = true := vizMemCalc_run_79_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_69_1 : PLift (rest 79 69 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_69_1 : rest 79 69 6 = true := vizMemCalc_run_79_69_1.down
theorem row_79_69 : Rows 79 69 70 := single (bind run_79_69_0 run_79_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_10_0 : PLift (cut 81 10 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_10_0 : cut 81 10 0 8 = true := vizMemCalc_run_81_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_10_1 : PLift (rest 81 10 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_10_1 : rest 81 10 8 = true := vizMemCalc_run_81_10_1.down
theorem row_81_10 : Rows 81 10 11 := single (bind run_81_10_0 run_81_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_38_0 : PLift (cut 82 38 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_38_0 : cut 82 38 0 19 = true := vizMemCalc_run_82_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_38_1 : PLift (rest 82 38 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_38_1 : rest 82 38 19 = true := vizMemCalc_run_82_38_1.down
theorem row_82_38 : Rows 82 38 39 := single (bind run_82_38_0 run_82_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_31_0 : PLift (cut 84 31 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_31_0 : cut 84 31 0 15 = true := vizMemCalc_run_84_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_31_1 : PLift (cut 84 31 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_31_1 : cut 84 31 15 6 = true := vizMemCalc_run_84_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_31_2 : PLift (cut 84 31 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_31_2 : cut 84 31 21 4 = true := vizMemCalc_run_84_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_31_3 : PLift (cut 84 31 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_31_3 : cut 84 31 25 8 = true := vizMemCalc_run_84_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_31_4 : PLift (rest 84 31 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_31_4 : rest 84 31 33 = true := vizMemCalc_run_84_31_4.down
theorem row_84_31 : Rows 84 31 32 := single (bind run_84_31_0 (bind run_84_31_1 (bind run_84_31_2 (bind run_84_31_3 run_84_31_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_42 : PLift (many 85 42 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_85_42 : many 85 42 2 = true := vizMemCalc_run_85_42.down
theorem row_85_42 : Rows 85 42 44 := block run_85_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_85 : PLift (many 86 85 21 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_85 : many 86 85 21 = true := vizMemCalc_run_86_85.down
theorem row_86_85 : Rows 86 85 106 := block run_86_85

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_5_0 : PLift (rest 87 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_5_0 : rest 87 5 0 = true := vizMemCalc_run_87_5_0.down
theorem row_87_5 : Rows 87 5 6 := single run_87_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_12_0 : PLift (cut 87 12 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_12_0 : cut 87 12 0 3 = true := vizMemCalc_run_87_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_12_1 : PLift (cut 87 12 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_12_1 : cut 87 12 3 7 = true := vizMemCalc_run_87_12_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_12_2 : PLift (rest 87 12 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_12_2 : rest 87 12 10 = true := vizMemCalc_run_87_12_2.down
theorem row_87_12 : Rows 87 12 13 := single (bind run_87_12_0 (bind run_87_12_1 run_87_12_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_97_0 : PLift (rest 87 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_97_0 : rest 87 97 0 = true := vizMemCalc_run_87_97_0.down
theorem row_87_97 : Rows 87 97 98 := single run_87_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_26_0 : PLift (cut 88 26 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_26_0 : cut 88 26 0 15 = true := vizMemCalc_run_88_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_26_1 : PLift (cut 88 26 15 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_26_1 : cut 88 26 15 20 = true := vizMemCalc_run_88_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_26_2 : PLift (cut 88 26 35 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_26_2 : cut 88 26 35 9 = true := vizMemCalc_run_88_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_26_3 : PLift (rest 88 26 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_26_3 : rest 88 26 44 = true := vizMemCalc_run_88_26_3.down
theorem row_88_26 : Rows 88 26 27 := single (bind run_88_26_0 (bind run_88_26_1 (bind run_88_26_2 run_88_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_34_0 : PLift (cut 88 34 0 47 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_34_0 : cut 88 34 0 47 = true := vizMemCalc_run_88_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_34_1 : PLift (rest 88 34 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_34_1 : rest 88 34 47 = true := vizMemCalc_run_88_34_1.down
theorem row_88_34 : Rows 88 34 35 := single (bind run_88_34_0 run_88_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_65_0 : PLift (cut 88 65 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_65_0 : cut 88 65 0 14 = true := vizMemCalc_run_88_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_65_1 : PLift (rest 88 65 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_65_1 : rest 88 65 14 = true := vizMemCalc_run_88_65_1.down
theorem row_88_65 : Rows 88 65 66 := single (bind run_88_65_0 run_88_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_89_0 : PLift (cut 88 89 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_89_0 : cut 88 89 0 12 = true := vizMemCalc_run_88_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_89_1 : PLift (cut 88 89 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_89_1 : cut 88 89 12 10 = true := vizMemCalc_run_88_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_89_2 : PLift (cut 88 89 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_89_2 : cut 88 89 22 4 = true := vizMemCalc_run_88_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_89_3 : PLift (rest 88 89 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_89_3 : rest 88 89 26 = true := vizMemCalc_run_88_89_3.down
theorem row_88_89 : Rows 88 89 90 := single (bind run_88_89_0 (bind run_88_89_1 (bind run_88_89_2 run_88_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_90_0 : PLift (rest 89 90 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_90_0 : rest 89 90 0 = true := vizMemCalc_run_89_90_0.down
theorem row_89_90 : Rows 89 90 91 := single run_89_90_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_5_0 : PLift (cut 90 5 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_5_0 : cut 90 5 0 20 = true := vizMemCalc_run_90_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_5_1 : PLift (rest 90 5 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_5_1 : rest 90 5 20 = true := vizMemCalc_run_90_5_1.down
theorem row_90_5 : Rows 90 5 6 := single (bind run_90_5_0 run_90_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_22_0 : PLift (rest 97 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_22_0 : rest 97 22 0 = true := vizMemCalc_run_97_22_0.down
theorem row_97_22 : Rows 97 22 23 := single run_97_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_23_0 : PLift (cut 97 23 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_23_0 : cut 97 23 0 25 = true := vizMemCalc_run_97_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_23_1 : PLift (rest 97 23 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_23_1 : rest 97 23 25 = true := vizMemCalc_run_97_23_1.down
theorem row_97_23 : Rows 97 23 24 := single (bind run_97_23_0 run_97_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_72_0 : PLift (cut 97 72 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_72_0 : cut 97 72 0 4 = true := vizMemCalc_run_97_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_72_1 : PLift (rest 97 72 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_72_1 : rest 97 72 4 = true := vizMemCalc_run_97_72_1.down
theorem row_97_72 : Rows 97 72 73 := single (bind run_97_72_0 run_97_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_0 : PLift (cut 97 86 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_86_0 : cut 97 86 0 5 = true := vizMemCalc_run_97_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_1 : PLift (cut 97 86 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_86_1 : cut 97 86 5 3 = true := vizMemCalc_run_97_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_2 : PLift (cut 97 86 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_86_2 : cut 97 86 8 1 = true := vizMemCalc_run_97_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_3 : PLift (cut 97 86 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_86_3 : cut 97 86 9 1 = true := vizMemCalc_run_97_86_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_4 : PLift (cut 97 86 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_86_4 : cut 97 86 10 11 = true := vizMemCalc_run_97_86_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_86_5 : PLift (rest 97 86 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_86_5 : rest 97 86 21 = true := vizMemCalc_run_97_86_5.down
theorem row_97_86 : Rows 97 86 87 := single (bind run_97_86_0 (bind run_97_86_1 (bind run_97_86_2 (bind run_97_86_3 (bind run_97_86_4 run_97_86_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_44_0 : PLift (cut 98 44 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_44_0 : cut 98 44 0 22 = true := vizMemCalc_run_98_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_44_1 : PLift (rest 98 44 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_44_1 : rest 98 44 22 = true := vizMemCalc_run_98_44_1.down
theorem row_98_44 : Rows 98 44 45 := single (bind run_98_44_0 run_98_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_51_0 : PLift (cut 98 51 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_51_0 : cut 98 51 0 39 = true := vizMemCalc_run_98_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_51_1 : PLift (rest 98 51 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_51_1 : rest 98 51 39 = true := vizMemCalc_run_98_51_1.down
theorem row_98_51 : Rows 98 51 52 := single (bind run_98_51_0 run_98_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_66 : PLift (many 101 66 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_66 : many 101 66 2 = true := vizMemCalc_run_101_66.down
theorem row_101_66 : Rows 101 66 68 := block run_101_66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_75_0 : PLift (rest 101 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_75_0 : rest 101 75 0 = true := vizMemCalc_run_101_75_0.down
theorem row_101_75 : Rows 101 75 76 := single run_101_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_26_0 : PLift (cut 102 26 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_26_0 : cut 102 26 0 24 = true := vizMemCalc_run_102_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_26_1 : PLift (rest 102 26 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_26_1 : rest 102 26 24 = true := vizMemCalc_run_102_26_1.down
theorem row_102_26 : Rows 102 26 27 := single (bind run_102_26_0 run_102_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_27_0 : PLift (rest 102 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_27_0 : rest 102 27 0 = true := vizMemCalc_run_102_27_0.down
theorem row_102_27 : Rows 102 27 28 := single run_102_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_114_0 : PLift (rest 102 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_114_0 : rest 102 114 0 = true := vizMemCalc_run_102_114_0.down
theorem row_102_114 : Rows 102 114 115 := single run_102_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_31_0 : PLift (cut 103 31 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_31_0 : cut 103 31 0 15 = true := vizMemCalc_run_103_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_31_1 : PLift (rest 103 31 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_31_1 : rest 103 31 15 = true := vizMemCalc_run_103_31_1.down
theorem row_103_31 : Rows 103 31 32 := single (bind run_103_31_0 run_103_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_47_0 : PLift (cut 103 47 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_47_0 : cut 103 47 0 20 = true := vizMemCalc_run_103_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_47_1 : PLift (rest 103 47 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_47_1 : rest 103 47 20 = true := vizMemCalc_run_103_47_1.down
theorem row_103_47 : Rows 103 47 48 := single (bind run_103_47_0 run_103_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_79_0 : PLift (rest 103 79 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_79_0 : rest 103 79 0 = true := vizMemCalc_run_103_79_0.down
theorem row_103_79 : Rows 103 79 80 := single run_103_79_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_76_0 : PLift (cut 105 76 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_76_0 : cut 105 76 0 1 = true := vizMemCalc_run_105_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_76_1 : PLift (cut 105 76 1 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_76_1 : cut 105 76 1 5 = true := vizMemCalc_run_105_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_76_2 : PLift (cut 105 76 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_76_2 : cut 105 76 6 2 = true := vizMemCalc_run_105_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_76_3 : PLift (cut 105 76 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_76_3 : cut 105 76 8 5 = true := vizMemCalc_run_105_76_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_76_4 : PLift (rest 105 76 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_76_4 : rest 105 76 13 = true := vizMemCalc_run_105_76_4.down
theorem row_105_76 : Rows 105 76 77 := single (bind run_105_76_0 (bind run_105_76_1 (bind run_105_76_2 (bind run_105_76_3 run_105_76_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_35_0 : PLift (cut 118 35 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_35_0 : cut 118 35 0 15 = true := vizMemCalc_run_118_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_35_1 : PLift (cut 118 35 15 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_35_1 : cut 118 35 15 11 = true := vizMemCalc_run_118_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_35_2 : PLift (rest 118 35 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_35_2 : rest 118 35 26 = true := vizMemCalc_run_118_35_2.down
theorem row_118_35 : Rows 118 35 36 := single (bind run_118_35_0 (bind run_118_35_1 run_118_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_1_0 : PLift (cut 119 1 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_1_0 : cut 119 1 0 16 = true := vizMemCalc_run_119_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_1_1 : PLift (cut 119 1 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_1_1 : cut 119 1 16 7 = true := vizMemCalc_run_119_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_1_2 : PLift (rest 119 1 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_1_2 : rest 119 1 23 = true := vizMemCalc_run_119_1_2.down
theorem row_119_1 : Rows 119 1 2 := single (bind run_119_1_0 (bind run_119_1_1 run_119_1_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_0 : PLift (cut 119 49 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_0 : cut 119 49 0 7 = true := vizMemCalc_run_119_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_1 : PLift (cut 119 49 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_1 : cut 119 49 7 10 = true := vizMemCalc_run_119_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_2 : PLift (cut 119 49 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_2 : cut 119 49 17 6 = true := vizMemCalc_run_119_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_3 : PLift (cut 119 49 23 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_3 : cut 119 49 23 7 = true := vizMemCalc_run_119_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_4 : PLift (cut 119 49 30 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_4 : cut 119 49 30 7 = true := vizMemCalc_run_119_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_5 : PLift (cut 119 49 37 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_5 : cut 119 49 37 1 = true := vizMemCalc_run_119_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_6 : PLift (cut 119 49 38 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_49_6 : cut 119 49 38 8 = true := vizMemCalc_run_119_49_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_49_7 : PLift (rest 119 49 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_49_7 : rest 119 49 46 = true := vizMemCalc_run_119_49_7.down
theorem row_119_49 : Rows 119 49 50 := single (bind run_119_49_0 (bind run_119_49_1 (bind run_119_49_2 (bind run_119_49_3 (bind run_119_49_4 (bind run_119_49_5 (bind run_119_49_6 run_119_49_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_93_0 : PLift (cut 119 93 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_93_0 : cut 119 93 0 10 = true := vizMemCalc_run_119_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_93_1 : PLift (cut 119 93 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_93_1 : cut 119 93 10 16 = true := vizMemCalc_run_119_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_93_2 : PLift (rest 119 93 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_93_2 : rest 119 93 26 = true := vizMemCalc_run_119_93_2.down
theorem row_119_93 : Rows 119 93 94 := single (bind run_119_93_0 (bind run_119_93_1 run_119_93_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_95_0 : PLift (cut 119 95 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_95_0 : cut 119 95 0 19 = true := vizMemCalc_run_119_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_95_1 : PLift (cut 119 95 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_95_1 : cut 119 95 19 8 = true := vizMemCalc_run_119_95_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_95_2 : PLift (rest 119 95 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_95_2 : rest 119 95 27 = true := vizMemCalc_run_119_95_2.down
theorem row_119_95 : Rows 119 95 96 := single (bind run_119_95_0 (bind run_119_95_1 run_119_95_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_14_0 : PLift (rest 121 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_14_0 : rest 121 14 0 = true := vizMemCalc_run_121_14_0.down
theorem row_121_14 : Rows 121 14 15 := single run_121_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_0 : PLift (cut 122 25 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_0 : cut 122 25 0 9 = true := vizMemCalc_run_122_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_1 : PLift (cut 122 25 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_1 : cut 122 25 9 3 = true := vizMemCalc_run_122_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_2 : PLift (cut 122 25 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_2 : cut 122 25 12 2 = true := vizMemCalc_run_122_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_3 : PLift (cut 122 25 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_3 : cut 122 25 14 5 = true := vizMemCalc_run_122_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_4 : PLift (cut 122 25 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_4 : cut 122 25 19 1 = true := vizMemCalc_run_122_25_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_5 : PLift (cut 122 25 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_25_5 : cut 122 25 20 1 = true := vizMemCalc_run_122_25_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_25_6 : PLift (rest 122 25 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_25_6 : rest 122 25 21 = true := vizMemCalc_run_122_25_6.down
theorem row_122_25 : Rows 122 25 26 := single (bind run_122_25_0 (bind run_122_25_1 (bind run_122_25_2 (bind run_122_25_3 (bind run_122_25_4 (bind run_122_25_5 run_122_25_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_29_0 : PLift (cut 125 29 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_29_0 : cut 125 29 0 20 = true := vizMemCalc_run_125_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_29_1 : PLift (cut 125 29 20 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_29_1 : cut 125 29 20 15 = true := vizMemCalc_run_125_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_29_2 : PLift (rest 125 29 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_29_2 : rest 125 29 35 = true := vizMemCalc_run_125_29_2.down
theorem row_125_29 : Rows 125 29 30 := single (bind run_125_29_0 (bind run_125_29_1 run_125_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_11_0 : PLift (cut 128 11 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_11_0 : cut 128 11 0 7 = true := vizMemCalc_run_128_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_11_1 : PLift (rest 128 11 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_11_1 : rest 128 11 7 = true := vizMemCalc_run_128_11_1.down
theorem row_128_11 : Rows 128 11 12 := single (bind run_128_11_0 run_128_11_1)


end KTen.SupportBatch
