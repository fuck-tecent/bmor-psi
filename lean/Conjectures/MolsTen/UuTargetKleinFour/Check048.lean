import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_5_0 : PLift (rest 6 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_5_0 : rest 6 5 0 = true := vizMemCalc_run_6_5_0.down
theorem row_6_5 : Rows 6 5 6 := single run_6_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_2_0 : PLift (rest 14 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_14_2_0 : rest 14 2 0 = true := vizMemCalc_run_14_2_0.down
theorem row_14_2 : Rows 14 2 3 := single run_14_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_18_0 : PLift (cut 20 18 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_18_0 : cut 20 18 0 3 = true := vizMemCalc_run_20_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_18_1 : PLift (rest 20 18 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_18_1 : rest 20 18 3 = true := vizMemCalc_run_20_18_1.down
theorem row_20_18 : Rows 20 18 19 := single (bind run_20_18_0 run_20_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_16 : PLift (many 21 16 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_16 : many 21 16 3 = true := vizMemCalc_run_21_16.down
theorem row_21_16 : Rows 21 16 19 := block run_21_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_16_0 : PLift (cut 25 16 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_16_0 : cut 25 16 0 12 = true := vizMemCalc_run_25_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_16_1 : PLift (cut 25 16 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_16_1 : cut 25 16 12 3 = true := vizMemCalc_run_25_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_16_2 : PLift (cut 25 16 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_16_2 : cut 25 16 15 7 = true := vizMemCalc_run_25_16_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_16_3 : PLift (rest 25 16 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_16_3 : rest 25 16 22 = true := vizMemCalc_run_25_16_3.down
theorem row_25_16 : Rows 25 16 17 := single (bind run_25_16_0 (bind run_25_16_1 (bind run_25_16_2 run_25_16_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_34_0 : PLift (cut 28 34 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_34_0 : cut 28 34 0 5 = true := vizMemCalc_run_28_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_34_1 : PLift (rest 28 34 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_34_1 : rest 28 34 5 = true := vizMemCalc_run_28_34_1.down
theorem row_28_34 : Rows 28 34 35 := single (bind run_28_34_0 run_28_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_0_0 : PLift (rest 31 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_31_0_0 : rest 31 0 0 = true := vizMemCalc_run_31_0_0.down
theorem row_31_0 : Rows 31 0 1 := single run_31_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_29_0 : PLift (rest 37 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_29_0 : rest 37 29 0 = true := vizMemCalc_run_37_29_0.down
theorem row_37_29 : Rows 37 29 30 := single run_37_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_25 : PLift (many 44 25 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_25 : many 44 25 2 = true := vizMemCalc_run_44_25.down
theorem row_44_25 : Rows 44 25 27 := block run_44_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_52_0 : PLift (rest 45 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_52_0 : rest 45 52 0 = true := vizMemCalc_run_45_52_0.down
theorem row_45_52 : Rows 45 52 53 := single run_45_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_21_0 : PLift (rest 46 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_21_0 : rest 46 21 0 = true := vizMemCalc_run_46_21_0.down
theorem row_46_21 : Rows 46 21 22 := single run_46_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_40_0 : PLift (cut 47 40 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_40_0 : cut 47 40 0 20 = true := vizMemCalc_run_47_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_40_1 : PLift (rest 47 40 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_40_1 : rest 47 40 20 = true := vizMemCalc_run_47_40_1.down
theorem row_47_40 : Rows 47 40 41 := single (bind run_47_40_0 run_47_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_62_0 : PLift (cut 48 62 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_62_0 : cut 48 62 0 13 = true := vizMemCalc_run_48_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_62_1 : PLift (rest 48 62 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_62_1 : rest 48 62 13 = true := vizMemCalc_run_48_62_1.down
theorem row_48_62 : Rows 48 62 63 := single (bind run_48_62_0 run_48_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_65_0 : PLift (cut 48 65 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_65_0 : cut 48 65 0 12 = true := vizMemCalc_run_48_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_65_1 : PLift (rest 48 65 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_65_1 : rest 48 65 12 = true := vizMemCalc_run_48_65_1.down
theorem row_48_65 : Rows 48 65 66 := single (bind run_48_65_0 run_48_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_20_0 : PLift (rest 49 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_20_0 : rest 49 20 0 = true := vizMemCalc_run_49_20_0.down
theorem row_49_20 : Rows 49 20 21 := single run_49_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_62_0 : PLift (cut 49 62 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_62_0 : cut 49 62 0 20 = true := vizMemCalc_run_49_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_62_1 : PLift (cut 49 62 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_62_1 : cut 49 62 20 6 = true := vizMemCalc_run_49_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_62_2 : PLift (cut 49 62 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_62_2 : cut 49 62 26 10 = true := vizMemCalc_run_49_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_62_3 : PLift (rest 49 62 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_62_3 : rest 49 62 36 = true := vizMemCalc_run_49_62_3.down
theorem row_49_62 : Rows 49 62 63 := single (bind run_49_62_0 (bind run_49_62_1 (bind run_49_62_2 run_49_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_113_0 : PLift (rest 49 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_113_0 : rest 49 113 0 = true := vizMemCalc_run_49_113_0.down
theorem row_49_113 : Rows 49 113 114 := single run_49_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_12 : PLift (many 51 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_12 : many 51 12 2 = true := vizMemCalc_run_51_12.down
theorem row_51_12 : Rows 51 12 14 := block run_51_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_77_0 : PLift (cut 51 77 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_77_0 : cut 51 77 0 9 = true := vizMemCalc_run_51_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_77_1 : PLift (cut 51 77 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_77_1 : cut 51 77 9 11 = true := vizMemCalc_run_51_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_77_2 : PLift (rest 51 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_77_2 : rest 51 77 20 = true := vizMemCalc_run_51_77_2.down
theorem row_51_77 : Rows 51 77 78 := single (bind run_51_77_0 (bind run_51_77_1 run_51_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_102_0 : PLift (rest 54 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_102_0 : rest 54 102 0 = true := vizMemCalc_run_54_102_0.down
theorem row_54_102 : Rows 54 102 103 := single run_54_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_91_0 : PLift (rest 58 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_91_0 : rest 58 91 0 = true := vizMemCalc_run_58_91_0.down
theorem row_58_91 : Rows 58 91 92 := single run_58_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_9_0 : PLift (cut 59 9 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_9_0 : cut 59 9 0 19 = true := vizMemCalc_run_59_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_9_1 : PLift (cut 59 9 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_9_1 : cut 59 9 19 8 = true := vizMemCalc_run_59_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_9_2 : PLift (cut 59 9 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_9_2 : cut 59 9 27 8 = true := vizMemCalc_run_59_9_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_9_3 : PLift (rest 59 9 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_9_3 : rest 59 9 35 = true := vizMemCalc_run_59_9_3.down
theorem row_59_9 : Rows 59 9 10 := single (bind run_59_9_0 (bind run_59_9_1 (bind run_59_9_2 run_59_9_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_21_0 : PLift (cut 59 21 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_21_0 : cut 59 21 0 34 = true := vizMemCalc_run_59_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_21_1 : PLift (rest 59 21 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_21_1 : rest 59 21 34 = true := vizMemCalc_run_59_21_1.down
theorem row_59_21 : Rows 59 21 22 := single (bind run_59_21_0 run_59_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_86_0 : PLift (cut 59 86 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_86_0 : cut 59 86 0 17 = true := vizMemCalc_run_59_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_86_1 : PLift (rest 59 86 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_86_1 : rest 59 86 17 = true := vizMemCalc_run_59_86_1.down
theorem row_59_86 : Rows 59 86 87 := single (bind run_59_86_0 run_59_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_87_0 : PLift (cut 59 87 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_87_0 : cut 59 87 0 21 = true := vizMemCalc_run_59_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_87_1 : PLift (rest 59 87 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_87_1 : rest 59 87 21 = true := vizMemCalc_run_59_87_1.down
theorem row_59_87 : Rows 59 87 88 := single (bind run_59_87_0 run_59_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_24 : PLift (many 62 24 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_24 : many 62 24 2 = true := vizMemCalc_run_62_24.down
theorem row_62_24 : Rows 62 24 26 := block run_62_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_22_0 : PLift (rest 63 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_22_0 : rest 63 22 0 = true := vizMemCalc_run_63_22_0.down
theorem row_63_22 : Rows 63 22 23 := single run_63_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_35 : PLift (many 66 35 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_35 : many 66 35 2 = true := vizMemCalc_run_66_35.down
theorem row_66_35 : Rows 66 35 37 := block run_66_35

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_34_0 : PLift (cut 69 34 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_34_0 : cut 69 34 0 10 = true := vizMemCalc_run_69_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_34_1 : PLift (cut 69 34 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_34_1 : cut 69 34 10 6 = true := vizMemCalc_run_69_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_34_2 : PLift (cut 69 34 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_34_2 : cut 69 34 16 6 = true := vizMemCalc_run_69_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_34_3 : PLift (rest 69 34 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_34_3 : rest 69 34 22 = true := vizMemCalc_run_69_34_3.down
theorem row_69_34 : Rows 69 34 35 := single (bind run_69_34_0 (bind run_69_34_1 (bind run_69_34_2 run_69_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_60_0 : PLift (cut 70 60 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_60_0 : cut 70 60 0 24 = true := vizMemCalc_run_70_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_60_1 : PLift (cut 70 60 24 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_60_1 : cut 70 60 24 1 = true := vizMemCalc_run_70_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_60_2 : PLift (cut 70 60 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_60_2 : cut 70 60 25 7 = true := vizMemCalc_run_70_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_60_3 : PLift (rest 70 60 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_60_3 : rest 70 60 32 = true := vizMemCalc_run_70_60_3.down
theorem row_70_60 : Rows 70 60 61 := single (bind run_70_60_0 (bind run_70_60_1 (bind run_70_60_2 run_70_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_92 : PLift (many 70 92 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_92 : many 70 92 6 = true := vizMemCalc_run_70_92.down
theorem row_70_92 : Rows 70 92 98 := block run_70_92

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_34_0 : PLift (rest 71 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_34_0 : rest 71 34 0 = true := vizMemCalc_run_71_34_0.down
theorem row_71_34 : Rows 71 34 35 := single run_71_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_52_0 : PLift (cut 71 52 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_52_0 : cut 71 52 0 11 = true := vizMemCalc_run_71_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_52_1 : PLift (cut 71 52 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_52_1 : cut 71 52 11 8 = true := vizMemCalc_run_71_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_52_2 : PLift (cut 71 52 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_52_2 : cut 71 52 19 7 = true := vizMemCalc_run_71_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_52_3 : PLift (rest 71 52 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_52_3 : rest 71 52 26 = true := vizMemCalc_run_71_52_3.down
theorem row_71_52 : Rows 71 52 53 := single (bind run_71_52_0 (bind run_71_52_1 (bind run_71_52_2 run_71_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_7_0 : PLift (rest 73 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_7_0 : rest 73 7 0 = true := vizMemCalc_run_73_7_0.down
theorem row_73_7 : Rows 73 7 8 := single run_73_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_30_0 : PLift (cut 74 30 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_30_0 : cut 74 30 0 17 = true := vizMemCalc_run_74_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_30_1 : PLift (cut 74 30 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_30_1 : cut 74 30 17 9 = true := vizMemCalc_run_74_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_30_2 : PLift (cut 74 30 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_30_2 : cut 74 30 26 4 = true := vizMemCalc_run_74_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_30_3 : PLift (cut 74 30 30 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_30_3 : cut 74 30 30 10 = true := vizMemCalc_run_74_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_30_4 : PLift (rest 74 30 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_30_4 : rest 74 30 40 = true := vizMemCalc_run_74_30_4.down
theorem row_74_30 : Rows 74 30 31 := single (bind run_74_30_0 (bind run_74_30_1 (bind run_74_30_2 (bind run_74_30_3 run_74_30_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_110 : PLift (many 74 110 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_74_110 : many 74 110 3 = true := vizMemCalc_run_74_110.down
theorem row_74_110 : Rows 74 110 113 := block run_74_110

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_113 : PLift (many 74 113 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_74_113 : many 74 113 2 = true := vizMemCalc_run_74_113.down
theorem row_74_113 : Rows 74 113 115 := block run_74_113

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_121_0 : PLift (cut 74 121 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_121_0 : cut 74 121 0 12 = true := vizMemCalc_run_74_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_121_1 : PLift (rest 74 121 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_121_1 : rest 74 121 12 = true := vizMemCalc_run_74_121_1.down
theorem row_74_121 : Rows 74 121 122 := single (bind run_74_121_0 run_74_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_99_0 : PLift (rest 76 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_99_0 : rest 76 99 0 = true := vizMemCalc_run_76_99_0.down
theorem row_76_99 : Rows 76 99 100 := single run_76_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_29_0 : PLift (cut 79 29 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_29_0 : cut 79 29 0 13 = true := vizMemCalc_run_79_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_29_1 : PLift (cut 79 29 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_29_1 : cut 79 29 13 6 = true := vizMemCalc_run_79_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_29_2 : PLift (rest 79 29 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_29_2 : rest 79 29 19 = true := vizMemCalc_run_79_29_2.down
theorem row_79_29 : Rows 79 29 30 := single (bind run_79_29_0 (bind run_79_29_1 run_79_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_39_0 : PLift (rest 79 39 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_39_0 : rest 79 39 0 = true := vizMemCalc_run_79_39_0.down
theorem row_79_39 : Rows 79 39 40 := single run_79_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_80_0 : PLift (rest 80 80 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_80_0 : rest 80 80 0 = true := vizMemCalc_run_80_80_0.down
theorem row_80_80 : Rows 80 80 81 := single run_80_80_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_100_0 : PLift (rest 80 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_100_0 : rest 80 100 0 = true := vizMemCalc_run_80_100_0.down
theorem row_80_100 : Rows 80 100 101 := single run_80_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_34_0 : PLift (cut 81 34 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_34_0 : cut 81 34 0 8 = true := vizMemCalc_run_81_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_34_1 : PLift (cut 81 34 8 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_34_1 : cut 81 34 8 8 = true := vizMemCalc_run_81_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_34_2 : PLift (rest 81 34 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_34_2 : rest 81 34 16 = true := vizMemCalc_run_81_34_2.down
theorem row_81_34 : Rows 81 34 35 := single (bind run_81_34_0 (bind run_81_34_1 run_81_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_64_0 : PLift (cut 82 64 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_64_0 : cut 82 64 0 7 = true := vizMemCalc_run_82_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_64_1 : PLift (rest 82 64 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_64_1 : rest 82 64 7 = true := vizMemCalc_run_82_64_1.down
theorem row_82_64 : Rows 82 64 65 := single (bind run_82_64_0 run_82_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_37_0 : PLift (rest 84 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_37_0 : rest 84 37 0 = true := vizMemCalc_run_84_37_0.down
theorem row_84_37 : Rows 84 37 38 := single run_84_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_0 : PLift (cut 87 31 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_31_0 : cut 87 31 0 13 = true := vizMemCalc_run_87_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_1 : PLift (cut 87 31 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_31_1 : cut 87 31 13 5 = true := vizMemCalc_run_87_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_2 : PLift (cut 87 31 18 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_31_2 : cut 87 31 18 7 = true := vizMemCalc_run_87_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_3 : PLift (cut 87 31 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_31_3 : cut 87 31 25 4 = true := vizMemCalc_run_87_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_4 : PLift (cut 87 31 29 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_31_4 : cut 87 31 29 1 = true := vizMemCalc_run_87_31_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_31_5 : PLift (rest 87 31 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_31_5 : rest 87 31 30 = true := vizMemCalc_run_87_31_5.down
theorem row_87_31 : Rows 87 31 32 := single (bind run_87_31_0 (bind run_87_31_1 (bind run_87_31_2 (bind run_87_31_3 (bind run_87_31_4 run_87_31_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_61_0 : PLift (cut 87 61 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_61_0 : cut 87 61 0 15 = true := vizMemCalc_run_87_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_61_1 : PLift (rest 87 61 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_61_1 : rest 87 61 15 = true := vizMemCalc_run_87_61_1.down
theorem row_87_61 : Rows 87 61 62 := single (bind run_87_61_0 run_87_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_81 : PLift (many 87 81 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_81 : many 87 81 2 = true := vizMemCalc_run_87_81.down
theorem row_87_81 : Rows 87 81 83 := block run_87_81

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_0_0 : PLift (cut 88 0 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_0_0 : cut 88 0 0 22 = true := vizMemCalc_run_88_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_0_1 : PLift (rest 88 0 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_0_1 : rest 88 0 22 = true := vizMemCalc_run_88_0_1.down
theorem row_88_0 : Rows 88 0 1 := single (bind run_88_0_0 run_88_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_112_0 : PLift (rest 88 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_112_0 : rest 88 112 0 = true := vizMemCalc_run_88_112_0.down
theorem row_88_112 : Rows 88 112 113 := single run_88_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_55_0 : PLift (cut 89 55 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_55_0 : cut 89 55 0 26 = true := vizMemCalc_run_89_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_55_1 : PLift (cut 89 55 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_55_1 : cut 89 55 26 5 = true := vizMemCalc_run_89_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_55_2 : PLift (rest 89 55 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_55_2 : rest 89 55 31 = true := vizMemCalc_run_89_55_2.down
theorem row_89_55 : Rows 89 55 56 := single (bind run_89_55_0 (bind run_89_55_1 run_89_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_21_0 : PLift (cut 98 21 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_21_0 : cut 98 21 0 9 = true := vizMemCalc_run_98_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_21_1 : PLift (cut 98 21 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_21_1 : cut 98 21 9 6 = true := vizMemCalc_run_98_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_21_2 : PLift (rest 98 21 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_21_2 : rest 98 21 15 = true := vizMemCalc_run_98_21_2.down
theorem row_98_21 : Rows 98 21 22 := single (bind run_98_21_0 (bind run_98_21_1 run_98_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_32_0 : PLift (cut 98 32 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_32_0 : cut 98 32 0 23 = true := vizMemCalc_run_98_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_32_1 : PLift (rest 98 32 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_32_1 : rest 98 32 23 = true := vizMemCalc_run_98_32_1.down
theorem row_98_32 : Rows 98 32 33 := single (bind run_98_32_0 run_98_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_0 : PLift (cut 98 55 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_0 : cut 98 55 0 8 = true := vizMemCalc_run_98_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_1 : PLift (cut 98 55 8 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_1 : cut 98 55 8 14 = true := vizMemCalc_run_98_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_2 : PLift (cut 98 55 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_2 : cut 98 55 22 5 = true := vizMemCalc_run_98_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_3 : PLift (cut 98 55 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_3 : cut 98 55 27 6 = true := vizMemCalc_run_98_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_4 : PLift (cut 98 55 33 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_4 : cut 98 55 33 2 = true := vizMemCalc_run_98_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_5 : PLift (cut 98 55 35 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_55_5 : cut 98 55 35 7 = true := vizMemCalc_run_98_55_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_55_6 : PLift (rest 98 55 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_55_6 : rest 98 55 42 = true := vizMemCalc_run_98_55_6.down
theorem row_98_55 : Rows 98 55 56 := single (bind run_98_55_0 (bind run_98_55_1 (bind run_98_55_2 (bind run_98_55_3 (bind run_98_55_4 (bind run_98_55_5 run_98_55_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_44_0 : PLift (cut 100 44 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_44_0 : cut 100 44 0 4 = true := vizMemCalc_run_100_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_44_1 : PLift (rest 100 44 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_44_1 : rest 100 44 4 = true := vizMemCalc_run_100_44_1.down
theorem row_100_44 : Rows 100 44 45 := single (bind run_100_44_0 run_100_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_0 : PLift (cut 101 37 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_0 : cut 101 37 0 8 = true := vizMemCalc_run_101_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_1 : PLift (cut 101 37 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_1 : cut 101 37 8 2 = true := vizMemCalc_run_101_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_2 : PLift (cut 101 37 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_2 : cut 101 37 10 5 = true := vizMemCalc_run_101_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_3 : PLift (cut 101 37 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_3 : cut 101 37 15 4 = true := vizMemCalc_run_101_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_4 : PLift (cut 101 37 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_4 : cut 101 37 19 4 = true := vizMemCalc_run_101_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_5 : PLift (cut 101 37 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_5 : cut 101 37 23 3 = true := vizMemCalc_run_101_37_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_6 : PLift (cut 101 37 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_37_6 : cut 101 37 26 3 = true := vizMemCalc_run_101_37_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_37_7 : PLift (rest 101 37 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_37_7 : rest 101 37 29 = true := vizMemCalc_run_101_37_7.down
theorem row_101_37 : Rows 101 37 38 := single (bind run_101_37_0 (bind run_101_37_1 (bind run_101_37_2 (bind run_101_37_3 (bind run_101_37_4 (bind run_101_37_5 (bind run_101_37_6 run_101_37_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_78_0 : PLift (cut 101 78 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_78_0 : cut 101 78 0 17 = true := vizMemCalc_run_101_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_78_1 : PLift (rest 101 78 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_78_1 : rest 101 78 17 = true := vizMemCalc_run_101_78_1.down
theorem row_101_78 : Rows 101 78 79 := single (bind run_101_78_0 run_101_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_72_0 : PLift (rest 103 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_72_0 : rest 103 72 0 = true := vizMemCalc_run_103_72_0.down
theorem row_103_72 : Rows 103 72 73 := single run_103_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_43_0 : PLift (cut 105 43 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_43_0 : cut 105 43 0 7 = true := vizMemCalc_run_105_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_43_1 : PLift (cut 105 43 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_43_1 : cut 105 43 7 11 = true := vizMemCalc_run_105_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_43_2 : PLift (cut 105 43 18 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_43_2 : cut 105 43 18 13 = true := vizMemCalc_run_105_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_43_3 : PLift (cut 105 43 31 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_43_3 : cut 105 43 31 8 = true := vizMemCalc_run_105_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_43_4 : PLift (rest 105 43 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_43_4 : rest 105 43 39 = true := vizMemCalc_run_105_43_4.down
theorem row_105_43 : Rows 105 43 44 := single (bind run_105_43_0 (bind run_105_43_1 (bind run_105_43_2 (bind run_105_43_3 run_105_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_81_0 : PLift (cut 105 81 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_81_0 : cut 105 81 0 11 = true := vizMemCalc_run_105_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_81_1 : PLift (cut 105 81 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_81_1 : cut 105 81 11 11 = true := vizMemCalc_run_105_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_81_2 : PLift (rest 105 81 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_81_2 : rest 105 81 22 = true := vizMemCalc_run_105_81_2.down
theorem row_105_81 : Rows 105 81 82 := single (bind run_105_81_0 (bind run_105_81_1 run_105_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_41_0 : PLift (rest 113 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_41_0 : rest 113 41 0 = true := vizMemCalc_run_113_41_0.down
theorem row_113_41 : Rows 113 41 42 := single run_113_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_37_0 : PLift (cut 118 37 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_37_0 : cut 118 37 0 22 = true := vizMemCalc_run_118_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_37_1 : PLift (rest 118 37 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_37_1 : rest 118 37 22 = true := vizMemCalc_run_118_37_1.down
theorem row_118_37 : Rows 118 37 38 := single (bind run_118_37_0 run_118_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_6_0 : PLift (cut 119 6 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_6_0 : cut 119 6 0 20 = true := vizMemCalc_run_119_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_6_1 : PLift (cut 119 6 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_6_1 : cut 119 6 20 12 = true := vizMemCalc_run_119_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_6_2 : PLift (rest 119 6 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_6_2 : rest 119 6 32 = true := vizMemCalc_run_119_6_2.down
theorem row_119_6 : Rows 119 6 7 := single (bind run_119_6_0 (bind run_119_6_1 run_119_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_32_0 : PLift (cut 119 32 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_32_0 : cut 119 32 0 24 = true := vizMemCalc_run_119_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_32_1 : PLift (cut 119 32 24 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_32_1 : cut 119 32 24 22 = true := vizMemCalc_run_119_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_32_2 : PLift (rest 119 32 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_32_2 : rest 119 32 46 = true := vizMemCalc_run_119_32_2.down
theorem row_119_32 : Rows 119 32 33 := single (bind run_119_32_0 (bind run_119_32_1 run_119_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_61_0 : PLift (cut 119 61 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_61_0 : cut 119 61 0 22 = true := vizMemCalc_run_119_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_61_1 : PLift (cut 119 61 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_61_1 : cut 119 61 22 10 = true := vizMemCalc_run_119_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_61_2 : PLift (rest 119 61 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_61_2 : rest 119 61 32 = true := vizMemCalc_run_119_61_2.down
theorem row_119_61 : Rows 119 61 62 := single (bind run_119_61_0 (bind run_119_61_1 run_119_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_72_0 : PLift (cut 119 72 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_72_0 : cut 119 72 0 16 = true := vizMemCalc_run_119_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_72_1 : PLift (rest 119 72 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_72_1 : rest 119 72 16 = true := vizMemCalc_run_119_72_1.down
theorem row_119_72 : Rows 119 72 73 := single (bind run_119_72_0 run_119_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_76_0 : PLift (cut 119 76 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_76_0 : cut 119 76 0 23 = true := vizMemCalc_run_119_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_76_1 : PLift (rest 119 76 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_76_1 : rest 119 76 23 = true := vizMemCalc_run_119_76_1.down
theorem row_119_76 : Rows 119 76 77 := single (bind run_119_76_0 run_119_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_27_0 : PLift (cut 122 27 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_27_0 : cut 122 27 0 21 = true := vizMemCalc_run_122_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_27_1 : PLift (rest 122 27 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_27_1 : rest 122 27 21 = true := vizMemCalc_run_122_27_1.down
theorem row_122_27 : Rows 122 27 28 := single (bind run_122_27_0 run_122_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_25_0 : PLift (cut 123 25 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_25_0 : cut 123 25 0 6 = true := vizMemCalc_run_123_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_25_1 : PLift (cut 123 25 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_25_1 : cut 123 25 6 5 = true := vizMemCalc_run_123_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_25_2 : PLift (rest 123 25 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_25_2 : rest 123 25 11 = true := vizMemCalc_run_123_25_2.down
theorem row_123_25 : Rows 123 25 26 := single (bind run_123_25_0 (bind run_123_25_1 run_123_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_48_0 : PLift (cut 125 48 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_48_0 : cut 125 48 0 36 = true := vizMemCalc_run_125_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_48_1 : PLift (rest 125 48 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_48_1 : rest 125 48 36 = true := vizMemCalc_run_125_48_1.down
theorem row_125_48 : Rows 125 48 49 := single (bind run_125_48_0 run_125_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_96 : PLift (many 125 96 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_125_96 : many 125 96 2 = true := vizMemCalc_run_125_96.down
theorem row_125_96 : Rows 125 96 98 := block run_125_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_8_0 : PLift (rest 126 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_8_0 : rest 126 8 0 = true := vizMemCalc_run_126_8_0.down
theorem row_126_8 : Rows 126 8 9 := single run_126_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_30_0 : PLift (cut 128 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_30_0 : cut 128 30 0 19 = true := vizMemCalc_run_128_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_30_1 : PLift (rest 128 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_30_1 : rest 128 30 19 = true := vizMemCalc_run_128_30_1.down
theorem row_128_30 : Rows 128 30 31 := single (bind run_128_30_0 run_128_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_45_0 : PLift (cut 128 45 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_45_0 : cut 128 45 0 5 = true := vizMemCalc_run_128_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_45_1 : PLift (cut 128 45 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_45_1 : cut 128 45 5 4 = true := vizMemCalc_run_128_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_45_2 : PLift (cut 128 45 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_45_2 : cut 128 45 9 6 = true := vizMemCalc_run_128_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_45_3 : PLift (rest 128 45 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_45_3 : rest 128 45 15 = true := vizMemCalc_run_128_45_3.down
theorem row_128_45 : Rows 128 45 46 := single (bind run_128_45_0 (bind run_128_45_1 (bind run_128_45_2 run_128_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_29_0 : PLift (cut 129 29 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_29_0 : cut 129 29 0 14 = true := vizMemCalc_run_129_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_29_1 : PLift (cut 129 29 14 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_29_1 : cut 129 29 14 29 = true := vizMemCalc_run_129_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_29_2 : PLift (rest 129 29 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_29_2 : rest 129 29 43 = true := vizMemCalc_run_129_29_2.down
theorem row_129_29 : Rows 129 29 30 := single (bind run_129_29_0 (bind run_129_29_1 run_129_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_51_0 : PLift (cut 129 51 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_51_0 : cut 129 51 0 11 = true := vizMemCalc_run_129_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_51_1 : PLift (cut 129 51 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_51_1 : cut 129 51 11 14 = true := vizMemCalc_run_129_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_51_2 : PLift (rest 129 51 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_51_2 : rest 129 51 25 = true := vizMemCalc_run_129_51_2.down
theorem row_129_51 : Rows 129 51 52 := single (bind run_129_51_0 (bind run_129_51_1 run_129_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_120_0 : PLift (cut 129 120 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_120_0 : cut 129 120 0 9 = true := vizMemCalc_run_129_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_120_1 : PLift (rest 129 120 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_120_1 : rest 129 120 9 = true := vizMemCalc_run_129_120_1.down
theorem row_129_120 : Rows 129 120 121 := single (bind run_129_120_0 run_129_120_1)


end KTen.SupportBatch
