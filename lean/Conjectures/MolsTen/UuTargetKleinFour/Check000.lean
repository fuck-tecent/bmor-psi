import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_9_9 : PLift (many 9 9 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_9_9 : many 9 9 11 = true := vizMemCalc_run_9_9.down
theorem row_9_9 : Rows 9 9 20 := block run_9_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_27 : PLift (many 27 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_27 : many 27 27 2 = true := vizMemCalc_run_27_27.down
theorem row_27_27 : Rows 27 27 29 := block run_27_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_19_0 : PLift (cut 36 19 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_19_0 : cut 36 19 0 12 = true := vizMemCalc_run_36_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_19_1 : PLift (rest 36 19 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_19_1 : rest 36 19 12 = true := vizMemCalc_run_36_19_1.down
theorem row_36_19 : Rows 36 19 20 := single (bind run_36_19_0 run_36_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_12_0 : PLift (rest 45 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_12_0 : rest 45 12 0 = true := vizMemCalc_run_45_12_0.down
theorem row_45_12 : Rows 45 12 13 := single run_45_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_60_0 : PLift (rest 47 60 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_60_0 : rest 47 60 0 = true := vizMemCalc_run_47_60_0.down
theorem row_47_60 : Rows 47 60 61 := single run_47_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_56_0 : PLift (cut 48 56 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_56_0 : cut 48 56 0 12 = true := vizMemCalc_run_48_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_56_1 : PLift (cut 48 56 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_56_1 : cut 48 56 12 5 = true := vizMemCalc_run_48_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_56_2 : PLift (cut 48 56 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_56_2 : cut 48 56 17 7 = true := vizMemCalc_run_48_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_56_3 : PLift (cut 48 56 24 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_56_3 : cut 48 56 24 12 = true := vizMemCalc_run_48_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_56_4 : PLift (rest 48 56 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_56_4 : rest 48 56 36 = true := vizMemCalc_run_48_56_4.down
theorem row_48_56 : Rows 48 56 57 := single (bind run_48_56_0 (bind run_48_56_1 (bind run_48_56_2 (bind run_48_56_3 run_48_56_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_58_0 : PLift (cut 50 58 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_58_0 : cut 50 58 0 26 = true := vizMemCalc_run_50_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_58_1 : PLift (cut 50 58 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_58_1 : cut 50 58 26 2 = true := vizMemCalc_run_50_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_58_2 : PLift (cut 50 58 28 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_58_2 : cut 50 58 28 11 = true := vizMemCalc_run_50_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_58_3 : PLift (rest 50 58 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_58_3 : rest 50 58 39 = true := vizMemCalc_run_50_58_3.down
theorem row_50_58 : Rows 50 58 59 := single (bind run_50_58_0 (bind run_50_58_1 (bind run_50_58_2 run_50_58_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_70_0 : PLift (cut 50 70 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_70_0 : cut 50 70 0 15 = true := vizMemCalc_run_50_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_70_1 : PLift (rest 50 70 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_70_1 : rest 50 70 15 = true := vizMemCalc_run_50_70_1.down
theorem row_50_70 : Rows 50 70 71 := single (bind run_50_70_0 run_50_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_11_0 : PLift (cut 51 11 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_11_0 : cut 51 11 0 13 = true := vizMemCalc_run_51_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_11_1 : PLift (rest 51 11 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_11_1 : rest 51 11 13 = true := vizMemCalc_run_51_11_1.down
theorem row_51_11 : Rows 51 11 12 := single (bind run_51_11_0 run_51_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_17_0 : PLift (rest 51 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_17_0 : rest 51 17 0 = true := vizMemCalc_run_51_17_0.down
theorem row_51_17 : Rows 51 17 18 := single run_51_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_46_0 : PLift (cut 52 46 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_46_0 : cut 52 46 0 22 = true := vizMemCalc_run_52_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_46_1 : PLift (cut 52 46 22 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_46_1 : cut 52 46 22 19 = true := vizMemCalc_run_52_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_46_2 : PLift (rest 52 46 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_46_2 : rest 52 46 41 = true := vizMemCalc_run_52_46_2.down
theorem row_52_46 : Rows 52 46 47 := single (bind run_52_46_0 (bind run_52_46_1 run_52_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_116_0 : PLift (cut 52 116 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_116_0 : cut 52 116 0 9 = true := vizMemCalc_run_52_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_116_1 : PLift (rest 52 116 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_116_1 : rest 52 116 9 = true := vizMemCalc_run_52_116_1.down
theorem row_52_116 : Rows 52 116 117 := single (bind run_52_116_0 run_52_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_9_0 : PLift (cut 55 9 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_9_0 : cut 55 9 0 14 = true := vizMemCalc_run_55_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_9_1 : PLift (cut 55 9 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_9_1 : cut 55 9 14 4 = true := vizMemCalc_run_55_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_9_2 : PLift (rest 55 9 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_9_2 : rest 55 9 18 = true := vizMemCalc_run_55_9_2.down
theorem row_55_9 : Rows 55 9 10 := single (bind run_55_9_0 (bind run_55_9_1 run_55_9_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_77_0 : PLift (cut 58 77 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_77_0 : cut 58 77 0 13 = true := vizMemCalc_run_58_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_77_1 : PLift (cut 58 77 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_77_1 : cut 58 77 13 12 = true := vizMemCalc_run_58_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_77_2 : PLift (rest 58 77 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_77_2 : rest 58 77 25 = true := vizMemCalc_run_58_77_2.down
theorem row_58_77 : Rows 58 77 78 := single (bind run_58_77_0 (bind run_58_77_1 run_58_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_92_0 : PLift (rest 58 92 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_92_0 : rest 58 92 0 = true := vizMemCalc_run_58_92_0.down
theorem row_58_92 : Rows 58 92 93 := single run_58_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_20_0 : PLift (rest 59 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_20_0 : rest 59 20 0 = true := vizMemCalc_run_59_20_0.down
theorem row_59_20 : Rows 59 20 21 := single run_59_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_91_0 : PLift (rest 59 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_91_0 : rest 59 91 0 = true := vizMemCalc_run_59_91_0.down
theorem row_59_91 : Rows 59 91 92 := single run_59_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_129_0 : PLift (cut 59 129 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_129_0 : cut 59 129 0 9 = true := vizMemCalc_run_59_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_129_1 : PLift (cut 59 129 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_129_1 : cut 59 129 9 3 = true := vizMemCalc_run_59_129_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_129_2 : PLift (rest 59 129 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_129_2 : rest 59 129 12 = true := vizMemCalc_run_59_129_2.down
theorem row_59_129 : Rows 59 129 130 := single (bind run_59_129_0 (bind run_59_129_1 run_59_129_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_41_0 : PLift (rest 62 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_41_0 : rest 62 41 0 = true := vizMemCalc_run_62_41_0.down
theorem row_62_41 : Rows 62 41 42 := single run_62_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_46_0 : PLift (rest 66 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_46_0 : rest 66 46 0 = true := vizMemCalc_run_66_46_0.down
theorem row_66_46 : Rows 66 46 47 := single run_66_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_34 : PLift (many 68 34 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_34 : many 68 34 2 = true := vizMemCalc_run_68_34.down
theorem row_68_34 : Rows 68 34 36 := block run_68_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_40_0 : PLift (cut 70 40 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_40_0 : cut 70 40 0 23 = true := vizMemCalc_run_70_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_40_1 : PLift (rest 70 40 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_40_1 : rest 70 40 23 = true := vizMemCalc_run_70_40_1.down
theorem row_70_40 : Rows 70 40 41 := single (bind run_70_40_0 run_70_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_104_0 : PLift (cut 70 104 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_104_0 : cut 70 104 0 6 = true := vizMemCalc_run_70_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_104_1 : PLift (rest 70 104 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_104_1 : rest 70 104 6 = true := vizMemCalc_run_70_104_1.down
theorem row_70_104 : Rows 70 104 105 := single (bind run_70_104_0 run_70_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_105_0 : PLift (rest 70 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_105_0 : rest 70 105 0 = true := vizMemCalc_run_70_105_0.down
theorem row_70_105 : Rows 70 105 106 := single run_70_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_18_0 : PLift (rest 71 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_18_0 : rest 71 18 0 = true := vizMemCalc_run_71_18_0.down
theorem row_71_18 : Rows 71 18 19 := single run_71_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_13 : PLift (many 72 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_13 : many 72 13 2 = true := vizMemCalc_run_72_13.down
theorem row_72_13 : Rows 72 13 15 := block run_72_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_99_0 : PLift (rest 72 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_99_0 : rest 72 99 0 = true := vizMemCalc_run_72_99_0.down
theorem row_72_99 : Rows 72 99 100 := single run_72_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_31_0 : PLift (cut 74 31 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_31_0 : cut 74 31 0 31 = true := vizMemCalc_run_74_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_31_1 : PLift (rest 74 31 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_31_1 : rest 74 31 31 = true := vizMemCalc_run_74_31_1.down
theorem row_74_31 : Rows 74 31 32 := single (bind run_74_31_0 run_74_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_63_0 : PLift (cut 74 63 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_63_0 : cut 74 63 0 13 = true := vizMemCalc_run_74_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_63_1 : PLift (rest 74 63 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_63_1 : rest 74 63 13 = true := vizMemCalc_run_74_63_1.down
theorem row_74_63 : Rows 74 63 64 := single (bind run_74_63_0 run_74_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_72_0 : PLift (cut 74 72 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_72_0 : cut 74 72 0 13 = true := vizMemCalc_run_74_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_72_1 : PLift (rest 74 72 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_72_1 : rest 74 72 13 = true := vizMemCalc_run_74_72_1.down
theorem row_74_72 : Rows 74 72 73 := single (bind run_74_72_0 run_74_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_72_0 : PLift (rest 75 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_72_0 : rest 75 72 0 = true := vizMemCalc_run_75_72_0.down
theorem row_75_72 : Rows 75 72 73 := single run_75_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_0 : PLift (cut 76 49 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_0 : cut 76 49 0 4 = true := vizMemCalc_run_76_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_1 : PLift (cut 76 49 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_1 : cut 76 49 4 3 = true := vizMemCalc_run_76_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_2 : PLift (cut 76 49 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_2 : cut 76 49 7 7 = true := vizMemCalc_run_76_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_3 : PLift (cut 76 49 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_3 : cut 76 49 14 5 = true := vizMemCalc_run_76_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_4 : PLift (cut 76 49 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_4 : cut 76 49 19 2 = true := vizMemCalc_run_76_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_5 : PLift (cut 76 49 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_5 : cut 76 49 21 1 = true := vizMemCalc_run_76_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_6 : PLift (cut 76 49 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_6 : cut 76 49 22 6 = true := vizMemCalc_run_76_49_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_7 : PLift (cut 76 49 28 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_7 : cut 76 49 28 5 = true := vizMemCalc_run_76_49_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_8 : PLift (cut 76 49 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_8 : cut 76 49 33 3 = true := vizMemCalc_run_76_49_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_9 : PLift (cut 76 49 36 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_9 : cut 76 49 36 2 = true := vizMemCalc_run_76_49_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_10 : PLift (cut 76 49 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_10 : cut 76 49 38 1 = true := vizMemCalc_run_76_49_10.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_11 : PLift (cut 76 49 39 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_11 : cut 76 49 39 2 = true := vizMemCalc_run_76_49_11.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_12 : PLift (cut 76 49 41 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_49_12 : cut 76 49 41 1 = true := vizMemCalc_run_76_49_12.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_49_13 : PLift (rest 76 49 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_49_13 : rest 76 49 42 = true := vizMemCalc_run_76_49_13.down
theorem row_76_49 : Rows 76 49 50 := single (bind run_76_49_0 (bind run_76_49_1 (bind run_76_49_2 (bind run_76_49_3 (bind run_76_49_4 (bind run_76_49_5 (bind run_76_49_6 (bind run_76_49_7 (bind run_76_49_8 (bind run_76_49_9 (bind run_76_49_10 (bind run_76_49_11 (bind run_76_49_12 run_76_49_13)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_53_0 : PLift (cut 76 53 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_53_0 : cut 76 53 0 32 = true := vizMemCalc_run_76_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_53_1 : PLift (cut 76 53 32 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_53_1 : cut 76 53 32 10 = true := vizMemCalc_run_76_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_53_2 : PLift (rest 76 53 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_53_2 : rest 76 53 42 = true := vizMemCalc_run_76_53_2.down
theorem row_76_53 : Rows 76 53 54 := single (bind run_76_53_0 (bind run_76_53_1 run_76_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_6_0 : PLift (cut 79 6 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_6_0 : cut 79 6 0 6 = true := vizMemCalc_run_79_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_6_1 : PLift (rest 79 6 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_6_1 : rest 79 6 6 = true := vizMemCalc_run_79_6_1.down
theorem row_79_6 : Rows 79 6 7 := single (bind run_79_6_0 run_79_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_40_0 : PLift (cut 80 40 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_40_0 : cut 80 40 0 24 = true := vizMemCalc_run_80_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_40_1 : PLift (rest 80 40 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_40_1 : rest 80 40 24 = true := vizMemCalc_run_80_40_1.down
theorem row_80_40 : Rows 80 40 41 := single (bind run_80_40_0 run_80_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_48_0 : PLift (rest 80 48 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_48_0 : rest 80 48 0 = true := vizMemCalc_run_80_48_0.down
theorem row_80_48 : Rows 80 48 49 := single run_80_48_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_0_0 : PLift (rest 81 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_0_0 : rest 81 0 0 = true := vizMemCalc_run_81_0_0.down
theorem row_81_0 : Rows 81 0 1 := single run_81_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_71 : PLift (many 81 71 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_71 : many 81 71 5 = true := vizMemCalc_run_81_71.down
theorem row_81_71 : Rows 81 71 76 := block run_81_71

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_0 : PLift (cut 82 51 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_51_0 : cut 82 51 0 19 = true := vizMemCalc_run_82_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_1 : PLift (cut 82 51 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_51_1 : cut 82 51 19 3 = true := vizMemCalc_run_82_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_2 : PLift (cut 82 51 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_51_2 : cut 82 51 22 3 = true := vizMemCalc_run_82_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_3 : PLift (cut 82 51 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_51_3 : cut 82 51 25 4 = true := vizMemCalc_run_82_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_4 : PLift (cut 82 51 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_51_4 : cut 82 51 29 5 = true := vizMemCalc_run_82_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_51_5 : PLift (rest 82 51 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_51_5 : rest 82 51 34 = true := vizMemCalc_run_82_51_5.down
theorem row_82_51 : Rows 82 51 52 := single (bind run_82_51_0 (bind run_82_51_1 (bind run_82_51_2 (bind run_82_51_3 (bind run_82_51_4 run_82_51_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_53_0 : PLift (cut 82 53 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_53_0 : cut 82 53 0 20 = true := vizMemCalc_run_82_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_53_1 : PLift (cut 82 53 20 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_53_1 : cut 82 53 20 16 = true := vizMemCalc_run_82_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_53_2 : PLift (rest 82 53 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_53_2 : rest 82 53 36 = true := vizMemCalc_run_82_53_2.down
theorem row_82_53 : Rows 82 53 54 := single (bind run_82_53_0 (bind run_82_53_1 run_82_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_49_0 : PLift (cut 84 49 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_49_0 : cut 84 49 0 20 = true := vizMemCalc_run_84_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_49_1 : PLift (cut 84 49 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_49_1 : cut 84 49 20 1 = true := vizMemCalc_run_84_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_49_2 : PLift (cut 84 49 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_49_2 : cut 84 49 21 1 = true := vizMemCalc_run_84_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_49_3 : PLift (rest 84 49 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_49_3 : rest 84 49 22 = true := vizMemCalc_run_84_49_3.down
theorem row_84_49 : Rows 84 49 50 := single (bind run_84_49_0 (bind run_84_49_1 (bind run_84_49_2 run_84_49_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_54_0 : PLift (cut 84 54 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_54_0 : cut 84 54 0 19 = true := vizMemCalc_run_84_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_54_1 : PLift (cut 84 54 19 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_54_1 : cut 84 54 19 18 = true := vizMemCalc_run_84_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_54_2 : PLift (rest 84 54 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_54_2 : rest 84 54 37 = true := vizMemCalc_run_84_54_2.down
theorem row_84_54 : Rows 84 54 55 := single (bind run_84_54_0 (bind run_84_54_1 run_84_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_0_0 : PLift (cut 85 0 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_0_0 : cut 85 0 0 4 = true := vizMemCalc_run_85_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_0_1 : PLift (cut 85 0 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_0_1 : cut 85 0 4 1 = true := vizMemCalc_run_85_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_0_2 : PLift (cut 85 0 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_0_2 : cut 85 0 5 1 = true := vizMemCalc_run_85_0_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_0_3 : PLift (cut 85 0 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_0_3 : cut 85 0 6 1 = true := vizMemCalc_run_85_0_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_0_4 : PLift (rest 85 0 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_0_4 : rest 85 0 7 = true := vizMemCalc_run_85_0_4.down
theorem row_85_0 : Rows 85 0 1 := single (bind run_85_0_0 (bind run_85_0_1 (bind run_85_0_2 (bind run_85_0_3 run_85_0_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_34_0 : PLift (cut 86 34 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_34_0 : cut 86 34 0 8 = true := vizMemCalc_run_86_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_34_1 : PLift (cut 86 34 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_34_1 : cut 86 34 8 9 = true := vizMemCalc_run_86_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_34_2 : PLift (rest 86 34 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_34_2 : rest 86 34 17 = true := vizMemCalc_run_86_34_2.down
theorem row_86_34 : Rows 86 34 35 := single (bind run_86_34_0 (bind run_86_34_1 run_86_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_8_0 : PLift (cut 87 8 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_8_0 : cut 87 8 0 3 = true := vizMemCalc_run_87_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_8_1 : PLift (cut 87 8 3 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_8_1 : cut 87 8 3 8 = true := vizMemCalc_run_87_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_8_2 : PLift (rest 87 8 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_8_2 : rest 87 8 11 = true := vizMemCalc_run_87_8_2.down
theorem row_87_8 : Rows 87 8 9 := single (bind run_87_8_0 (bind run_87_8_1 run_87_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_61_0 : PLift (cut 88 61 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_61_0 : cut 88 61 0 16 = true := vizMemCalc_run_88_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_61_1 : PLift (cut 88 61 16 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_61_1 : cut 88 61 16 19 = true := vizMemCalc_run_88_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_61_2 : PLift (rest 88 61 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_61_2 : rest 88 61 35 = true := vizMemCalc_run_88_61_2.down
theorem row_88_61 : Rows 88 61 62 := single (bind run_88_61_0 (bind run_88_61_1 run_88_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_82_0 : PLift (cut 88 82 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_82_0 : cut 88 82 0 19 = true := vizMemCalc_run_88_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_82_1 : PLift (rest 88 82 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_82_1 : rest 88 82 19 = true := vizMemCalc_run_88_82_1.down
theorem row_88_82 : Rows 88 82 83 := single (bind run_88_82_0 run_88_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_99_0 : PLift (rest 89 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_99_0 : rest 89 99 0 = true := vizMemCalc_run_89_99_0.down
theorem row_89_99 : Rows 89 99 100 := single run_89_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_4_0 : PLift (cut 90 4 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_4_0 : cut 90 4 0 25 = true := vizMemCalc_run_90_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_4_1 : PLift (cut 90 4 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_4_1 : cut 90 4 25 4 = true := vizMemCalc_run_90_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_4_2 : PLift (rest 90 4 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_4_2 : rest 90 4 29 = true := vizMemCalc_run_90_4_2.down
theorem row_90_4 : Rows 90 4 5 := single (bind run_90_4_0 (bind run_90_4_1 run_90_4_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_49_0 : PLift (cut 90 49 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_49_0 : cut 90 49 0 24 = true := vizMemCalc_run_90_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_49_1 : PLift (cut 90 49 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_49_1 : cut 90 49 24 6 = true := vizMemCalc_run_90_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_49_2 : PLift (cut 90 49 30 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_49_2 : cut 90 49 30 15 = true := vizMemCalc_run_90_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_49_3 : PLift (rest 90 49 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_49_3 : rest 90 49 45 = true := vizMemCalc_run_90_49_3.down
theorem row_90_49 : Rows 90 49 50 := single (bind run_90_49_0 (bind run_90_49_1 (bind run_90_49_2 run_90_49_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_46_0 : PLift (cut 97 46 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_46_0 : cut 97 46 0 9 = true := vizMemCalc_run_97_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_46_1 : PLift (cut 97 46 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_46_1 : cut 97 46 9 9 = true := vizMemCalc_run_97_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_46_2 : PLift (cut 97 46 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_46_2 : cut 97 46 18 4 = true := vizMemCalc_run_97_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_46_3 : PLift (cut 97 46 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_46_3 : cut 97 46 22 6 = true := vizMemCalc_run_97_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_46_4 : PLift (rest 97 46 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_46_4 : rest 97 46 28 = true := vizMemCalc_run_97_46_4.down
theorem row_97_46 : Rows 97 46 47 := single (bind run_97_46_0 (bind run_97_46_1 (bind run_97_46_2 (bind run_97_46_3 run_97_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_28_0 : PLift (cut 98 28 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_28_0 : cut 98 28 0 27 = true := vizMemCalc_run_98_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_28_1 : PLift (cut 98 28 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_28_1 : cut 98 28 27 7 = true := vizMemCalc_run_98_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_28_2 : PLift (rest 98 28 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_28_2 : rest 98 28 34 = true := vizMemCalc_run_98_28_2.down
theorem row_98_28 : Rows 98 28 29 := single (bind run_98_28_0 (bind run_98_28_1 run_98_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_69_0 : PLift (rest 98 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_69_0 : rest 98 69 0 = true := vizMemCalc_run_98_69_0.down
theorem row_98_69 : Rows 98 69 70 := single run_98_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_20_0 : PLift (rest 101 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_20_0 : rest 101 20 0 = true := vizMemCalc_run_101_20_0.down
theorem row_101_20 : Rows 101 20 21 := single run_101_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_79_0 : PLift (cut 102 79 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_79_0 : cut 102 79 0 17 = true := vizMemCalc_run_102_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_79_1 : PLift (rest 102 79 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_79_1 : rest 102 79 17 = true := vizMemCalc_run_102_79_1.down
theorem row_102_79 : Rows 102 79 80 := single (bind run_102_79_0 run_102_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_12 : PLift (many 104 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_12 : many 104 12 2 = true := vizMemCalc_run_104_12.down
theorem row_104_12 : Rows 104 12 14 := block run_104_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_53_0 : PLift (cut 105 53 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_53_0 : cut 105 53 0 15 = true := vizMemCalc_run_105_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_53_1 : PLift (cut 105 53 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_53_1 : cut 105 53 15 14 = true := vizMemCalc_run_105_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_53_2 : PLift (cut 105 53 29 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_53_2 : cut 105 53 29 10 = true := vizMemCalc_run_105_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_53_3 : PLift (cut 105 53 39 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_53_3 : cut 105 53 39 1 = true := vizMemCalc_run_105_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_53_4 : PLift (rest 105 53 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_53_4 : rest 105 53 40 = true := vizMemCalc_run_105_53_4.down
theorem row_105_53 : Rows 105 53 54 := single (bind run_105_53_0 (bind run_105_53_1 (bind run_105_53_2 (bind run_105_53_3 run_105_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_69_0 : PLift (rest 105 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_69_0 : rest 105 69 0 = true := vizMemCalc_run_105_69_0.down
theorem row_105_69 : Rows 105 69 70 := single run_105_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_103_0 : PLift (rest 105 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_103_0 : rest 105 103 0 = true := vizMemCalc_run_105_103_0.down
theorem row_105_103 : Rows 105 103 104 := single run_105_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_27_0 : PLift (rest 109 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_27_0 : rest 109 27 0 = true := vizMemCalc_run_109_27_0.down
theorem row_109_27 : Rows 109 27 28 := single run_109_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_44 : PLift (many 109 44 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_44 : many 109 44 2 = true := vizMemCalc_run_109_44.down
theorem row_109_44 : Rows 109 44 46 := block run_109_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_34 : PLift (many 113 34 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_34 : many 113 34 7 = true := vizMemCalc_run_113_34.down
theorem row_113_34 : Rows 113 34 41 := block run_113_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_57_0 : PLift (cut 118 57 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_57_0 : cut 118 57 0 21 = true := vizMemCalc_run_118_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_57_1 : PLift (rest 118 57 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_57_1 : rest 118 57 21 = true := vizMemCalc_run_118_57_1.down
theorem row_118_57 : Rows 118 57 58 := single (bind run_118_57_0 run_118_57_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_66_0 : PLift (rest 118 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_66_0 : rest 118 66 0 = true := vizMemCalc_run_118_66_0.down
theorem row_118_66 : Rows 118 66 67 := single run_118_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_80_0 : PLift (cut 118 80 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_80_0 : cut 118 80 0 18 = true := vizMemCalc_run_118_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_80_1 : PLift (rest 118 80 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_80_1 : rest 118 80 18 = true := vizMemCalc_run_118_80_1.down
theorem row_118_80 : Rows 118 80 81 := single (bind run_118_80_0 run_118_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_92_0 : PLift (rest 118 92 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_92_0 : rest 118 92 0 = true := vizMemCalc_run_118_92_0.down
theorem row_118_92 : Rows 118 92 93 := single run_118_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_3_0 : PLift (cut 119 3 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_3_0 : cut 119 3 0 34 = true := vizMemCalc_run_119_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_3_1 : PLift (rest 119 3 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_3_1 : rest 119 3 34 = true := vizMemCalc_run_119_3_1.down
theorem row_119_3 : Rows 119 3 4 := single (bind run_119_3_0 run_119_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_27_0 : PLift (cut 119 27 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_27_0 : cut 119 27 0 28 = true := vizMemCalc_run_119_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_27_1 : PLift (rest 119 27 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_27_1 : rest 119 27 28 = true := vizMemCalc_run_119_27_1.down
theorem row_119_27 : Rows 119 27 28 := single (bind run_119_27_0 run_119_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_60_0 : PLift (cut 119 60 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_60_0 : cut 119 60 0 23 = true := vizMemCalc_run_119_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_60_1 : PLift (cut 119 60 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_60_1 : cut 119 60 23 15 = true := vizMemCalc_run_119_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_60_2 : PLift (rest 119 60 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_60_2 : rest 119 60 38 = true := vizMemCalc_run_119_60_2.down
theorem row_119_60 : Rows 119 60 61 := single (bind run_119_60_0 (bind run_119_60_1 run_119_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_52_0 : PLift (cut 122 52 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_52_0 : cut 122 52 0 12 = true := vizMemCalc_run_122_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_52_1 : PLift (rest 122 52 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_52_1 : rest 122 52 12 = true := vizMemCalc_run_122_52_1.down
theorem row_122_52 : Rows 122 52 53 := single (bind run_122_52_0 run_122_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_64_0 : PLift (cut 125 64 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_64_0 : cut 125 64 0 12 = true := vizMemCalc_run_125_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_64_1 : PLift (rest 125 64 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_64_1 : rest 125 64 12 = true := vizMemCalc_run_125_64_1.down
theorem row_125_64 : Rows 125 64 65 := single (bind run_125_64_0 run_125_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_27_0 : PLift (cut 126 27 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_27_0 : cut 126 27 0 12 = true := vizMemCalc_run_126_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_27_1 : PLift (rest 126 27 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_27_1 : rest 126 27 12 = true := vizMemCalc_run_126_27_1.down
theorem row_126_27 : Rows 126 27 28 := single (bind run_126_27_0 run_126_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_40 : PLift (many 126 40 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_40 : many 126 40 2 = true := vizMemCalc_run_126_40.down
theorem row_126_40 : Rows 126 40 42 := block run_126_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_35_0 : PLift (cut 128 35 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_35_0 : cut 128 35 0 19 = true := vizMemCalc_run_128_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_35_1 : PLift (rest 128 35 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_35_1 : rest 128 35 19 = true := vizMemCalc_run_128_35_1.down
theorem row_128_35 : Rows 128 35 36 := single (bind run_128_35_0 run_128_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_25_0 : PLift (cut 129 25 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_25_0 : cut 129 25 0 26 = true := vizMemCalc_run_129_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_25_1 : PLift (rest 129 25 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_25_1 : rest 129 25 26 = true := vizMemCalc_run_129_25_1.down
theorem row_129_25 : Rows 129 25 26 := single (bind run_129_25_0 run_129_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_60_0 : PLift (cut 129 60 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_60_0 : cut 129 60 0 12 = true := vizMemCalc_run_129_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_60_1 : PLift (cut 129 60 12 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_60_1 : cut 129 60 12 4 = true := vizMemCalc_run_129_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_60_2 : PLift (cut 129 60 16 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_60_2 : cut 129 60 16 19 = true := vizMemCalc_run_129_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_60_3 : PLift (rest 129 60 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_60_3 : rest 129 60 35 = true := vizMemCalc_run_129_60_3.down
theorem row_129_60 : Rows 129 60 61 := single (bind run_129_60_0 (bind run_129_60_1 (bind run_129_60_2 run_129_60_3)))


end KTen.SupportBatch
