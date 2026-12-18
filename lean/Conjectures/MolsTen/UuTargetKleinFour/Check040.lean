import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_38 : PLift (many 19 38 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_38 : many 19 38 11 = true := vizMemCalc_run_19_38.down
theorem row_19_38 : Rows 19 38 49 := block run_19_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_14_0 : PLift (cut 20 14 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_14_0 : cut 20 14 0 9 = true := vizMemCalc_run_20_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_14_1 : PLift (cut 20 14 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_14_1 : cut 20 14 9 9 = true := vizMemCalc_run_20_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_14_2 : PLift (cut 20 14 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_14_2 : cut 20 14 18 4 = true := vizMemCalc_run_20_14_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_14_3 : PLift (cut 20 14 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_14_3 : cut 20 14 22 3 = true := vizMemCalc_run_20_14_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_14_4 : PLift (rest 20 14 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_14_4 : rest 20 14 25 = true := vizMemCalc_run_20_14_4.down
theorem row_20_14 : Rows 20 14 15 := single (bind run_20_14_0 (bind run_20_14_1 (bind run_20_14_2 (bind run_20_14_3 run_20_14_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_23_0 : PLift (cut 27 23 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_23_0 : cut 27 23 0 9 = true := vizMemCalc_run_27_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_23_1 : PLift (rest 27 23 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_23_1 : rest 27 23 9 = true := vizMemCalc_run_27_23_1.down
theorem row_27_23 : Rows 27 23 24 := single (bind run_27_23_0 run_27_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_42 : PLift (many 27 42 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_42 : many 27 42 3 = true := vizMemCalc_run_27_42.down
theorem row_27_42 : Rows 27 42 45 := block run_27_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_2 : PLift (many 38 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_38_2 : many 38 2 2 = true := vizMemCalc_run_38_2.down
theorem row_38_2 : Rows 38 2 4 := block run_38_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_32_0 : PLift (rest 44 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_32_0 : rest 44 32 0 = true := vizMemCalc_run_44_32_0.down
theorem row_44_32 : Rows 44 32 33 := single run_44_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_3_0 : PLift (rest 46 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_3_0 : rest 46 3 0 = true := vizMemCalc_run_46_3_0.down
theorem row_46_3 : Rows 46 3 4 := single run_46_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_77_0 : PLift (cut 47 77 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_77_0 : cut 47 77 0 8 = true := vizMemCalc_run_47_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_77_1 : PLift (cut 47 77 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_77_1 : cut 47 77 8 7 = true := vizMemCalc_run_47_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_77_2 : PLift (cut 47 77 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_77_2 : cut 47 77 15 5 = true := vizMemCalc_run_47_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_77_3 : PLift (rest 47 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_77_3 : rest 47 77 20 = true := vizMemCalc_run_47_77_3.down
theorem row_47_77 : Rows 47 77 78 := single (bind run_47_77_0 (bind run_47_77_1 (bind run_47_77_2 run_47_77_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_86_0 : PLift (cut 48 86 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_86_0 : cut 48 86 0 12 = true := vizMemCalc_run_48_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_86_1 : PLift (cut 48 86 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_86_1 : cut 48 86 12 10 = true := vizMemCalc_run_48_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_86_2 : PLift (rest 48 86 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_86_2 : rest 48 86 22 = true := vizMemCalc_run_48_86_2.down
theorem row_48_86 : Rows 48 86 87 := single (bind run_48_86_0 (bind run_48_86_1 run_48_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_82_0 : PLift (cut 49 82 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_82_0 : cut 49 82 0 10 = true := vizMemCalc_run_49_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_82_1 : PLift (cut 49 82 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_82_1 : cut 49 82 10 9 = true := vizMemCalc_run_49_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_82_2 : PLift (rest 49 82 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_82_2 : rest 49 82 19 = true := vizMemCalc_run_49_82_2.down
theorem row_49_82 : Rows 49 82 83 := single (bind run_49_82_0 (bind run_49_82_1 run_49_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_104_0 : PLift (rest 49 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_104_0 : rest 49 104 0 = true := vizMemCalc_run_49_104_0.down
theorem row_49_104 : Rows 49 104 105 := single run_49_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_54_0 : PLift (cut 51 54 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_54_0 : cut 51 54 0 16 = true := vizMemCalc_run_51_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_54_1 : PLift (cut 51 54 16 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_54_1 : cut 51 54 16 12 = true := vizMemCalc_run_51_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_54_2 : PLift (rest 51 54 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_54_2 : rest 51 54 28 = true := vizMemCalc_run_51_54_2.down
theorem row_51_54 : Rows 51 54 55 := single (bind run_51_54_0 (bind run_51_54_1 run_51_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_12_0 : PLift (cut 52 12 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_12_0 : cut 52 12 0 23 = true := vizMemCalc_run_52_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_12_1 : PLift (rest 52 12 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_12_1 : rest 52 12 23 = true := vizMemCalc_run_52_12_1.down
theorem row_52_12 : Rows 52 12 13 := single (bind run_52_12_0 run_52_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_0 : PLift (cut 52 35 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_35_0 : cut 52 35 0 12 = true := vizMemCalc_run_52_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_1 : PLift (cut 52 35 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_35_1 : cut 52 35 12 8 = true := vizMemCalc_run_52_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_2 : PLift (cut 52 35 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_35_2 : cut 52 35 20 8 = true := vizMemCalc_run_52_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_3 : PLift (cut 52 35 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_35_3 : cut 52 35 28 4 = true := vizMemCalc_run_52_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_4 : PLift (cut 52 35 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_35_4 : cut 52 35 32 9 = true := vizMemCalc_run_52_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_35_5 : PLift (rest 52 35 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_35_5 : rest 52 35 41 = true := vizMemCalc_run_52_35_5.down
theorem row_52_35 : Rows 52 35 36 := single (bind run_52_35_0 (bind run_52_35_1 (bind run_52_35_2 (bind run_52_35_3 (bind run_52_35_4 run_52_35_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_96_0 : PLift (cut 52 96 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_96_0 : cut 52 96 0 7 = true := vizMemCalc_run_52_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_96_1 : PLift (cut 52 96 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_96_1 : cut 52 96 7 3 = true := vizMemCalc_run_52_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_96_2 : PLift (cut 52 96 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_96_2 : cut 52 96 10 11 = true := vizMemCalc_run_52_96_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_96_3 : PLift (rest 52 96 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_96_3 : rest 52 96 21 = true := vizMemCalc_run_52_96_3.down
theorem row_52_96 : Rows 52 96 97 := single (bind run_52_96_0 (bind run_52_96_1 (bind run_52_96_2 run_52_96_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_63_0 : PLift (rest 54 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_63_0 : rest 54 63 0 = true := vizMemCalc_run_54_63_0.down
theorem row_54_63 : Rows 54 63 64 := single run_54_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_86_0 : PLift (cut 54 86 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_86_0 : cut 54 86 0 5 = true := vizMemCalc_run_54_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_86_1 : PLift (rest 54 86 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_86_1 : rest 54 86 5 = true := vizMemCalc_run_54_86_1.down
theorem row_54_86 : Rows 54 86 87 := single (bind run_54_86_0 run_54_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_28_0 : PLift (cut 55 28 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_28_0 : cut 55 28 0 22 = true := vizMemCalc_run_55_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_28_1 : PLift (rest 55 28 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_28_1 : rest 55 28 22 = true := vizMemCalc_run_55_28_1.down
theorem row_55_28 : Rows 55 28 29 := single (bind run_55_28_0 run_55_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_16_0 : PLift (cut 58 16 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_16_0 : cut 58 16 0 22 = true := vizMemCalc_run_58_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_16_1 : PLift (rest 58 16 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_16_1 : rest 58 16 22 = true := vizMemCalc_run_58_16_1.down
theorem row_58_16 : Rows 58 16 17 := single (bind run_58_16_0 run_58_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_36_0 : PLift (cut 58 36 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_36_0 : cut 58 36 0 36 = true := vizMemCalc_run_58_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_36_1 : PLift (rest 58 36 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_36_1 : rest 58 36 36 = true := vizMemCalc_run_58_36_1.down
theorem row_58_36 : Rows 58 36 37 := single (bind run_58_36_0 run_58_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_54_0 : PLift (cut 58 54 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_54_0 : cut 58 54 0 17 = true := vizMemCalc_run_58_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_54_1 : PLift (rest 58 54 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_54_1 : rest 58 54 17 = true := vizMemCalc_run_58_54_1.down
theorem row_58_54 : Rows 58 54 55 := single (bind run_58_54_0 run_58_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_83_0 : PLift (cut 59 83 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_83_0 : cut 59 83 0 18 = true := vizMemCalc_run_59_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_83_1 : PLift (rest 59 83 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_83_1 : rest 59 83 18 = true := vizMemCalc_run_59_83_1.down
theorem row_59_83 : Rows 59 83 84 := single (bind run_59_83_0 run_59_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_41 : PLift (many 60 41 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_41 : many 60 41 3 = true := vizMemCalc_run_60_41.down
theorem row_60_41 : Rows 60 41 44 := block run_60_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_55_0 : PLift (rest 63 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_55_0 : rest 63 55 0 = true := vizMemCalc_run_63_55_0.down
theorem row_63_55 : Rows 63 55 56 := single run_63_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_21_0 : PLift (cut 65 21 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_65_21_0 : cut 65 21 0 5 = true := vizMemCalc_run_65_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_21_1 : PLift (rest 65 21 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_65_21_1 : rest 65 21 5 = true := vizMemCalc_run_65_21_1.down
theorem row_65_21 : Rows 65 21 22 := single (bind run_65_21_0 run_65_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_4_0 : PLift (rest 67 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_4_0 : rest 67 4 0 = true := vizMemCalc_run_67_4_0.down
theorem row_67_4 : Rows 67 4 5 := single run_67_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_60_0 : PLift (rest 67 60 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_60_0 : rest 67 60 0 = true := vizMemCalc_run_67_60_0.down
theorem row_67_60 : Rows 67 60 61 := single run_67_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_36 : PLift (many 68 36 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_36 : many 68 36 4 = true := vizMemCalc_run_68_36.down
theorem row_68_36 : Rows 68 36 40 := block run_68_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_55_0 : PLift (cut 69 55 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_55_0 : cut 69 55 0 9 = true := vizMemCalc_run_69_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_55_1 : PLift (cut 69 55 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_55_1 : cut 69 55 9 11 = true := vizMemCalc_run_69_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_55_2 : PLift (cut 69 55 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_55_2 : cut 69 55 20 4 = true := vizMemCalc_run_69_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_55_3 : PLift (cut 69 55 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_55_3 : cut 69 55 24 5 = true := vizMemCalc_run_69_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_55_4 : PLift (rest 69 55 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_55_4 : rest 69 55 29 = true := vizMemCalc_run_69_55_4.down
theorem row_69_55 : Rows 69 55 56 := single (bind run_69_55_0 (bind run_69_55_1 (bind run_69_55_2 (bind run_69_55_3 run_69_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_77_0 : PLift (cut 69 77 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_77_0 : cut 69 77 0 14 = true := vizMemCalc_run_69_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_77_1 : PLift (cut 69 77 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_77_1 : cut 69 77 14 5 = true := vizMemCalc_run_69_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_77_2 : PLift (rest 69 77 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_77_2 : rest 69 77 19 = true := vizMemCalc_run_69_77_2.down
theorem row_69_77 : Rows 69 77 78 := single (bind run_69_77_0 (bind run_69_77_1 run_69_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_50_0 : PLift (cut 73 50 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_50_0 : cut 73 50 0 15 = true := vizMemCalc_run_73_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_50_1 : PLift (cut 73 50 15 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_50_1 : cut 73 50 15 18 = true := vizMemCalc_run_73_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_50_2 : PLift (cut 73 50 33 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_50_2 : cut 73 50 33 8 = true := vizMemCalc_run_73_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_50_3 : PLift (cut 73 50 41 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_50_3 : cut 73 50 41 4 = true := vizMemCalc_run_73_50_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_50_4 : PLift (rest 73 50 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_50_4 : rest 73 50 45 = true := vizMemCalc_run_73_50_4.down
theorem row_73_50 : Rows 73 50 51 := single (bind run_73_50_0 (bind run_73_50_1 (bind run_73_50_2 (bind run_73_50_3 run_73_50_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_5_0 : PLift (cut 74 5 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_5_0 : cut 74 5 0 32 = true := vizMemCalc_run_74_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_5_1 : PLift (rest 74 5 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_5_1 : rest 74 5 32 = true := vizMemCalc_run_74_5_1.down
theorem row_74_5 : Rows 74 5 6 := single (bind run_74_5_0 run_74_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_0 : PLift (cut 74 90 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_0 : cut 74 90 0 3 = true := vizMemCalc_run_74_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_1 : PLift (cut 74 90 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_1 : cut 74 90 3 6 = true := vizMemCalc_run_74_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_2 : PLift (cut 74 90 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_2 : cut 74 90 9 4 = true := vizMemCalc_run_74_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_3 : PLift (cut 74 90 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_3 : cut 74 90 13 2 = true := vizMemCalc_run_74_90_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_4 : PLift (cut 74 90 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_4 : cut 74 90 15 2 = true := vizMemCalc_run_74_90_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_5 : PLift (cut 74 90 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_5 : cut 74 90 17 3 = true := vizMemCalc_run_74_90_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_6 : PLift (cut 74 90 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_90_6 : cut 74 90 20 4 = true := vizMemCalc_run_74_90_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_90_7 : PLift (rest 74 90 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_90_7 : rest 74 90 24 = true := vizMemCalc_run_74_90_7.down
theorem row_74_90 : Rows 74 90 91 := single (bind run_74_90_0 (bind run_74_90_1 (bind run_74_90_2 (bind run_74_90_3 (bind run_74_90_4 (bind run_74_90_5 (bind run_74_90_6 run_74_90_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_101_0 : PLift (cut 74 101 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_101_0 : cut 74 101 0 7 = true := vizMemCalc_run_74_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_101_1 : PLift (rest 74 101 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_101_1 : rest 74 101 7 = true := vizMemCalc_run_74_101_1.down
theorem row_74_101 : Rows 74 101 102 := single (bind run_74_101_0 run_74_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_56_0 : PLift (cut 75 56 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_56_0 : cut 75 56 0 17 = true := vizMemCalc_run_75_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_56_1 : PLift (cut 75 56 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_56_1 : cut 75 56 17 4 = true := vizMemCalc_run_75_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_56_2 : PLift (cut 75 56 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_56_2 : cut 75 56 21 7 = true := vizMemCalc_run_75_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_56_3 : PLift (rest 75 56 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_56_3 : rest 75 56 28 = true := vizMemCalc_run_75_56_3.down
theorem row_75_56 : Rows 75 56 57 := single (bind run_75_56_0 (bind run_75_56_1 (bind run_75_56_2 run_75_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_58_0 : PLift (cut 75 58 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_58_0 : cut 75 58 0 19 = true := vizMemCalc_run_75_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_58_1 : PLift (cut 75 58 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_58_1 : cut 75 58 19 12 = true := vizMemCalc_run_75_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_58_2 : PLift (cut 75 58 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_58_2 : cut 75 58 31 4 = true := vizMemCalc_run_75_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_58_3 : PLift (cut 75 58 35 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_58_3 : cut 75 58 35 6 = true := vizMemCalc_run_75_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_58_4 : PLift (rest 75 58 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_58_4 : rest 75 58 41 = true := vizMemCalc_run_75_58_4.down
theorem row_75_58 : Rows 75 58 59 := single (bind run_75_58_0 (bind run_75_58_1 (bind run_75_58_2 (bind run_75_58_3 run_75_58_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_0 : PLift (cut 75 85 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_85_0 : cut 75 85 0 6 = true := vizMemCalc_run_75_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_1 : PLift (cut 75 85 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_85_1 : cut 75 85 6 5 = true := vizMemCalc_run_75_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_2 : PLift (cut 75 85 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_85_2 : cut 75 85 11 3 = true := vizMemCalc_run_75_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_3 : PLift (cut 75 85 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_85_3 : cut 75 85 14 4 = true := vizMemCalc_run_75_85_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_4 : PLift (cut 75 85 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_85_4 : cut 75 85 18 3 = true := vizMemCalc_run_75_85_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_85_5 : PLift (rest 75 85 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_85_5 : rest 75 85 21 = true := vizMemCalc_run_75_85_5.down
theorem row_75_85 : Rows 75 85 86 := single (bind run_75_85_0 (bind run_75_85_1 (bind run_75_85_2 (bind run_75_85_3 (bind run_75_85_4 run_75_85_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_70_0 : PLift (rest 76 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_70_0 : rest 76 70 0 = true := vizMemCalc_run_76_70_0.down
theorem row_76_70 : Rows 76 70 71 := single run_76_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_90_0 : PLift (cut 76 90 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_90_0 : cut 76 90 0 16 = true := vizMemCalc_run_76_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_90_1 : PLift (cut 76 90 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_90_1 : cut 76 90 16 9 = true := vizMemCalc_run_76_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_90_2 : PLift (rest 76 90 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_90_2 : rest 76 90 25 = true := vizMemCalc_run_76_90_2.down
theorem row_76_90 : Rows 76 90 91 := single (bind run_76_90_0 (bind run_76_90_1 run_76_90_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_20_0 : PLift (cut 79 20 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_20_0 : cut 79 20 0 10 = true := vizMemCalc_run_79_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_20_1 : PLift (rest 79 20 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_20_1 : rest 79 20 10 = true := vizMemCalc_run_79_20_1.down
theorem row_79_20 : Rows 79 20 21 := single (bind run_79_20_0 run_79_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_25_0 : PLift (rest 79 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_25_0 : rest 79 25 0 = true := vizMemCalc_run_79_25_0.down
theorem row_79_25 : Rows 79 25 26 := single run_79_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_1 : PLift (many 80 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_1 : many 80 1 2 = true := vizMemCalc_run_80_1.down
theorem row_80_1 : Rows 80 1 3 := block run_80_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_12 : PLift (many 80 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_12 : many 80 12 2 = true := vizMemCalc_run_80_12.down
theorem row_80_12 : Rows 80 12 14 := block run_80_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_6_0 : PLift (cut 82 6 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_6_0 : cut 82 6 0 10 = true := vizMemCalc_run_82_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_6_1 : PLift (cut 82 6 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_6_1 : cut 82 6 10 12 = true := vizMemCalc_run_82_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_6_2 : PLift (rest 82 6 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_6_2 : rest 82 6 22 = true := vizMemCalc_run_82_6_2.down
theorem row_82_6 : Rows 82 6 7 := single (bind run_82_6_0 (bind run_82_6_1 run_82_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_96_0 : PLift (rest 84 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_96_0 : rest 84 96 0 = true := vizMemCalc_run_84_96_0.down
theorem row_84_96 : Rows 84 96 97 := single run_84_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_37_0 : PLift (rest 85 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_37_0 : rest 85 37 0 = true := vizMemCalc_run_85_37_0.down
theorem row_85_37 : Rows 85 37 38 := single run_85_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_60_0 : PLift (rest 86 60 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_60_0 : rest 86 60 0 = true := vizMemCalc_run_86_60_0.down
theorem row_86_60 : Rows 86 60 61 := single run_86_60_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_25_0 : PLift (cut 87 25 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_25_0 : cut 87 25 0 23 = true := vizMemCalc_run_87_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_25_1 : PLift (cut 87 25 23 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_25_1 : cut 87 25 23 2 = true := vizMemCalc_run_87_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_25_2 : PLift (rest 87 25 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_25_2 : rest 87 25 25 = true := vizMemCalc_run_87_25_2.down
theorem row_87_25 : Rows 87 25 26 := single (bind run_87_25_0 (bind run_87_25_1 run_87_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_80_0 : PLift (cut 87 80 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_80_0 : cut 87 80 0 5 = true := vizMemCalc_run_87_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_80_1 : PLift (rest 87 80 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_80_1 : rest 87 80 5 = true := vizMemCalc_run_87_80_1.down
theorem row_87_80 : Rows 87 80 81 := single (bind run_87_80_0 run_87_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_40_0 : PLift (cut 88 40 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_40_0 : cut 88 40 0 34 = true := vizMemCalc_run_88_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_40_1 : PLift (cut 88 40 34 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_40_1 : cut 88 40 34 5 = true := vizMemCalc_run_88_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_40_2 : PLift (rest 88 40 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_40_2 : rest 88 40 39 = true := vizMemCalc_run_88_40_2.down
theorem row_88_40 : Rows 88 40 41 := single (bind run_88_40_0 (bind run_88_40_1 run_88_40_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_105_0 : PLift (cut 88 105 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_105_0 : cut 88 105 0 8 = true := vizMemCalc_run_88_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_105_1 : PLift (rest 88 105 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_105_1 : rest 88 105 8 = true := vizMemCalc_run_88_105_1.down
theorem row_88_105 : Rows 88 105 106 := single (bind run_88_105_0 run_88_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_48_0 : PLift (cut 97 48 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_48_0 : cut 97 48 0 19 = true := vizMemCalc_run_97_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_48_1 : PLift (cut 97 48 19 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_48_1 : cut 97 48 19 10 = true := vizMemCalc_run_97_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_48_2 : PLift (rest 97 48 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_48_2 : rest 97 48 29 = true := vizMemCalc_run_97_48_2.down
theorem row_97_48 : Rows 97 48 49 := single (bind run_97_48_0 (bind run_97_48_1 run_97_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_69_0 : PLift (rest 97 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_69_0 : rest 97 69 0 = true := vizMemCalc_run_97_69_0.down
theorem row_97_69 : Rows 97 69 70 := single run_97_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_120_0 : PLift (cut 98 120 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_120_0 : cut 98 120 0 7 = true := vizMemCalc_run_98_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_120_1 : PLift (rest 98 120 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_120_1 : rest 98 120 7 = true := vizMemCalc_run_98_120_1.down
theorem row_98_120 : Rows 98 120 121 := single (bind run_98_120_0 run_98_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_14_0 : PLift (rest 101 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_14_0 : rest 101 14 0 = true := vizMemCalc_run_101_14_0.down
theorem row_101_14 : Rows 101 14 15 := single run_101_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_13_0 : PLift (rest 103 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_13_0 : rest 103 13 0 = true := vizMemCalc_run_103_13_0.down
theorem row_103_13 : Rows 103 13 14 := single run_103_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_96_0 : PLift (rest 103 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_96_0 : rest 103 96 0 = true := vizMemCalc_run_103_96_0.down
theorem row_103_96 : Rows 103 96 97 := single run_103_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_0 : PLift (cut 105 45 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_45_0 : cut 105 45 0 23 = true := vizMemCalc_run_105_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_1 : PLift (cut 105 45 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_45_1 : cut 105 45 23 4 = true := vizMemCalc_run_105_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_2 : PLift (cut 105 45 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_45_2 : cut 105 45 27 4 = true := vizMemCalc_run_105_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_3 : PLift (cut 105 45 31 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_45_3 : cut 105 45 31 9 = true := vizMemCalc_run_105_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_4 : PLift (cut 105 45 40 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_45_4 : cut 105 45 40 2 = true := vizMemCalc_run_105_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_45_5 : PLift (rest 105 45 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_45_5 : rest 105 45 42 = true := vizMemCalc_run_105_45_5.down
theorem row_105_45 : Rows 105 45 46 := single (bind run_105_45_0 (bind run_105_45_1 (bind run_105_45_2 (bind run_105_45_3 (bind run_105_45_4 run_105_45_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_64_0 : PLift (cut 105 64 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_64_0 : cut 105 64 0 4 = true := vizMemCalc_run_105_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_64_1 : PLift (cut 105 64 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_64_1 : cut 105 64 4 4 = true := vizMemCalc_run_105_64_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_64_2 : PLift (cut 105 64 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_64_2 : cut 105 64 8 9 = true := vizMemCalc_run_105_64_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_64_3 : PLift (rest 105 64 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_64_3 : rest 105 64 17 = true := vizMemCalc_run_105_64_3.down
theorem row_105_64 : Rows 105 64 65 := single (bind run_105_64_0 (bind run_105_64_1 (bind run_105_64_2 run_105_64_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_111_0 : PLift (cut 105 111 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_111_0 : cut 105 111 0 13 = true := vizMemCalc_run_105_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_111_1 : PLift (rest 105 111 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_111_1 : rest 105 111 13 = true := vizMemCalc_run_105_111_1.down
theorem row_105_111 : Rows 105 111 112 := single (bind run_105_111_0 run_105_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_113_0 : PLift (cut 105 113 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_113_0 : cut 105 113 0 4 = true := vizMemCalc_run_105_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_113_1 : PLift (cut 105 113 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_113_1 : cut 105 113 4 7 = true := vizMemCalc_run_105_113_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_113_2 : PLift (rest 105 113 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_113_2 : rest 105 113 11 = true := vizMemCalc_run_105_113_2.down
theorem row_105_113 : Rows 105 113 114 := single (bind run_105_113_0 (bind run_105_113_1 run_105_113_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_27 : PLift (many 107 27 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_27 : many 107 27 6 = true := vizMemCalc_run_107_27.down
theorem row_107_27 : Rows 107 27 33 := block run_107_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_11_0 : PLift (rest 109 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_11_0 : rest 109 11 0 = true := vizMemCalc_run_109_11_0.down
theorem row_109_11 : Rows 109 11 12 := single run_109_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_54_0 : PLift (rest 109 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_54_0 : rest 109 54 0 = true := vizMemCalc_run_109_54_0.down
theorem row_109_54 : Rows 109 54 55 := single run_109_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_16_0 : PLift (rest 118 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_16_0 : rest 118 16 0 = true := vizMemCalc_run_118_16_0.down
theorem row_118_16 : Rows 118 16 17 := single run_118_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_49_0 : PLift (cut 118 49 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_49_0 : cut 118 49 0 32 = true := vizMemCalc_run_118_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_49_1 : PLift (rest 118 49 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_49_1 : rest 118 49 32 = true := vizMemCalc_run_118_49_1.down
theorem row_118_49 : Rows 118 49 50 := single (bind run_118_49_0 run_118_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_112_0 : PLift (cut 119 112 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_112_0 : cut 119 112 0 9 = true := vizMemCalc_run_119_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_112_1 : PLift (rest 119 112 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_112_1 : rest 119 112 9 = true := vizMemCalc_run_119_112_1.down
theorem row_119_112 : Rows 119 112 113 := single (bind run_119_112_0 run_119_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_129_0 : PLift (cut 119 129 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_129_0 : cut 119 129 0 9 = true := vizMemCalc_run_119_129_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_129_1 : PLift (rest 119 129 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_129_1 : rest 119 129 9 = true := vizMemCalc_run_119_129_1.down
theorem row_119_129 : Rows 119 129 130 := single (bind run_119_129_0 run_119_129_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_19_0 : PLift (rest 122 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_19_0 : rest 122 19 0 = true := vizMemCalc_run_122_19_0.down
theorem row_122_19 : Rows 122 19 20 := single run_122_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_54_0 : PLift (cut 122 54 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_54_0 : cut 122 54 0 11 = true := vizMemCalc_run_122_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_54_1 : PLift (cut 122 54 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_54_1 : cut 122 54 11 8 = true := vizMemCalc_run_122_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_54_2 : PLift (cut 122 54 19 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_54_2 : cut 122 54 19 13 = true := vizMemCalc_run_122_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_54_3 : PLift (rest 122 54 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_54_3 : rest 122 54 32 = true := vizMemCalc_run_122_54_3.down
theorem row_122_54 : Rows 122 54 55 := single (bind run_122_54_0 (bind run_122_54_1 (bind run_122_54_2 run_122_54_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_64_0 : PLift (cut 124 64 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_64_0 : cut 124 64 0 11 = true := vizMemCalc_run_124_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_64_1 : PLift (rest 124 64 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_64_1 : rest 124 64 11 = true := vizMemCalc_run_124_64_1.down
theorem row_124_64 : Rows 124 64 65 := single (bind run_124_64_0 run_124_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_39_0 : PLift (rest 125 39 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_39_0 : rest 125 39 0 = true := vizMemCalc_run_125_39_0.down
theorem row_125_39 : Rows 125 39 40 := single run_125_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_61_0 : PLift (rest 125 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_61_0 : rest 125 61 0 = true := vizMemCalc_run_125_61_0.down
theorem row_125_61 : Rows 125 61 62 := single run_125_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_91_0 : PLift (cut 125 91 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_91_0 : cut 125 91 0 7 = true := vizMemCalc_run_125_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_91_1 : PLift (rest 125 91 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_91_1 : rest 125 91 7 = true := vizMemCalc_run_125_91_1.down
theorem row_125_91 : Rows 125 91 92 := single (bind run_125_91_0 run_125_91_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_75_0 : PLift (cut 127 75 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_75_0 : cut 127 75 0 6 = true := vizMemCalc_run_127_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_75_1 : PLift (rest 127 75 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_75_1 : rest 127 75 6 = true := vizMemCalc_run_127_75_1.down
theorem row_127_75 : Rows 127 75 76 := single (bind run_127_75_0 run_127_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_77_0 : PLift (rest 127 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_77_0 : rest 127 77 0 = true := vizMemCalc_run_127_77_0.down
theorem row_127_77 : Rows 127 77 78 := single run_127_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_2_0 : PLift (rest 129 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_2_0 : rest 129 2 0 = true := vizMemCalc_run_129_2_0.down
theorem row_129_2 : Rows 129 2 3 := single run_129_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_33_0 : PLift (cut 129 33 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_33_0 : cut 129 33 0 26 = true := vizMemCalc_run_129_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_33_1 : PLift (rest 129 33 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_33_1 : rest 129 33 26 = true := vizMemCalc_run_129_33_1.down
theorem row_129_33 : Rows 129 33 34 := single (bind run_129_33_0 run_129_33_1)


end KTen.SupportBatch
