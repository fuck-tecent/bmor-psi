import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_8_0 : PLift (many 8 0 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_8_0 : many 8 0 8 = true := vizMemCalc_run_8_0.down
theorem row_8_0 : Rows 8 0 8 := block run_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_7_0 : PLift (rest 14 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_14_7_0 : rest 14 7 0 = true := vizMemCalc_run_14_7_0.down
theorem row_14_7 : Rows 14 7 8 := single run_14_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_32_0 : PLift (cut 23 32 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_32_0 : cut 23 32 0 18 = true := vizMemCalc_run_23_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_32_1 : PLift (rest 23 32 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_32_1 : rest 23 32 18 = true := vizMemCalc_run_23_32_1.down
theorem row_23_32 : Rows 23 32 33 := single (bind run_23_32_0 run_23_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_6_0 : PLift (rest 24 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_24_6_0 : rest 24 6 0 = true := vizMemCalc_run_24_6_0.down
theorem row_24_6 : Rows 24 6 7 := single run_24_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_31 : PLift (many 27 31 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_31 : many 27 31 2 = true := vizMemCalc_run_27_31.down
theorem row_27_31 : Rows 27 31 33 := block run_27_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_4 : PLift (many 28 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_28_4 : many 28 4 2 = true := vizMemCalc_run_28_4.down
theorem row_28_4 : Rows 28 4 6 := block run_28_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_6_0 : PLift (rest 31 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_31_6_0 : rest 31 6 0 = true := vizMemCalc_run_31_6_0.down
theorem row_31_6 : Rows 31 6 7 := single run_31_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_20_0 : PLift (rest 46 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_20_0 : rest 46 20 0 = true := vizMemCalc_run_46_20_0.down
theorem row_46_20 : Rows 46 20 21 := single run_46_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_76_0 : PLift (cut 48 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_76_0 : cut 48 76 0 9 = true := vizMemCalc_run_48_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_76_1 : PLift (cut 48 76 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_76_1 : cut 48 76 9 5 = true := vizMemCalc_run_48_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_76_2 : PLift (rest 48 76 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_76_2 : rest 48 76 14 = true := vizMemCalc_run_48_76_2.down
theorem row_48_76 : Rows 48 76 77 := single (bind run_48_76_0 (bind run_48_76_1 run_48_76_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_77_0 : PLift (cut 48 77 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_77_0 : cut 48 77 0 9 = true := vizMemCalc_run_48_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_77_1 : PLift (cut 48 77 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_77_1 : cut 48 77 9 7 = true := vizMemCalc_run_48_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_77_2 : PLift (cut 48 77 16 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_77_2 : cut 48 77 16 2 = true := vizMemCalc_run_48_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_77_3 : PLift (cut 48 77 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_77_3 : cut 48 77 18 1 = true := vizMemCalc_run_48_77_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_77_4 : PLift (rest 48 77 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_77_4 : rest 48 77 19 = true := vizMemCalc_run_48_77_4.down
theorem row_48_77 : Rows 48 77 78 := single (bind run_48_77_0 (bind run_48_77_1 (bind run_48_77_2 (bind run_48_77_3 run_48_77_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_119_0 : PLift (rest 49 119 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_119_0 : rest 49 119 0 = true := vizMemCalc_run_49_119_0.down
theorem row_49_119 : Rows 49 119 120 := single run_49_119_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_40_0 : PLift (cut 50 40 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_40_0 : cut 50 40 0 26 = true := vizMemCalc_run_50_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_40_1 : PLift (rest 50 40 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_40_1 : rest 50 40 26 = true := vizMemCalc_run_50_40_1.down
theorem row_50_40 : Rows 50 40 41 := single (bind run_50_40_0 run_50_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_32_0 : PLift (cut 52 32 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_32_0 : cut 52 32 0 30 = true := vizMemCalc_run_52_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_32_1 : PLift (rest 52 32 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_32_1 : rest 52 32 30 = true := vizMemCalc_run_52_32_1.down
theorem row_52_32 : Rows 52 32 33 := single (bind run_52_32_0 run_52_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_77_0 : PLift (cut 54 77 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_77_0 : cut 54 77 0 20 = true := vizMemCalc_run_54_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_77_1 : PLift (rest 54 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_77_1 : rest 54 77 20 = true := vizMemCalc_run_54_77_1.down
theorem row_54_77 : Rows 54 77 78 := single (bind run_54_77_0 run_54_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_82 : PLift (many 54 82 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_82 : many 54 82 2 = true := vizMemCalc_run_54_82.down
theorem row_54_82 : Rows 54 82 84 := block run_54_82

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_88_0 : PLift (rest 55 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_88_0 : rest 55 88 0 = true := vizMemCalc_run_55_88_0.down
theorem row_55_88 : Rows 55 88 89 := single run_55_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_9_0 : PLift (rest 58 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_9_0 : rest 58 9 0 = true := vizMemCalc_run_58_9_0.down
theorem row_58_9 : Rows 58 9 10 := single run_58_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_0 : PLift (cut 58 58 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_58_0 : cut 58 58 0 10 = true := vizMemCalc_run_58_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_1 : PLift (cut 58 58 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_58_1 : cut 58 58 10 5 = true := vizMemCalc_run_58_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_2 : PLift (cut 58 58 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_58_2 : cut 58 58 15 4 = true := vizMemCalc_run_58_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_3 : PLift (cut 58 58 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_58_3 : cut 58 58 19 3 = true := vizMemCalc_run_58_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_4 : PLift (cut 58 58 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_58_4 : cut 58 58 22 11 = true := vizMemCalc_run_58_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_58_5 : PLift (rest 58 58 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_58_5 : rest 58 58 33 = true := vizMemCalc_run_58_58_5.down
theorem row_58_58 : Rows 58 58 59 := single (bind run_58_58_0 (bind run_58_58_1 (bind run_58_58_2 (bind run_58_58_3 (bind run_58_58_4 run_58_58_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_116_0 : PLift (cut 58 116 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_116_0 : cut 58 116 0 11 = true := vizMemCalc_run_58_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_116_1 : PLift (rest 58 116 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_116_1 : rest 58 116 11 = true := vizMemCalc_run_58_116_1.down
theorem row_58_116 : Rows 58 116 117 := single (bind run_58_116_0 run_58_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_37_0 : PLift (cut 59 37 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_37_0 : cut 59 37 0 28 = true := vizMemCalc_run_59_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_37_1 : PLift (rest 59 37 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_37_1 : rest 59 37 28 = true := vizMemCalc_run_59_37_1.down
theorem row_59_37 : Rows 59 37 38 := single (bind run_59_37_0 run_59_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_14_0 : PLift (rest 62 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_14_0 : rest 62 14 0 = true := vizMemCalc_run_62_14_0.down
theorem row_62_14 : Rows 62 14 15 := single run_62_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_35_0 : PLift (rest 63 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_35_0 : rest 63 35 0 = true := vizMemCalc_run_63_35_0.down
theorem row_63_35 : Rows 63 35 36 := single run_63_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_3_0 : PLift (rest 67 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_3_0 : rest 67 3 0 = true := vizMemCalc_run_67_3_0.down
theorem row_67_3 : Rows 67 3 4 := single run_67_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_1 : PLift (many 68 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_1 : many 68 1 2 = true := vizMemCalc_run_68_1.down
theorem row_68_1 : Rows 68 1 3 := block run_68_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_58_0 : PLift (cut 69 58 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_58_0 : cut 69 58 0 28 = true := vizMemCalc_run_69_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_58_1 : PLift (rest 69 58 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_58_1 : rest 69 58 28 = true := vizMemCalc_run_69_58_1.down
theorem row_69_58 : Rows 69 58 59 := single (bind run_69_58_0 run_69_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_101 : PLift (many 69 101 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_101 : many 69 101 2 = true := vizMemCalc_run_69_101.down
theorem row_69_101 : Rows 69 101 103 := block run_69_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_64_0 : PLift (rest 72 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_64_0 : rest 72 64 0 = true := vizMemCalc_run_72_64_0.down
theorem row_72_64 : Rows 72 64 65 := single run_72_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_0 : PLift (cut 72 82 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_0 : cut 72 82 0 4 = true := vizMemCalc_run_72_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_1 : PLift (cut 72 82 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_1 : cut 72 82 4 3 = true := vizMemCalc_run_72_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_2 : PLift (cut 72 82 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_2 : cut 72 82 7 3 = true := vizMemCalc_run_72_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_3 : PLift (cut 72 82 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_3 : cut 72 82 10 2 = true := vizMemCalc_run_72_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_4 : PLift (cut 72 82 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_4 : cut 72 82 12 6 = true := vizMemCalc_run_72_82_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_5 : PLift (cut 72 82 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_82_5 : cut 72 82 18 4 = true := vizMemCalc_run_72_82_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_82_6 : PLift (rest 72 82 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_82_6 : rest 72 82 22 = true := vizMemCalc_run_72_82_6.down
theorem row_72_82 : Rows 72 82 83 := single (bind run_72_82_0 (bind run_72_82_1 (bind run_72_82_2 (bind run_72_82_3 (bind run_72_82_4 (bind run_72_82_5 run_72_82_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_17_0 : PLift (cut 73 17 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_17_0 : cut 73 17 0 26 = true := vizMemCalc_run_73_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_17_1 : PLift (rest 73 17 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_17_1 : rest 73 17 26 = true := vizMemCalc_run_73_17_1.down
theorem row_73_17 : Rows 73 17 18 := single (bind run_73_17_0 run_73_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_90 : PLift (many 75 90 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_90 : many 75 90 4 = true := vizMemCalc_run_75_90.down
theorem row_75_90 : Rows 75 90 94 := block run_75_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_117_0 : PLift (rest 76 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_117_0 : rest 76 117 0 = true := vizMemCalc_run_76_117_0.down
theorem row_76_117 : Rows 76 117 118 := single run_76_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_3 : PLift (many 79 3 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_3 : many 79 3 3 = true := vizMemCalc_run_79_3.down
theorem row_79_3 : Rows 79 3 6 := block run_79_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_22_0 : PLift (cut 79 22 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_22_0 : cut 79 22 0 9 = true := vizMemCalc_run_79_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_22_1 : PLift (rest 79 22 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_22_1 : rest 79 22 9 = true := vizMemCalc_run_79_22_1.down
theorem row_79_22 : Rows 79 22 23 := single (bind run_79_22_0 run_79_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_54_0 : PLift (cut 80 54 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_54_0 : cut 80 54 0 17 = true := vizMemCalc_run_80_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_54_1 : PLift (cut 80 54 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_54_1 : cut 80 54 17 13 = true := vizMemCalc_run_80_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_54_2 : PLift (rest 80 54 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_54_2 : rest 80 54 30 = true := vizMemCalc_run_80_54_2.down
theorem row_80_54 : Rows 80 54 55 := single (bind run_80_54_0 (bind run_80_54_1 run_80_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_91_0 : PLift (cut 80 91 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_91_0 : cut 80 91 0 6 = true := vizMemCalc_run_80_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_91_1 : PLift (rest 80 91 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_91_1 : rest 80 91 6 = true := vizMemCalc_run_80_91_1.down
theorem row_80_91 : Rows 80 91 92 := single (bind run_80_91_0 run_80_91_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_80_0 : PLift (cut 81 80 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_80_0 : cut 81 80 0 2 = true := vizMemCalc_run_81_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_80_1 : PLift (cut 81 80 2 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_80_1 : cut 81 80 2 5 = true := vizMemCalc_run_81_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_80_2 : PLift (rest 81 80 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_80_2 : rest 81 80 7 = true := vizMemCalc_run_81_80_2.down
theorem row_81_80 : Rows 81 80 81 := single (bind run_81_80_0 (bind run_81_80_1 run_81_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_29_0 : PLift (cut 82 29 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_29_0 : cut 82 29 0 27 = true := vizMemCalc_run_82_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_29_1 : PLift (cut 82 29 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_29_1 : cut 82 29 27 13 = true := vizMemCalc_run_82_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_29_2 : PLift (rest 82 29 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_29_2 : rest 82 29 40 = true := vizMemCalc_run_82_29_2.down
theorem row_82_29 : Rows 82 29 30 := single (bind run_82_29_0 (bind run_82_29_1 run_82_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_33_0 : PLift (cut 82 33 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_33_0 : cut 82 33 0 9 = true := vizMemCalc_run_82_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_33_1 : PLift (cut 82 33 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_33_1 : cut 82 33 9 12 = true := vizMemCalc_run_82_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_33_2 : PLift (cut 82 33 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_33_2 : cut 82 33 21 9 = true := vizMemCalc_run_82_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_33_3 : PLift (cut 82 33 30 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_33_3 : cut 82 33 30 7 = true := vizMemCalc_run_82_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_33_4 : PLift (rest 82 33 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_33_4 : rest 82 33 37 = true := vizMemCalc_run_82_33_4.down
theorem row_82_33 : Rows 82 33 34 := single (bind run_82_33_0 (bind run_82_33_1 (bind run_82_33_2 (bind run_82_33_3 run_82_33_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_0 : PLift (cut 82 35 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_0 : cut 82 35 0 13 = true := vizMemCalc_run_82_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_1 : PLift (cut 82 35 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_1 : cut 82 35 13 7 = true := vizMemCalc_run_82_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_2 : PLift (cut 82 35 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_2 : cut 82 35 20 2 = true := vizMemCalc_run_82_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_3 : PLift (cut 82 35 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_3 : cut 82 35 22 1 = true := vizMemCalc_run_82_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_4 : PLift (cut 82 35 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_4 : cut 82 35 23 6 = true := vizMemCalc_run_82_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_5 : PLift (cut 82 35 29 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_5 : cut 82 35 29 7 = true := vizMemCalc_run_82_35_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_6 : PLift (cut 82 35 36 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_35_6 : cut 82 35 36 2 = true := vizMemCalc_run_82_35_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_35_7 : PLift (rest 82 35 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_35_7 : rest 82 35 38 = true := vizMemCalc_run_82_35_7.down
theorem row_82_35 : Rows 82 35 36 := single (bind run_82_35_0 (bind run_82_35_1 (bind run_82_35_2 (bind run_82_35_3 (bind run_82_35_4 (bind run_82_35_5 (bind run_82_35_6 run_82_35_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_45_0 : PLift (cut 82 45 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_45_0 : cut 82 45 0 38 = true := vizMemCalc_run_82_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_45_1 : PLift (rest 82 45 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_45_1 : rest 82 45 38 = true := vizMemCalc_run_82_45_1.down
theorem row_82_45 : Rows 82 45 46 := single (bind run_82_45_0 run_82_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_80_0 : PLift (cut 82 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_80_0 : cut 82 80 0 11 = true := vizMemCalc_run_82_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_80_1 : PLift (cut 82 80 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_80_1 : cut 82 80 11 11 = true := vizMemCalc_run_82_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_80_2 : PLift (rest 82 80 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_80_2 : rest 82 80 22 = true := vizMemCalc_run_82_80_2.down
theorem row_82_80 : Rows 82 80 81 := single (bind run_82_80_0 (bind run_82_80_1 run_82_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_85_0 : PLift (cut 82 85 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_85_0 : cut 82 85 0 10 = true := vizMemCalc_run_82_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_85_1 : PLift (cut 82 85 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_85_1 : cut 82 85 10 7 = true := vizMemCalc_run_82_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_85_2 : PLift (cut 82 85 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_85_2 : cut 82 85 17 9 = true := vizMemCalc_run_82_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_85_3 : PLift (rest 82 85 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_85_3 : rest 82 85 26 = true := vizMemCalc_run_82_85_3.down
theorem row_82_85 : Rows 82 85 86 := single (bind run_82_85_0 (bind run_82_85_1 (bind run_82_85_2 run_82_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_4_0 : PLift (cut 84 4 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_4_0 : cut 84 4 0 5 = true := vizMemCalc_run_84_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_4_1 : PLift (cut 84 4 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_4_1 : cut 84 4 5 2 = true := vizMemCalc_run_84_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_4_2 : PLift (cut 84 4 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_4_2 : cut 84 4 7 11 = true := vizMemCalc_run_84_4_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_4_3 : PLift (rest 84 4 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_4_3 : rest 84 4 18 = true := vizMemCalc_run_84_4_3.down
theorem row_84_4 : Rows 84 4 5 := single (bind run_84_4_0 (bind run_84_4_1 (bind run_84_4_2 run_84_4_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_1 : PLift (many 86 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_1 : many 86 1 2 = true := vizMemCalc_run_86_1.down
theorem row_86_1 : Rows 86 1 3 := block run_86_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_59_0 : PLift (cut 86 59 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_59_0 : cut 86 59 0 3 = true := vizMemCalc_run_86_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_59_1 : PLift (rest 86 59 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_59_1 : rest 86 59 3 = true := vizMemCalc_run_86_59_1.down
theorem row_86_59 : Rows 86 59 60 := single (bind run_86_59_0 run_86_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_80_0 : PLift (cut 86 80 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_80_0 : cut 86 80 0 3 = true := vizMemCalc_run_86_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_80_1 : PLift (rest 86 80 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_80_1 : rest 86 80 3 = true := vizMemCalc_run_86_80_1.down
theorem row_86_80 : Rows 86 80 81 := single (bind run_86_80_0 run_86_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_28_0 : PLift (cut 87 28 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_28_0 : cut 87 28 0 15 = true := vizMemCalc_run_87_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_28_1 : PLift (cut 87 28 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_28_1 : cut 87 28 15 6 = true := vizMemCalc_run_87_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_28_2 : PLift (cut 87 28 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_28_2 : cut 87 28 21 9 = true := vizMemCalc_run_87_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_28_3 : PLift (rest 87 28 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_28_3 : rest 87 28 30 = true := vizMemCalc_run_87_28_3.down
theorem row_87_28 : Rows 87 28 29 := single (bind run_87_28_0 (bind run_87_28_1 (bind run_87_28_2 run_87_28_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_92_0 : PLift (cut 87 92 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_92_0 : cut 87 92 0 6 = true := vizMemCalc_run_87_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_92_1 : PLift (rest 87 92 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_92_1 : rest 87 92 6 = true := vizMemCalc_run_87_92_1.down
theorem row_87_92 : Rows 87 92 93 := single (bind run_87_92_0 run_87_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_86_0 : PLift (cut 88 86 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_86_0 : cut 88 86 0 12 = true := vizMemCalc_run_88_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_86_1 : PLift (cut 88 86 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_86_1 : cut 88 86 12 14 = true := vizMemCalc_run_88_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_86_2 : PLift (rest 88 86 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_86_2 : rest 88 86 26 = true := vizMemCalc_run_88_86_2.down
theorem row_88_86 : Rows 88 86 87 := single (bind run_88_86_0 (bind run_88_86_1 run_88_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_53_0 : PLift (cut 89 53 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_53_0 : cut 89 53 0 26 = true := vizMemCalc_run_89_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_53_1 : PLift (rest 89 53 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_53_1 : rest 89 53 26 = true := vizMemCalc_run_89_53_1.down
theorem row_89_53 : Rows 89 53 54 := single (bind run_89_53_0 run_89_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_27_0 : PLift (cut 90 27 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_27_0 : cut 90 27 0 15 = true := vizMemCalc_run_90_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_27_1 : PLift (cut 90 27 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_27_1 : cut 90 27 15 9 = true := vizMemCalc_run_90_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_27_2 : PLift (cut 90 27 24 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_27_2 : cut 90 27 24 10 = true := vizMemCalc_run_90_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_27_3 : PLift (cut 90 27 34 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_27_3 : cut 90 27 34 8 = true := vizMemCalc_run_90_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_27_4 : PLift (rest 90 27 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_27_4 : rest 90 27 42 = true := vizMemCalc_run_90_27_4.down
theorem row_90_27 : Rows 90 27 28 := single (bind run_90_27_0 (bind run_90_27_1 (bind run_90_27_2 (bind run_90_27_3 run_90_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_5 : PLift (many 93 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_93_5 : many 93 5 2 = true := vizMemCalc_run_93_5.down
theorem row_93_5 : Rows 93 5 7 := block run_93_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_78_0 : PLift (cut 98 78 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_78_0 : cut 98 78 0 6 = true := vizMemCalc_run_98_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_78_1 : PLift (cut 98 78 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_78_1 : cut 98 78 6 7 = true := vizMemCalc_run_98_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_78_2 : PLift (rest 98 78 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_78_2 : rest 98 78 13 = true := vizMemCalc_run_98_78_2.down
theorem row_98_78 : Rows 98 78 79 := single (bind run_98_78_0 (bind run_98_78_1 run_98_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_21_0 : PLift (cut 100 21 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_21_0 : cut 100 21 0 5 = true := vizMemCalc_run_100_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_21_1 : PLift (cut 100 21 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_21_1 : cut 100 21 5 1 = true := vizMemCalc_run_100_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_21_2 : PLift (rest 100 21 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_21_2 : rest 100 21 6 = true := vizMemCalc_run_100_21_2.down
theorem row_100_21 : Rows 100 21 22 := single (bind run_100_21_0 (bind run_100_21_1 run_100_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_18_0 : PLift (cut 102 18 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_18_0 : cut 102 18 0 15 = true := vizMemCalc_run_102_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_18_1 : PLift (cut 102 18 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_18_1 : cut 102 18 15 6 = true := vizMemCalc_run_102_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_18_2 : PLift (rest 102 18 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_18_2 : rest 102 18 21 = true := vizMemCalc_run_102_18_2.down
theorem row_102_18 : Rows 102 18 19 := single (bind run_102_18_0 (bind run_102_18_1 run_102_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_83_0 : PLift (cut 102 83 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_83_0 : cut 102 83 0 9 = true := vizMemCalc_run_102_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_83_1 : PLift (cut 102 83 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_83_1 : cut 102 83 9 9 = true := vizMemCalc_run_102_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_83_2 : PLift (rest 102 83 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_83_2 : rest 102 83 18 = true := vizMemCalc_run_102_83_2.down
theorem row_102_83 : Rows 102 83 84 := single (bind run_102_83_0 (bind run_102_83_1 run_102_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_57_0 : PLift (rest 103 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_57_0 : rest 103 57 0 = true := vizMemCalc_run_103_57_0.down
theorem row_103_57 : Rows 103 57 58 := single run_103_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_21_0 : PLift (cut 104 21 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_21_0 : cut 104 21 0 7 = true := vizMemCalc_run_104_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_21_1 : PLift (rest 104 21 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_21_1 : rest 104 21 7 = true := vizMemCalc_run_104_21_1.down
theorem row_104_21 : Rows 104 21 22 := single (bind run_104_21_0 run_104_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_0_0 : PLift (rest 109 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_0_0 : rest 109 0 0 = true := vizMemCalc_run_109_0_0.down
theorem row_109_0 : Rows 109 0 1 := single run_109_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_18_0 : PLift (rest 109 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_18_0 : rest 109 18 0 = true := vizMemCalc_run_109_18_0.down
theorem row_109_18 : Rows 109 18 19 := single run_109_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_75 : PLift (many 109 75 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_75 : many 109 75 5 = true := vizMemCalc_run_109_75.down
theorem row_109_75 : Rows 109 75 80 := block run_109_75

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_11_0 : PLift (rest 115 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_115_11_0 : rest 115 11 0 = true := vizMemCalc_run_115_11_0.down
theorem row_115_11 : Rows 115 11 12 := single run_115_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_18_0 : PLift (cut 115 18 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_115_18_0 : cut 115 18 0 3 = true := vizMemCalc_run_115_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_18_1 : PLift (rest 115 18 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_115_18_1 : rest 115 18 3 = true := vizMemCalc_run_115_18_1.down
theorem row_115_18 : Rows 115 18 19 := single (bind run_115_18_0 run_115_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_68_0 : PLift (cut 118 68 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_68_0 : cut 118 68 0 3 = true := vizMemCalc_run_118_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_68_1 : PLift (cut 118 68 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_68_1 : cut 118 68 3 6 = true := vizMemCalc_run_118_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_68_2 : PLift (cut 118 68 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_68_2 : cut 118 68 9 3 = true := vizMemCalc_run_118_68_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_68_3 : PLift (rest 118 68 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_68_3 : rest 118 68 12 = true := vizMemCalc_run_118_68_3.down
theorem row_118_68 : Rows 118 68 69 := single (bind run_118_68_0 (bind run_118_68_1 (bind run_118_68_2 run_118_68_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_83_0 : PLift (cut 118 83 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_83_0 : cut 118 83 0 6 = true := vizMemCalc_run_118_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_83_1 : PLift (cut 118 83 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_83_1 : cut 118 83 6 3 = true := vizMemCalc_run_118_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_83_2 : PLift (cut 118 83 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_83_2 : cut 118 83 9 5 = true := vizMemCalc_run_118_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_83_3 : PLift (cut 118 83 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_83_3 : cut 118 83 14 2 = true := vizMemCalc_run_118_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_83_4 : PLift (rest 118 83 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_83_4 : rest 118 83 16 = true := vizMemCalc_run_118_83_4.down
theorem row_118_83 : Rows 118 83 84 := single (bind run_118_83_0 (bind run_118_83_1 (bind run_118_83_2 (bind run_118_83_3 run_118_83_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_95_0 : PLift (rest 118 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_95_0 : rest 118 95 0 = true := vizMemCalc_run_118_95_0.down
theorem row_118_95 : Rows 118 95 96 := single run_118_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_112_0 : PLift (cut 118 112 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_112_0 : cut 118 112 0 10 = true := vizMemCalc_run_118_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_112_1 : PLift (rest 118 112 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_112_1 : rest 118 112 10 = true := vizMemCalc_run_118_112_1.down
theorem row_118_112 : Rows 118 112 113 := single (bind run_118_112_0 run_118_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_98_0 : PLift (cut 119 98 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_98_0 : cut 119 98 0 18 = true := vizMemCalc_run_119_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_98_1 : PLift (cut 119 98 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_98_1 : cut 119 98 18 5 = true := vizMemCalc_run_119_98_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_98_2 : PLift (rest 119 98 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_98_2 : rest 119 98 23 = true := vizMemCalc_run_119_98_2.down
theorem row_119_98 : Rows 119 98 99 := single (bind run_119_98_0 (bind run_119_98_1 run_119_98_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_120_0 : PLift (cut 119 120 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_120_0 : cut 119 120 0 7 = true := vizMemCalc_run_119_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_120_1 : PLift (cut 119 120 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_120_1 : cut 119 120 7 6 = true := vizMemCalc_run_119_120_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_120_2 : PLift (rest 119 120 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_120_2 : rest 119 120 13 = true := vizMemCalc_run_119_120_2.down
theorem row_119_120 : Rows 119 120 121 := single (bind run_119_120_0 (bind run_119_120_1 run_119_120_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_128_0 : PLift (cut 119 128 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_128_0 : cut 119 128 0 9 = true := vizMemCalc_run_119_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_128_1 : PLift (cut 119 128 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_128_1 : cut 119 128 9 1 = true := vizMemCalc_run_119_128_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_128_2 : PLift (cut 119 128 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_128_2 : cut 119 128 10 2 = true := vizMemCalc_run_119_128_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_128_3 : PLift (rest 119 128 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_128_3 : rest 119 128 12 = true := vizMemCalc_run_119_128_3.down
theorem row_119_128 : Rows 119 128 129 := single (bind run_119_128_0 (bind run_119_128_1 (bind run_119_128_2 run_119_128_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_6_0 : PLift (cut 120 6 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_120_6_0 : cut 120 6 0 3 = true := vizMemCalc_run_120_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_6_1 : PLift (rest 120 6 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_120_6_1 : rest 120 6 3 = true := vizMemCalc_run_120_6_1.down
theorem row_120_6 : Rows 120 6 7 := single (bind run_120_6_0 run_120_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_26_0 : PLift (cut 122 26 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_26_0 : cut 122 26 0 10 = true := vizMemCalc_run_122_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_26_1 : PLift (cut 122 26 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_26_1 : cut 122 26 10 7 = true := vizMemCalc_run_122_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_26_2 : PLift (cut 122 26 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_26_2 : cut 122 26 17 1 = true := vizMemCalc_run_122_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_26_3 : PLift (rest 122 26 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_26_3 : rest 122 26 18 = true := vizMemCalc_run_122_26_3.down
theorem row_122_26 : Rows 122 26 27 := single (bind run_122_26_0 (bind run_122_26_1 (bind run_122_26_2 run_122_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_18_0 : PLift (rest 124 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_18_0 : rest 124 18 0 = true := vizMemCalc_run_124_18_0.down
theorem row_124_18 : Rows 124 18 19 := single run_124_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_70_0 : PLift (cut 125 70 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_70_0 : cut 125 70 0 4 = true := vizMemCalc_run_125_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_70_1 : PLift (cut 125 70 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_70_1 : cut 125 70 4 3 = true := vizMemCalc_run_125_70_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_70_2 : PLift (cut 125 70 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_70_2 : cut 125 70 7 3 = true := vizMemCalc_run_125_70_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_70_3 : PLift (rest 125 70 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_70_3 : rest 125 70 10 = true := vizMemCalc_run_125_70_3.down
theorem row_125_70 : Rows 125 70 71 := single (bind run_125_70_0 (bind run_125_70_1 (bind run_125_70_2 run_125_70_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_96_0 : PLift (cut 127 96 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_96_0 : cut 127 96 0 6 = true := vizMemCalc_run_127_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_96_1 : PLift (rest 127 96 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_96_1 : rest 127 96 6 = true := vizMemCalc_run_127_96_1.down
theorem row_127_96 : Rows 127 96 97 := single (bind run_127_96_0 run_127_96_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_102_0 : PLift (rest 129 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_102_0 : rest 129 102 0 = true := vizMemCalc_run_129_102_0.down
theorem row_129_102 : Rows 129 102 103 := single run_129_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_103_0 : PLift (rest 129 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_103_0 : rest 129 103 0 = true := vizMemCalc_run_129_103_0.down
theorem row_129_103 : Rows 129 103 104 := single run_129_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_6_0 : PLift (cut 130 6 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_6_0 : cut 130 6 0 4 = true := vizMemCalc_run_130_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_6_1 : PLift (cut 130 6 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_6_1 : cut 130 6 4 2 = true := vizMemCalc_run_130_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_6_2 : PLift (rest 130 6 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_6_2 : rest 130 6 6 = true := vizMemCalc_run_130_6_2.down
theorem row_130_6 : Rows 130 6 7 := single (bind run_130_6_0 (bind run_130_6_1 run_130_6_2))


end KTen.SupportBatch
