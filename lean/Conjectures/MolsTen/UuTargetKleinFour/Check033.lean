import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_3_0 : PLift (cut 6 3 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_3_0 : cut 6 3 0 5 = true := vizMemCalc_run_6_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_3_1 : PLift (rest 6 3 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_3_1 : rest 6 3 5 = true := vizMemCalc_run_6_3_1.down
theorem row_6_3 : Rows 6 3 4 := single (bind run_6_3_0 run_6_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_10_0 : PLift (cut 19 10 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_10_0 : cut 19 10 0 11 = true := vizMemCalc_run_19_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_10_1 : PLift (rest 19 10 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_10_1 : rest 19 10 11 = true := vizMemCalc_run_19_10_1.down
theorem row_19_10 : Rows 19 10 11 := single (bind run_19_10_0 run_19_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_0 : PLift (many 24 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_24_0 : many 24 0 4 = true := vizMemCalc_run_24_0.down
theorem row_24_0 : Rows 24 0 4 := block run_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_17_0 : PLift (cut 26 17 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_17_0 : cut 26 17 0 34 = true := vizMemCalc_run_26_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_17_1 : PLift (rest 26 17 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_17_1 : rest 26 17 34 = true := vizMemCalc_run_26_17_1.down
theorem row_26_17 : Rows 26 17 18 := single (bind run_26_17_0 run_26_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_26 : PLift (many 37 26 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_26 : many 37 26 3 = true := vizMemCalc_run_37_26.down
theorem row_37_26 : Rows 37 26 29 := block run_37_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_34_0 : PLift (rest 37 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_34_0 : rest 37 34 0 = true := vizMemCalc_run_37_34_0.down
theorem row_37_34 : Rows 37 34 35 := single run_37_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_6 : PLift (many 41 6 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_6 : many 41 6 3 = true := vizMemCalc_run_41_6.down
theorem row_41_6 : Rows 41 6 9 := block run_41_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_2_0 : PLift (rest 45 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_2_0 : rest 45 2 0 = true := vizMemCalc_run_45_2_0.down
theorem row_45_2 : Rows 45 2 3 := single run_45_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_61_0 : PLift (rest 46 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_61_0 : rest 46 61 0 = true := vizMemCalc_run_46_61_0.down
theorem row_46_61 : Rows 46 61 62 := single run_46_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_83_0 : PLift (rest 48 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_83_0 : rest 48 83 0 = true := vizMemCalc_run_48_83_0.down
theorem row_48_83 : Rows 48 83 84 := single run_48_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_24_0 : PLift (cut 50 24 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_24_0 : cut 50 24 0 17 = true := vizMemCalc_run_50_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_24_1 : PLift (cut 50 24 17 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_24_1 : cut 50 24 17 16 = true := vizMemCalc_run_50_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_24_2 : PLift (cut 50 24 33 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_24_2 : cut 50 24 33 7 = true := vizMemCalc_run_50_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_24_3 : PLift (rest 50 24 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_24_3 : rest 50 24 40 = true := vizMemCalc_run_50_24_3.down
theorem row_50_24 : Rows 50 24 25 := single (bind run_50_24_0 (bind run_50_24_1 (bind run_50_24_2 run_50_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_69_0 : PLift (cut 50 69 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_69_0 : cut 50 69 0 15 = true := vizMemCalc_run_50_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_69_1 : PLift (rest 50 69 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_69_1 : rest 50 69 15 = true := vizMemCalc_run_50_69_1.down
theorem row_50_69 : Rows 50 69 70 := single (bind run_50_69_0 run_50_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_26_0 : PLift (rest 51 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_26_0 : rest 51 26 0 = true := vizMemCalc_run_51_26_0.down
theorem row_51_26 : Rows 51 26 27 := single run_51_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_65_0 : PLift (rest 51 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_65_0 : rest 51 65 0 = true := vizMemCalc_run_51_65_0.down
theorem row_51_65 : Rows 51 65 66 := single run_51_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_77_0 : PLift (cut 52 77 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_77_0 : cut 52 77 0 21 = true := vizMemCalc_run_52_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_77_1 : PLift (cut 52 77 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_77_1 : cut 52 77 21 7 = true := vizMemCalc_run_52_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_77_2 : PLift (rest 52 77 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_77_2 : rest 52 77 28 = true := vizMemCalc_run_52_77_2.down
theorem row_52_77 : Rows 52 77 78 := single (bind run_52_77_0 (bind run_52_77_1 run_52_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_128_0 : PLift (cut 52 128 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_128_0 : cut 52 128 0 9 = true := vizMemCalc_run_52_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_128_1 : PLift (cut 52 128 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_128_1 : cut 52 128 9 3 = true := vizMemCalc_run_52_128_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_128_2 : PLift (rest 52 128 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_128_2 : rest 52 128 12 = true := vizMemCalc_run_52_128_2.down
theorem row_52_128 : Rows 52 128 129 := single (bind run_52_128_0 (bind run_52_128_1 run_52_128_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_51_0 : PLift (cut 54 51 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_51_0 : cut 54 51 0 15 = true := vizMemCalc_run_54_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_51_1 : PLift (cut 54 51 15 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_51_1 : cut 54 51 15 3 = true := vizMemCalc_run_54_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_51_2 : PLift (cut 54 51 18 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_51_2 : cut 54 51 18 14 = true := vizMemCalc_run_54_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_51_3 : PLift (rest 54 51 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_51_3 : rest 54 51 32 = true := vizMemCalc_run_54_51_3.down
theorem row_54_51 : Rows 54 51 52 := single (bind run_54_51_0 (bind run_54_51_1 (bind run_54_51_2 run_54_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_52_0 : PLift (cut 55 52 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_52_0 : cut 55 52 0 25 = true := vizMemCalc_run_55_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_52_1 : PLift (cut 55 52 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_52_1 : cut 55 52 25 5 = true := vizMemCalc_run_55_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_52_2 : PLift (rest 55 52 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_52_2 : rest 55 52 30 = true := vizMemCalc_run_55_52_2.down
theorem row_55_52 : Rows 55 52 53 := single (bind run_55_52_0 (bind run_55_52_1 run_55_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_75_0 : PLift (rest 55 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_75_0 : rest 55 75 0 = true := vizMemCalc_run_55_75_0.down
theorem row_55_75 : Rows 55 75 76 := single run_55_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_30_0 : PLift (cut 58 30 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_30_0 : cut 58 30 0 14 = true := vizMemCalc_run_58_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_30_1 : PLift (cut 58 30 14 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_30_1 : cut 58 30 14 12 = true := vizMemCalc_run_58_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_30_2 : PLift (cut 58 30 26 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_30_2 : cut 58 30 26 13 = true := vizMemCalc_run_58_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_30_3 : PLift (rest 58 30 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_30_3 : rest 58 30 39 = true := vizMemCalc_run_58_30_3.down
theorem row_58_30 : Rows 58 30 31 := single (bind run_58_30_0 (bind run_58_30_1 (bind run_58_30_2 run_58_30_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_93_0 : PLift (rest 58 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_93_0 : rest 58 93 0 = true := vizMemCalc_run_58_93_0.down
theorem row_58_93 : Rows 58 93 94 := single run_58_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_61_0 : PLift (cut 59 61 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_61_0 : cut 59 61 0 28 = true := vizMemCalc_run_59_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_61_1 : PLift (cut 59 61 28 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_61_1 : cut 59 61 28 16 = true := vizMemCalc_run_59_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_61_2 : PLift (rest 59 61 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_61_2 : rest 59 61 44 = true := vizMemCalc_run_59_61_2.down
theorem row_59_61 : Rows 59 61 62 := single (bind run_59_61_0 (bind run_59_61_1 run_59_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_19_0 : PLift (cut 63 19 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_19_0 : cut 63 19 0 6 = true := vizMemCalc_run_63_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_19_1 : PLift (rest 63 19 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_19_1 : rest 63 19 6 = true := vizMemCalc_run_63_19_1.down
theorem row_63_19 : Rows 63 19 20 := single (bind run_63_19_0 run_63_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_49_0 : PLift (rest 67 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_49_0 : rest 67 49 0 = true := vizMemCalc_run_67_49_0.down
theorem row_67_49 : Rows 67 49 50 := single run_67_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_58_0 : PLift (cut 67 58 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_58_0 : cut 67 58 0 1 = true := vizMemCalc_run_67_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_58_1 : PLift (rest 67 58 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_58_1 : rest 67 58 1 = true := vizMemCalc_run_67_58_1.down
theorem row_67_58 : Rows 67 58 59 := single (bind run_67_58_0 run_67_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_25_0 : PLift (cut 69 25 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_25_0 : cut 69 25 0 28 = true := vizMemCalc_run_69_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_25_1 : PLift (rest 69 25 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_25_1 : rest 69 25 28 = true := vizMemCalc_run_69_25_1.down
theorem row_69_25 : Rows 69 25 26 := single (bind run_69_25_0 run_69_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_72_0 : PLift (rest 70 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_72_0 : rest 70 72 0 = true := vizMemCalc_run_70_72_0.down
theorem row_70_72 : Rows 70 72 73 := single run_70_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_9 : PLift (many 71 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_9 : many 71 9 2 = true := vizMemCalc_run_71_9.down
theorem row_71_9 : Rows 71 9 11 := block run_71_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_24_0 : PLift (cut 71 24 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_24_0 : cut 71 24 0 22 = true := vizMemCalc_run_71_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_24_1 : PLift (rest 71 24 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_24_1 : rest 71 24 22 = true := vizMemCalc_run_71_24_1.down
theorem row_71_24 : Rows 71 24 25 := single (bind run_71_24_0 run_71_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_114_0 : PLift (rest 72 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_114_0 : rest 72 114 0 = true := vizMemCalc_run_72_114_0.down
theorem row_72_114 : Rows 72 114 115 := single run_72_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_125_0 : PLift (cut 72 125 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_125_0 : cut 72 125 0 9 = true := vizMemCalc_run_72_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_125_1 : PLift (rest 72 125 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_125_1 : rest 72 125 9 = true := vizMemCalc_run_72_125_1.down
theorem row_72_125 : Rows 72 125 126 := single (bind run_72_125_0 run_72_125_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_0 : PLift (cut 73 83 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_0 : cut 73 83 0 2 = true := vizMemCalc_run_73_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_1 : PLift (cut 73 83 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_1 : cut 73 83 2 3 = true := vizMemCalc_run_73_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_2 : PLift (cut 73 83 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_2 : cut 73 83 5 2 = true := vizMemCalc_run_73_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_3 : PLift (cut 73 83 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_3 : cut 73 83 7 3 = true := vizMemCalc_run_73_83_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_4 : PLift (cut 73 83 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_4 : cut 73 83 10 3 = true := vizMemCalc_run_73_83_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_5 : PLift (cut 73 83 13 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_5 : cut 73 83 13 3 = true := vizMemCalc_run_73_83_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_6 : PLift (cut 73 83 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_6 : cut 73 83 16 4 = true := vizMemCalc_run_73_83_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_7 : PLift (cut 73 83 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_83_7 : cut 73 83 20 2 = true := vizMemCalc_run_73_83_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_83_8 : PLift (rest 73 83 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_83_8 : rest 73 83 22 = true := vizMemCalc_run_73_83_8.down
theorem row_73_83 : Rows 73 83 84 := single (bind run_73_83_0 (bind run_73_83_1 (bind run_73_83_2 (bind run_73_83_3 (bind run_73_83_4 (bind run_73_83_5 (bind run_73_83_6 (bind run_73_83_7 run_73_83_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_18_0 : PLift (cut 74 18 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_18_0 : cut 74 18 0 25 = true := vizMemCalc_run_74_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_18_1 : PLift (rest 74 18 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_18_1 : rest 74 18 25 = true := vizMemCalc_run_74_18_1.down
theorem row_74_18 : Rows 74 18 19 := single (bind run_74_18_0 run_74_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_0 : PLift (cut 74 48 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_48_0 : cut 74 48 0 10 = true := vizMemCalc_run_74_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_1 : PLift (cut 74 48 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_48_1 : cut 74 48 10 12 = true := vizMemCalc_run_74_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_2 : PLift (cut 74 48 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_48_2 : cut 74 48 22 3 = true := vizMemCalc_run_74_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_3 : PLift (cut 74 48 25 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_48_3 : cut 74 48 25 12 = true := vizMemCalc_run_74_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_4 : PLift (cut 74 48 37 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_48_4 : cut 74 48 37 8 = true := vizMemCalc_run_74_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_48_5 : PLift (rest 74 48 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_48_5 : rest 74 48 45 = true := vizMemCalc_run_74_48_5.down
theorem row_74_48 : Rows 74 48 49 := single (bind run_74_48_0 (bind run_74_48_1 (bind run_74_48_2 (bind run_74_48_3 (bind run_74_48_4 run_74_48_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_96_0 : PLift (cut 74 96 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_96_0 : cut 74 96 0 10 = true := vizMemCalc_run_74_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_96_1 : PLift (cut 74 96 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_96_1 : cut 74 96 10 5 = true := vizMemCalc_run_74_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_96_2 : PLift (cut 74 96 15 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_96_2 : cut 74 96 15 12 = true := vizMemCalc_run_74_96_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_96_3 : PLift (rest 74 96 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_96_3 : rest 74 96 27 = true := vizMemCalc_run_74_96_3.down
theorem row_74_96 : Rows 74 96 97 := single (bind run_74_96_0 (bind run_74_96_1 (bind run_74_96_2 run_74_96_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_14_0 : PLift (rest 75 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_14_0 : rest 75 14 0 = true := vizMemCalc_run_75_14_0.down
theorem row_75_14 : Rows 75 14 15 := single run_75_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_87_0 : PLift (cut 75 87 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_87_0 : cut 75 87 0 7 = true := vizMemCalc_run_75_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_87_1 : PLift (cut 75 87 7 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_87_1 : cut 75 87 7 4 = true := vizMemCalc_run_75_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_87_2 : PLift (cut 75 87 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_87_2 : cut 75 87 11 11 = true := vizMemCalc_run_75_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_87_3 : PLift (cut 75 87 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_87_3 : cut 75 87 22 4 = true := vizMemCalc_run_75_87_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_87_4 : PLift (rest 75 87 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_87_4 : rest 75 87 26 = true := vizMemCalc_run_75_87_4.down
theorem row_75_87 : Rows 75 87 88 := single (bind run_75_87_0 (bind run_75_87_1 (bind run_75_87_2 (bind run_75_87_3 run_75_87_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_108_0 : PLift (cut 76 108 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_108_0 : cut 76 108 0 6 = true := vizMemCalc_run_76_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_108_1 : PLift (rest 76 108 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_108_1 : rest 76 108 6 = true := vizMemCalc_run_76_108_1.down
theorem row_76_108 : Rows 76 108 109 := single (bind run_76_108_0 run_76_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_125_0 : PLift (cut 76 125 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_125_0 : cut 76 125 0 4 = true := vizMemCalc_run_76_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_125_1 : PLift (cut 76 125 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_125_1 : cut 76 125 4 3 = true := vizMemCalc_run_76_125_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_125_2 : PLift (cut 76 125 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_125_2 : cut 76 125 7 2 = true := vizMemCalc_run_76_125_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_125_3 : PLift (rest 76 125 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_125_3 : rest 76 125 9 = true := vizMemCalc_run_76_125_3.down
theorem row_76_125 : Rows 76 125 126 := single (bind run_76_125_0 (bind run_76_125_1 (bind run_76_125_2 run_76_125_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_28_0 : PLift (cut 79 28 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_28_0 : cut 79 28 0 9 = true := vizMemCalc_run_79_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_28_1 : PLift (cut 79 28 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_28_1 : cut 79 28 9 6 = true := vizMemCalc_run_79_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_28_2 : PLift (rest 79 28 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_28_2 : rest 79 28 15 = true := vizMemCalc_run_79_28_2.down
theorem row_79_28 : Rows 79 28 29 := single (bind run_79_28_0 (bind run_79_28_1 run_79_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_73 : PLift (many 79 73 14 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_73 : many 79 73 14 = true := vizMemCalc_run_79_73.down
theorem row_79_73 : Rows 79 73 87 := block run_79_73

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_107_0 : PLift (rest 80 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_107_0 : rest 80 107 0 = true := vizMemCalc_run_80_107_0.down
theorem row_80_107 : Rows 80 107 108 := single run_80_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_66_0 : PLift (rest 81 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_66_0 : rest 81 66 0 = true := vizMemCalc_run_81_66_0.down
theorem row_81_66 : Rows 81 66 67 := single run_81_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_47_0 : PLift (cut 82 47 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_47_0 : cut 82 47 0 15 = true := vizMemCalc_run_82_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_47_1 : PLift (rest 82 47 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_47_1 : rest 82 47 15 = true := vizMemCalc_run_82_47_1.down
theorem row_82_47 : Rows 82 47 48 := single (bind run_82_47_0 run_82_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_63_0 : PLift (cut 82 63 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_63_0 : cut 82 63 0 17 = true := vizMemCalc_run_82_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_63_1 : PLift (rest 82 63 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_63_1 : rest 82 63 17 = true := vizMemCalc_run_82_63_1.down
theorem row_82_63 : Rows 82 63 64 := single (bind run_82_63_0 run_82_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_81_0 : PLift (cut 82 81 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_81_0 : cut 82 81 0 10 = true := vizMemCalc_run_82_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_81_1 : PLift (cut 82 81 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_81_1 : cut 82 81 10 9 = true := vizMemCalc_run_82_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_81_2 : PLift (rest 82 81 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_81_2 : rest 82 81 19 = true := vizMemCalc_run_82_81_2.down
theorem row_82_81 : Rows 82 81 82 := single (bind run_82_81_0 (bind run_82_81_1 run_82_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_108 : PLift (many 84 108 25 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_108 : many 84 108 25 = true := vizMemCalc_run_84_108.down
theorem row_84_108 : Rows 84 108 133 := block run_84_108

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_28_0 : PLift (cut 85 28 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_28_0 : cut 85 28 0 6 = true := vizMemCalc_run_85_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_28_1 : PLift (rest 85 28 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_28_1 : rest 85 28 6 = true := vizMemCalc_run_85_28_1.down
theorem row_85_28 : Rows 85 28 29 := single (bind run_85_28_0 run_85_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_26_0 : PLift (cut 86 26 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_26_0 : cut 86 26 0 21 = true := vizMemCalc_run_86_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_26_1 : PLift (rest 86 26 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_26_1 : rest 86 26 21 = true := vizMemCalc_run_86_26_1.down
theorem row_86_26 : Rows 86 26 27 := single (bind run_86_26_0 run_86_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_42_0 : PLift (cut 86 42 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_42_0 : cut 86 42 0 23 = true := vizMemCalc_run_86_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_42_1 : PLift (rest 86 42 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_42_1 : rest 86 42 23 = true := vizMemCalc_run_86_42_1.down
theorem row_86_42 : Rows 86 42 43 := single (bind run_86_42_0 run_86_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_48 : PLift (many 86 48 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_48 : many 86 48 2 = true := vizMemCalc_run_86_48.down
theorem row_86_48 : Rows 86 48 50 := block run_86_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_65_0 : PLift (cut 86 65 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_65_0 : cut 86 65 0 1 = true := vizMemCalc_run_86_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_65_1 : PLift (cut 86 65 1 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_65_1 : cut 86 65 1 2 = true := vizMemCalc_run_86_65_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_65_2 : PLift (rest 86 65 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_65_2 : rest 86 65 3 = true := vizMemCalc_run_86_65_2.down
theorem row_86_65 : Rows 86 65 66 := single (bind run_86_65_0 (bind run_86_65_1 run_86_65_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_68_0 : PLift (cut 86 68 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_68_0 : cut 86 68 0 4 = true := vizMemCalc_run_86_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_68_1 : PLift (cut 86 68 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_68_1 : cut 86 68 4 3 = true := vizMemCalc_run_86_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_68_2 : PLift (rest 86 68 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_68_2 : rest 86 68 7 = true := vizMemCalc_run_86_68_2.down
theorem row_86_68 : Rows 86 68 69 := single (bind run_86_68_0 (bind run_86_68_1 run_86_68_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_83_0 : PLift (rest 86 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_83_0 : rest 86 83 0 = true := vizMemCalc_run_86_83_0.down
theorem row_86_83 : Rows 86 83 84 := single run_86_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_24_0 : PLift (rest 87 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_24_0 : rest 87 24 0 = true := vizMemCalc_run_87_24_0.down
theorem row_87_24 : Rows 87 24 25 := single run_87_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_85_0 : PLift (rest 88 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_85_0 : rest 88 85 0 = true := vizMemCalc_run_88_85_0.down
theorem row_88_85 : Rows 88 85 86 := single run_88_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_27_0 : PLift (cut 89 27 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_27_0 : cut 89 27 0 19 = true := vizMemCalc_run_89_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_27_1 : PLift (cut 89 27 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_27_1 : cut 89 27 19 8 = true := vizMemCalc_run_89_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_27_2 : PLift (cut 89 27 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_27_2 : cut 89 27 27 5 = true := vizMemCalc_run_89_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_27_3 : PLift (rest 89 27 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_27_3 : rest 89 27 32 = true := vizMemCalc_run_89_27_3.down
theorem row_89_27 : Rows 89 27 28 := single (bind run_89_27_0 (bind run_89_27_1 (bind run_89_27_2 run_89_27_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_98_0 : PLift (cut 89 98 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_98_0 : cut 89 98 0 4 = true := vizMemCalc_run_89_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_98_1 : PLift (rest 89 98 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_98_1 : rest 89 98 4 = true := vizMemCalc_run_89_98_1.down
theorem row_89_98 : Rows 89 98 99 := single (bind run_89_98_0 run_89_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_15_0 : PLift (rest 90 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_15_0 : rest 90 15 0 = true := vizMemCalc_run_90_15_0.down
theorem row_90_15 : Rows 90 15 16 := single run_90_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_55_0 : PLift (cut 90 55 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_55_0 : cut 90 55 0 25 = true := vizMemCalc_run_90_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_55_1 : PLift (rest 90 55 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_55_1 : rest 90 55 25 = true := vizMemCalc_run_90_55_1.down
theorem row_90_55 : Rows 90 55 56 := single (bind run_90_55_0 run_90_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_3 : PLift (many 93 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_93_3 : many 93 3 2 = true := vizMemCalc_run_93_3.down
theorem row_93_3 : Rows 93 3 5 := block run_93_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_14_0 : PLift (cut 100 14 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_14_0 : cut 100 14 0 3 = true := vizMemCalc_run_100_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_14_1 : PLift (cut 100 14 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_14_1 : cut 100 14 3 3 = true := vizMemCalc_run_100_14_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_14_2 : PLift (rest 100 14 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_14_2 : rest 100 14 6 = true := vizMemCalc_run_100_14_2.down
theorem row_100_14 : Rows 100 14 15 := single (bind run_100_14_0 (bind run_100_14_1 run_100_14_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_87_0 : PLift (cut 101 87 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_87_0 : cut 101 87 0 6 = true := vizMemCalc_run_101_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_87_1 : PLift (cut 101 87 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_87_1 : cut 101 87 6 7 = true := vizMemCalc_run_101_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_87_2 : PLift (rest 101 87 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_87_2 : rest 101 87 13 = true := vizMemCalc_run_101_87_2.down
theorem row_101_87 : Rows 101 87 88 := single (bind run_101_87_0 (bind run_101_87_1 run_101_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_37_0 : PLift (cut 102 37 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_37_0 : cut 102 37 0 20 = true := vizMemCalc_run_102_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_37_1 : PLift (cut 102 37 20 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_37_1 : cut 102 37 20 19 = true := vizMemCalc_run_102_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_37_2 : PLift (rest 102 37 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_37_2 : rest 102 37 39 = true := vizMemCalc_run_102_37_2.down
theorem row_102_37 : Rows 102 37 38 := single (bind run_102_37_0 (bind run_102_37_1 run_102_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_76_0 : PLift (cut 102 76 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_76_0 : cut 102 76 0 4 = true := vizMemCalc_run_102_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_76_1 : PLift (cut 102 76 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_76_1 : cut 102 76 4 5 = true := vizMemCalc_run_102_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_76_2 : PLift (rest 102 76 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_76_2 : rest 102 76 9 = true := vizMemCalc_run_102_76_2.down
theorem row_102_76 : Rows 102 76 77 := single (bind run_102_76_0 (bind run_102_76_1 run_102_76_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_6_0 : PLift (cut 103 6 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_6_0 : cut 103 6 0 7 = true := vizMemCalc_run_103_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_6_1 : PLift (cut 103 6 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_6_1 : cut 103 6 7 6 = true := vizMemCalc_run_103_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_6_2 : PLift (rest 103 6 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_6_2 : rest 103 6 13 = true := vizMemCalc_run_103_6_2.down
theorem row_103_6 : Rows 103 6 7 := single (bind run_103_6_0 (bind run_103_6_1 run_103_6_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_10 : PLift (many 113 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_10 : many 113 10 2 = true := vizMemCalc_run_113_10.down
theorem row_113_10 : Rows 113 10 12 := block run_113_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_33_0 : PLift (cut 118 33 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_33_0 : cut 118 33 0 8 = true := vizMemCalc_run_118_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_33_1 : PLift (cut 118 33 8 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_33_1 : cut 118 33 8 8 = true := vizMemCalc_run_118_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_33_2 : PLift (cut 118 33 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_33_2 : cut 118 33 16 10 = true := vizMemCalc_run_118_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_33_3 : PLift (rest 118 33 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_33_3 : rest 118 33 26 = true := vizMemCalc_run_118_33_3.down
theorem row_118_33 : Rows 118 33 34 := single (bind run_118_33_0 (bind run_118_33_1 (bind run_118_33_2 run_118_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_29_0 : PLift (rest 121 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_29_0 : rest 121 29 0 = true := vizMemCalc_run_121_29_0.down
theorem row_121_29 : Rows 121 29 30 := single run_121_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_0 : PLift (cut 122 5 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_5_0 : cut 122 5 0 4 = true := vizMemCalc_run_122_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_1 : PLift (cut 122 5 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_5_1 : cut 122 5 4 4 = true := vizMemCalc_run_122_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_2 : PLift (cut 122 5 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_5_2 : cut 122 5 8 3 = true := vizMemCalc_run_122_5_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_3 : PLift (cut 122 5 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_5_3 : cut 122 5 11 1 = true := vizMemCalc_run_122_5_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_4 : PLift (cut 122 5 12 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_5_4 : cut 122 5 12 1 = true := vizMemCalc_run_122_5_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_5_5 : PLift (rest 122 5 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_5_5 : rest 122 5 13 = true := vizMemCalc_run_122_5_5.down
theorem row_122_5 : Rows 122 5 6 := single (bind run_122_5_0 (bind run_122_5_1 (bind run_122_5_2 (bind run_122_5_3 (bind run_122_5_4 run_122_5_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_5_0 : PLift (cut 123 5 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_5_0 : cut 123 5 0 7 = true := vizMemCalc_run_123_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_5_1 : PLift (rest 123 5 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_5_1 : rest 123 5 7 = true := vizMemCalc_run_123_5_1.down
theorem row_123_5 : Rows 123 5 6 := single (bind run_123_5_0 run_123_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_8_0 : PLift (cut 123 8 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_8_0 : cut 123 8 0 3 = true := vizMemCalc_run_123_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_8_1 : PLift (cut 123 8 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_8_1 : cut 123 8 3 1 = true := vizMemCalc_run_123_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_8_2 : PLift (cut 123 8 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_8_2 : cut 123 8 4 5 = true := vizMemCalc_run_123_8_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_8_3 : PLift (rest 123 8 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_8_3 : rest 123 8 9 = true := vizMemCalc_run_123_8_3.down
theorem row_123_8 : Rows 123 8 9 := single (bind run_123_8_0 (bind run_123_8_1 (bind run_123_8_2 run_123_8_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_0 : PLift (cut 125 30 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_30_0 : cut 125 30 0 8 = true := vizMemCalc_run_125_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_1 : PLift (cut 125 30 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_30_1 : cut 125 30 8 5 = true := vizMemCalc_run_125_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_2 : PLift (cut 125 30 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_30_2 : cut 125 30 13 6 = true := vizMemCalc_run_125_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_3 : PLift (cut 125 30 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_30_3 : cut 125 30 19 7 = true := vizMemCalc_run_125_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_4 : PLift (cut 125 30 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_30_4 : cut 125 30 26 6 = true := vizMemCalc_run_125_30_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_30_5 : PLift (rest 125 30 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_30_5 : rest 125 30 32 = true := vizMemCalc_run_125_30_5.down
theorem row_125_30 : Rows 125 30 31 := single (bind run_125_30_0 (bind run_125_30_1 (bind run_125_30_2 (bind run_125_30_3 (bind run_125_30_4 run_125_30_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_66_0 : PLift (rest 125 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_66_0 : rest 125 66 0 = true := vizMemCalc_run_125_66_0.down
theorem row_125_66 : Rows 125 66 67 := single run_125_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_18_0 : PLift (cut 128 18 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_18_0 : cut 128 18 0 2 = true := vizMemCalc_run_128_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_18_1 : PLift (cut 128 18 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_18_1 : cut 128 18 2 2 = true := vizMemCalc_run_128_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_18_2 : PLift (cut 128 18 4 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_18_2 : cut 128 18 4 3 = true := vizMemCalc_run_128_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_18_3 : PLift (rest 128 18 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_18_3 : rest 128 18 7 = true := vizMemCalc_run_128_18_3.down
theorem row_128_18 : Rows 128 18 19 := single (bind run_128_18_0 (bind run_128_18_1 (bind run_128_18_2 run_128_18_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_27 : PLift (many 128 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_27 : many 128 27 2 = true := vizMemCalc_run_128_27.down
theorem row_128_27 : Rows 128 27 29 := block run_128_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_41_0 : PLift (rest 128 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_41_0 : rest 128 41 0 = true := vizMemCalc_run_128_41_0.down
theorem row_128_41 : Rows 128 41 42 := single run_128_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_90_0 : PLift (cut 129 90 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_90_0 : cut 129 90 0 6 = true := vizMemCalc_run_129_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_90_1 : PLift (cut 129 90 6 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_90_1 : cut 129 90 6 12 = true := vizMemCalc_run_129_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_90_2 : PLift (rest 129 90 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_90_2 : rest 129 90 18 = true := vizMemCalc_run_129_90_2.down
theorem row_129_90 : Rows 129 90 91 := single (bind run_129_90_0 (bind run_129_90_1 run_129_90_2))


end KTen.SupportBatch
