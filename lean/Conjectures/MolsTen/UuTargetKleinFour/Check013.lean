import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_26_0 : PLift (cut 20 26 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_26_0 : cut 20 26 0 8 = true := vizMemCalc_run_20_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_26_1 : PLift (rest 20 26 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_26_1 : rest 20 26 8 = true := vizMemCalc_run_20_26_1.down
theorem row_20_26 : Rows 20 26 27 := single (bind run_20_26_0 run_20_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_16_0 : PLift (cut 23 16 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_16_0 : cut 23 16 0 15 = true := vizMemCalc_run_23_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_16_1 : PLift (cut 23 16 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_16_1 : cut 23 16 15 13 = true := vizMemCalc_run_23_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_16_2 : PLift (rest 23 16 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_16_2 : rest 23 16 28 = true := vizMemCalc_run_23_16_2.down
theorem row_23_16 : Rows 23 16 17 := single (bind run_23_16_0 (bind run_23_16_1 run_23_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_30_0 : PLift (many 30 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_30_0 : many 30 0 4 = true := vizMemCalc_run_30_0.down
theorem row_30_0 : Rows 30 0 4 := block run_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_15_0 : PLift (rest 37 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_15_0 : rest 37 15 0 = true := vizMemCalc_run_37_15_0.down
theorem row_37_15 : Rows 37 15 16 := single run_37_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_13_0 : PLift (rest 40 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_40_13_0 : rest 40 13 0 = true := vizMemCalc_run_40_13_0.down
theorem row_40_13 : Rows 40 13 14 := single run_40_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_10 : PLift (many 44 10 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_10 : many 44 10 3 = true := vizMemCalc_run_44_10.down
theorem row_44_10 : Rows 44 10 13 := block run_44_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_58_0 : PLift (rest 45 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_58_0 : rest 45 58 0 = true := vizMemCalc_run_45_58_0.down
theorem row_45_58 : Rows 45 58 59 := single run_45_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_82_0 : PLift (cut 45 82 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_82_0 : cut 45 82 0 14 = true := vizMemCalc_run_45_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_82_1 : PLift (rest 45 82 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_82_1 : rest 45 82 14 = true := vizMemCalc_run_45_82_1.down
theorem row_45_82 : Rows 45 82 83 := single (bind run_45_82_0 run_45_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_32_0 : PLift (rest 47 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_32_0 : rest 47 32 0 = true := vizMemCalc_run_47_32_0.down
theorem row_47_32 : Rows 47 32 33 := single run_47_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_20_0 : PLift (rest 48 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_20_0 : rest 48 20 0 = true := vizMemCalc_run_48_20_0.down
theorem row_48_20 : Rows 48 20 21 := single run_48_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_16_0 : PLift (cut 49 16 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_16_0 : cut 49 16 0 23 = true := vizMemCalc_run_49_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_16_1 : PLift (rest 49 16 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_16_1 : rest 49 16 23 = true := vizMemCalc_run_49_16_1.down
theorem row_49_16 : Rows 49 16 17 := single (bind run_49_16_0 run_49_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_25_0 : PLift (rest 49 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_25_0 : rest 49 25 0 = true := vizMemCalc_run_49_25_0.down
theorem row_49_25 : Rows 49 25 26 := single run_49_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_64_0 : PLift (rest 49 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_64_0 : rest 49 64 0 = true := vizMemCalc_run_49_64_0.down
theorem row_49_64 : Rows 49 64 65 := single run_49_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_14_0 : PLift (rest 52 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_14_0 : rest 52 14 0 = true := vizMemCalc_run_52_14_0.down
theorem row_52_14 : Rows 52 14 15 := single run_52_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_31_0 : PLift (cut 52 31 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_31_0 : cut 52 31 0 8 = true := vizMemCalc_run_52_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_31_1 : PLift (cut 52 31 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_31_1 : cut 52 31 8 5 = true := vizMemCalc_run_52_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_31_2 : PLift (cut 52 31 13 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_31_2 : cut 52 31 13 21 = true := vizMemCalc_run_52_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_31_3 : PLift (rest 52 31 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_31_3 : rest 52 31 34 = true := vizMemCalc_run_52_31_3.down
theorem row_52_31 : Rows 52 31 32 := single (bind run_52_31_0 (bind run_52_31_1 (bind run_52_31_2 run_52_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_45_0 : PLift (cut 52 45 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_45_0 : cut 52 45 0 13 = true := vizMemCalc_run_52_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_45_1 : PLift (cut 52 45 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_45_1 : cut 52 45 13 14 = true := vizMemCalc_run_52_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_45_2 : PLift (cut 52 45 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_45_2 : cut 52 45 27 13 = true := vizMemCalc_run_52_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_45_3 : PLift (rest 52 45 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_45_3 : rest 52 45 40 = true := vizMemCalc_run_52_45_3.down
theorem row_52_45 : Rows 52 45 46 := single (bind run_52_45_0 (bind run_52_45_1 (bind run_52_45_2 run_52_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_110_0 : PLift (cut 52 110 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_110_0 : cut 52 110 0 5 = true := vizMemCalc_run_52_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_110_1 : PLift (rest 52 110 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_110_1 : rest 52 110 5 = true := vizMemCalc_run_52_110_1.down
theorem row_52_110 : Rows 52 110 111 := single (bind run_52_110_0 run_52_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_8_0 : PLift (rest 54 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_8_0 : rest 54 8 0 = true := vizMemCalc_run_54_8_0.down
theorem row_54_8 : Rows 54 8 9 := single run_54_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_26_0 : PLift (cut 54 26 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_26_0 : cut 54 26 0 14 = true := vizMemCalc_run_54_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_26_1 : PLift (cut 54 26 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_26_1 : cut 54 26 14 6 = true := vizMemCalc_run_54_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_26_2 : PLift (cut 54 26 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_26_2 : cut 54 26 20 10 = true := vizMemCalc_run_54_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_26_3 : PLift (rest 54 26 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_26_3 : rest 54 26 30 = true := vizMemCalc_run_54_26_3.down
theorem row_54_26 : Rows 54 26 27 := single (bind run_54_26_0 (bind run_54_26_1 (bind run_54_26_2 run_54_26_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_46_0 : PLift (cut 54 46 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_46_0 : cut 54 46 0 28 = true := vizMemCalc_run_54_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_46_1 : PLift (rest 54 46 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_46_1 : rest 54 46 28 = true := vizMemCalc_run_54_46_1.down
theorem row_54_46 : Rows 54 46 47 := single (bind run_54_46_0 run_54_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_26_0 : PLift (rest 55 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_26_0 : rest 55 26 0 = true := vizMemCalc_run_55_26_0.down
theorem row_55_26 : Rows 55 26 27 := single run_55_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_85_0 : PLift (rest 55 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_85_0 : rest 55 85 0 = true := vizMemCalc_run_55_85_0.down
theorem row_55_85 : Rows 55 85 86 := single run_55_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_0_0 : PLift (cut 58 0 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_0_0 : cut 58 0 0 24 = true := vizMemCalc_run_58_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_0_1 : PLift (rest 58 0 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_0_1 : rest 58 0 24 = true := vizMemCalc_run_58_0_1.down
theorem row_58_0 : Rows 58 0 1 := single (bind run_58_0_0 run_58_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_52_0 : PLift (cut 58 52 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_52_0 : cut 58 52 0 19 = true := vizMemCalc_run_58_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_52_1 : PLift (cut 58 52 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_52_1 : cut 58 52 19 4 = true := vizMemCalc_run_58_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_52_2 : PLift (cut 58 52 23 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_52_2 : cut 58 52 23 8 = true := vizMemCalc_run_58_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_52_3 : PLift (rest 58 52 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_52_3 : rest 58 52 31 = true := vizMemCalc_run_58_52_3.down
theorem row_58_52 : Rows 58 52 53 := single (bind run_58_52_0 (bind run_58_52_1 (bind run_58_52_2 run_58_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_89_0 : PLift (rest 58 89 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_89_0 : rest 58 89 0 = true := vizMemCalc_run_58_89_0.down
theorem row_58_89 : Rows 58 89 90 := single run_58_89_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_25_0 : PLift (cut 59 25 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_25_0 : cut 59 25 0 14 = true := vizMemCalc_run_59_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_25_1 : PLift (cut 59 25 14 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_25_1 : cut 59 25 14 15 = true := vizMemCalc_run_59_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_25_2 : PLift (cut 59 25 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_25_2 : cut 59 25 29 3 = true := vizMemCalc_run_59_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_25_3 : PLift (cut 59 25 32 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_25_3 : cut 59 25 32 4 = true := vizMemCalc_run_59_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_25_4 : PLift (rest 59 25 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_25_4 : rest 59 25 36 = true := vizMemCalc_run_59_25_4.down
theorem row_59_25 : Rows 59 25 26 := single (bind run_59_25_0 (bind run_59_25_1 (bind run_59_25_2 (bind run_59_25_3 run_59_25_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_77_0 : PLift (rest 59 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_77_0 : rest 59 77 0 = true := vizMemCalc_run_59_77_0.down
theorem row_59_77 : Rows 59 77 78 := single run_59_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_32_0 : PLift (rest 62 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_32_0 : rest 62 32 0 = true := vizMemCalc_run_62_32_0.down
theorem row_62_32 : Rows 62 32 33 := single run_62_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_8_0 : PLift (rest 63 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_8_0 : rest 63 8 0 = true := vizMemCalc_run_63_8_0.down
theorem row_63_8 : Rows 63 8 9 := single run_63_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_26_0 : PLift (cut 63 26 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_26_0 : cut 63 26 0 10 = true := vizMemCalc_run_63_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_26_1 : PLift (rest 63 26 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_26_1 : rest 63 26 10 = true := vizMemCalc_run_63_26_1.down
theorem row_63_26 : Rows 63 26 27 := single (bind run_63_26_0 run_63_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_61_0 : PLift (cut 63 61 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_61_0 : cut 63 61 0 1 = true := vizMemCalc_run_63_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_61_1 : PLift (rest 63 61 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_61_1 : rest 63 61 1 = true := vizMemCalc_run_63_61_1.down
theorem row_63_61 : Rows 63 61 62 := single (bind run_63_61_0 run_63_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_0 : PLift (many 64 0 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_0 : many 64 0 12 = true := vizMemCalc_run_64_0.down
theorem row_64_0 : Rows 64 0 12 := block run_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_40 : PLift (many 66 40 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_40 : many 66 40 4 = true := vizMemCalc_run_66_40.down
theorem row_66_40 : Rows 66 40 44 := block run_66_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_29_0 : PLift (rest 67 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_29_0 : rest 67 29 0 = true := vizMemCalc_run_67_29_0.down
theorem row_67_29 : Rows 67 29 30 := single run_67_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_40_0 : PLift (rest 67 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_40_0 : rest 67 40 0 = true := vizMemCalc_run_67_40_0.down
theorem row_67_40 : Rows 67 40 41 := single run_67_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_32_0 : PLift (cut 69 32 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_32_0 : cut 69 32 0 16 = true := vizMemCalc_run_69_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_32_1 : PLift (rest 69 32 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_32_1 : rest 69 32 16 = true := vizMemCalc_run_69_32_1.down
theorem row_69_32 : Rows 69 32 33 := single (bind run_69_32_0 run_69_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_55_0 : PLift (cut 70 55 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_55_0 : cut 70 55 0 29 = true := vizMemCalc_run_70_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_55_1 : PLift (rest 70 55 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_55_1 : rest 70 55 29 = true := vizMemCalc_run_70_55_1.down
theorem row_70_55 : Rows 70 55 56 := single (bind run_70_55_0 run_70_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_51_0 : PLift (cut 71 51 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_51_0 : cut 71 51 0 33 = true := vizMemCalc_run_71_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_51_1 : PLift (rest 71 51 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_51_1 : rest 71 51 33 = true := vizMemCalc_run_71_51_1.down
theorem row_71_51 : Rows 71 51 52 := single (bind run_71_51_0 run_71_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_26_0 : PLift (cut 72 26 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_26_0 : cut 72 26 0 20 = true := vizMemCalc_run_72_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_26_1 : PLift (cut 72 26 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_26_1 : cut 72 26 20 7 = true := vizMemCalc_run_72_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_26_2 : PLift (rest 72 26 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_26_2 : rest 72 26 27 = true := vizMemCalc_run_72_26_2.down
theorem row_72_26 : Rows 72 26 27 := single (bind run_72_26_0 (bind run_72_26_1 run_72_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_0 : PLift (cut 72 51 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_51_0 : cut 72 51 0 14 = true := vizMemCalc_run_72_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_1 : PLift (cut 72 51 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_51_1 : cut 72 51 14 6 = true := vizMemCalc_run_72_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_2 : PLift (cut 72 51 20 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_51_2 : cut 72 51 20 6 = true := vizMemCalc_run_72_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_3 : PLift (cut 72 51 26 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_51_3 : cut 72 51 26 7 = true := vizMemCalc_run_72_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_4 : PLift (cut 72 51 33 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_51_4 : cut 72 51 33 5 = true := vizMemCalc_run_72_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_51_5 : PLift (rest 72 51 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_51_5 : rest 72 51 38 = true := vizMemCalc_run_72_51_5.down
theorem row_72_51 : Rows 72 51 52 := single (bind run_72_51_0 (bind run_72_51_1 (bind run_72_51_2 (bind run_72_51_3 (bind run_72_51_4 run_72_51_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_15_0 : PLift (rest 73 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_15_0 : rest 73 15 0 = true := vizMemCalc_run_73_15_0.down
theorem row_73_15 : Rows 73 15 16 := single run_73_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_66_0 : PLift (cut 73 66 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_66_0 : cut 73 66 0 14 = true := vizMemCalc_run_73_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_66_1 : PLift (rest 73 66 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_66_1 : rest 73 66 14 = true := vizMemCalc_run_73_66_1.down
theorem row_73_66 : Rows 73 66 67 := single (bind run_73_66_0 run_73_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_95 : PLift (many 73 95 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_95 : many 73 95 2 = true := vizMemCalc_run_73_95.down
theorem row_73_95 : Rows 73 95 97 := block run_73_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_27_0 : PLift (cut 74 27 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_27_0 : cut 74 27 0 27 = true := vizMemCalc_run_74_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_27_1 : PLift (cut 74 27 27 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_27_1 : cut 74 27 27 12 = true := vizMemCalc_run_74_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_27_2 : PLift (rest 74 27 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_27_2 : rest 74 27 39 = true := vizMemCalc_run_74_27_2.down
theorem row_74_27 : Rows 74 27 28 := single (bind run_74_27_0 (bind run_74_27_1 run_74_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_17_0 : PLift (cut 75 17 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_17_0 : cut 75 17 0 16 = true := vizMemCalc_run_75_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_17_1 : PLift (rest 75 17 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_17_1 : rest 75 17 16 = true := vizMemCalc_run_75_17_1.down
theorem row_75_17 : Rows 75 17 18 := single (bind run_75_17_0 run_75_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_2_0 : PLift (cut 76 2 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_2_0 : cut 76 2 0 27 = true := vizMemCalc_run_76_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_2_1 : PLift (rest 76 2 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_2_1 : rest 76 2 27 = true := vizMemCalc_run_76_2_1.down
theorem row_76_2 : Rows 76 2 3 := single (bind run_76_2_0 run_76_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_43_0 : PLift (cut 76 43 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_43_0 : cut 76 43 0 26 = true := vizMemCalc_run_76_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_43_1 : PLift (cut 76 43 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_43_1 : cut 76 43 26 12 = true := vizMemCalc_run_76_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_43_2 : PLift (rest 76 43 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_43_2 : rest 76 43 38 = true := vizMemCalc_run_76_43_2.down
theorem row_76_43 : Rows 76 43 44 := single (bind run_76_43_0 (bind run_76_43_1 run_76_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_85_0 : PLift (cut 76 85 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_85_0 : cut 76 85 0 10 = true := vizMemCalc_run_76_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_85_1 : PLift (cut 76 85 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_85_1 : cut 76 85 10 2 = true := vizMemCalc_run_76_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_85_2 : PLift (cut 76 85 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_85_2 : cut 76 85 12 14 = true := vizMemCalc_run_76_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_85_3 : PLift (rest 76 85 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_85_3 : rest 76 85 26 = true := vizMemCalc_run_76_85_3.down
theorem row_76_85 : Rows 76 85 86 := single (bind run_76_85_0 (bind run_76_85_1 (bind run_76_85_2 run_76_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_87_0 : PLift (cut 76 87 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_87_0 : cut 76 87 0 9 = true := vizMemCalc_run_76_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_87_1 : PLift (cut 76 87 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_87_1 : cut 76 87 9 4 = true := vizMemCalc_run_76_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_87_2 : PLift (cut 76 87 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_87_2 : cut 76 87 13 10 = true := vizMemCalc_run_76_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_87_3 : PLift (cut 76 87 23 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_87_3 : cut 76 87 23 2 = true := vizMemCalc_run_76_87_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_87_4 : PLift (rest 76 87 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_87_4 : rest 76 87 25 = true := vizMemCalc_run_76_87_4.down
theorem row_76_87 : Rows 76 87 88 := single (bind run_76_87_0 (bind run_76_87_1 (bind run_76_87_2 (bind run_76_87_3 run_76_87_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_134_0 : PLift (cut 76 134 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_134_0 : cut 76 134 0 3 = true := vizMemCalc_run_76_134_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_134_1 : PLift (cut 76 134 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_134_1 : cut 76 134 3 6 = true := vizMemCalc_run_76_134_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_134_2 : PLift (rest 76 134 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_134_2 : rest 76 134 9 = true := vizMemCalc_run_76_134_2.down
theorem row_76_134 : Rows 76 134 135 := single (bind run_76_134_0 (bind run_76_134_1 run_76_134_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_22_0 : PLift (cut 80 22 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_22_0 : cut 80 22 0 12 = true := vizMemCalc_run_80_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_22_1 : PLift (cut 80 22 12 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_22_1 : cut 80 22 12 17 = true := vizMemCalc_run_80_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_22_2 : PLift (rest 80 22 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_22_2 : rest 80 22 29 = true := vizMemCalc_run_80_22_2.down
theorem row_80_22 : Rows 80 22 23 := single (bind run_80_22_0 (bind run_80_22_1 run_80_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_34_0 : PLift (cut 80 34 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_34_0 : cut 80 34 0 34 = true := vizMemCalc_run_80_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_34_1 : PLift (rest 80 34 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_34_1 : rest 80 34 34 = true := vizMemCalc_run_80_34_1.down
theorem row_80_34 : Rows 80 34 35 := single (bind run_80_34_0 run_80_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_67_0 : PLift (cut 81 67 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_67_0 : cut 81 67 0 6 = true := vizMemCalc_run_81_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_67_1 : PLift (cut 81 67 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_67_1 : cut 81 67 6 2 = true := vizMemCalc_run_81_67_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_67_2 : PLift (rest 81 67 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_67_2 : rest 81 67 8 = true := vizMemCalc_run_81_67_2.down
theorem row_81_67 : Rows 81 67 68 := single (bind run_81_67_0 (bind run_81_67_1 run_81_67_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_0_0 : PLift (rest 82 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_0_0 : rest 82 0 0 = true := vizMemCalc_run_82_0_0.down
theorem row_82_0 : Rows 82 0 1 := single run_82_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_87_0 : PLift (rest 82 87 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_87_0 : rest 82 87 0 = true := vizMemCalc_run_82_87_0.down
theorem row_82_87 : Rows 82 87 88 := single run_82_87_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_83_0 : PLift (many 83 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_83_0 : many 83 0 4 = true := vizMemCalc_run_83_0.down
theorem row_83_0 : Rows 83 0 4 := block run_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_65_0 : PLift (cut 84 65 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_65_0 : cut 84 65 0 16 = true := vizMemCalc_run_84_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_65_1 : PLift (rest 84 65 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_65_1 : rest 84 65 16 = true := vizMemCalc_run_84_65_1.down
theorem row_84_65 : Rows 84 65 66 := single (bind run_84_65_0 run_84_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_106 : PLift (many 84 106 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_106 : many 84 106 2 = true := vizMemCalc_run_84_106.down
theorem row_84_106 : Rows 84 106 108 := block run_84_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_56 : PLift (many 86 56 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_56 : many 86 56 2 = true := vizMemCalc_run_86_56.down
theorem row_86_56 : Rows 86 56 58 := block run_86_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_67_0 : PLift (cut 88 67 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_67_0 : cut 88 67 0 18 = true := vizMemCalc_run_88_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_67_1 : PLift (rest 88 67 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_67_1 : rest 88 67 18 = true := vizMemCalc_run_88_67_1.down
theorem row_88_67 : Rows 88 67 68 := single (bind run_88_67_0 run_88_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_92_0 : PLift (rest 90 92 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_92_0 : rest 90 92 0 = true := vizMemCalc_run_90_92_0.down
theorem row_90_92 : Rows 90 92 93 := single run_90_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_92_4 : PLift (many 92 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_92_4 : many 92 4 2 = true := vizMemCalc_run_92_4.down
theorem row_92_4 : Rows 92 4 6 := block run_92_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_110_0 : PLift (cut 97 110 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_110_0 : cut 97 110 0 7 = true := vizMemCalc_run_97_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_110_1 : PLift (rest 97 110 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_110_1 : rest 97 110 7 = true := vizMemCalc_run_97_110_1.down
theorem row_97_110 : Rows 97 110 111 := single (bind run_97_110_0 run_97_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_47_0 : PLift (cut 102 47 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_47_0 : cut 102 47 0 27 = true := vizMemCalc_run_102_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_47_1 : PLift (rest 102 47 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_47_1 : rest 102 47 27 = true := vizMemCalc_run_102_47_1.down
theorem row_102_47 : Rows 102 47 48 := single (bind run_102_47_0 run_102_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_109_0 : PLift (rest 102 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_109_0 : rest 102 109 0 = true := vizMemCalc_run_102_109_0.down
theorem row_102_109 : Rows 102 109 110 := single run_102_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_25_0 : PLift (cut 103 25 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_25_0 : cut 103 25 0 22 = true := vizMemCalc_run_103_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_25_1 : PLift (rest 103 25 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_25_1 : rest 103 25 22 = true := vizMemCalc_run_103_25_1.down
theorem row_103_25 : Rows 103 25 26 := single (bind run_103_25_0 run_103_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_0 : PLift (cut 105 4 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_4_0 : cut 105 4 0 2 = true := vizMemCalc_run_105_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_1 : PLift (cut 105 4 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_4_1 : cut 105 4 2 1 = true := vizMemCalc_run_105_4_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_2 : PLift (cut 105 4 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_4_2 : cut 105 4 3 7 = true := vizMemCalc_run_105_4_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_3 : PLift (cut 105 4 10 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_4_3 : cut 105 4 10 19 = true := vizMemCalc_run_105_4_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_4 : PLift (cut 105 4 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_4_4 : cut 105 4 29 5 = true := vizMemCalc_run_105_4_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_4_5 : PLift (rest 105 4 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_4_5 : rest 105 4 34 = true := vizMemCalc_run_105_4_5.down
theorem row_105_4 : Rows 105 4 5 := single (bind run_105_4_0 (bind run_105_4_1 (bind run_105_4_2 (bind run_105_4_3 (bind run_105_4_4 run_105_4_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_61_0 : PLift (cut 105 61 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_61_0 : cut 105 61 0 13 = true := vizMemCalc_run_105_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_61_1 : PLift (cut 105 61 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_61_1 : cut 105 61 13 14 = true := vizMemCalc_run_105_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_61_2 : PLift (cut 105 61 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_61_2 : cut 105 61 27 7 = true := vizMemCalc_run_105_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_61_3 : PLift (rest 105 61 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_61_3 : rest 105 61 34 = true := vizMemCalc_run_105_61_3.down
theorem row_105_61 : Rows 105 61 62 := single (bind run_105_61_0 (bind run_105_61_1 (bind run_105_61_2 run_105_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_95_0 : PLift (cut 105 95 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_95_0 : cut 105 95 0 15 = true := vizMemCalc_run_105_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_95_1 : PLift (cut 105 95 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_95_1 : cut 105 95 15 6 = true := vizMemCalc_run_105_95_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_95_2 : PLift (rest 105 95 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_95_2 : rest 105 95 21 = true := vizMemCalc_run_105_95_2.down
theorem row_105_95 : Rows 105 95 96 := single (bind run_105_95_0 (bind run_105_95_1 run_105_95_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_117_0 : PLift (cut 105 117 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_117_0 : cut 105 117 0 13 = true := vizMemCalc_run_105_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_117_1 : PLift (rest 105 117 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_117_1 : rest 105 117 13 = true := vizMemCalc_run_105_117_1.down
theorem row_105_117 : Rows 105 117 118 := single (bind run_105_117_0 run_105_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_7_0 : PLift (cut 118 7 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_7_0 : cut 118 7 0 21 = true := vizMemCalc_run_118_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_7_1 : PLift (rest 118 7 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_7_1 : rest 118 7 21 = true := vizMemCalc_run_118_7_1.down
theorem row_118_7 : Rows 118 7 8 := single (bind run_118_7_0 run_118_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_7_0 : PLift (cut 119 7 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_7_0 : cut 119 7 0 14 = true := vizMemCalc_run_119_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_7_1 : PLift (cut 119 7 14 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_7_1 : cut 119 7 14 21 = true := vizMemCalc_run_119_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_7_2 : PLift (rest 119 7 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_7_2 : rest 119 7 35 = true := vizMemCalc_run_119_7_2.down
theorem row_119_7 : Rows 119 7 8 := single (bind run_119_7_0 (bind run_119_7_1 run_119_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_52_0 : PLift (cut 119 52 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_52_0 : cut 119 52 0 13 = true := vizMemCalc_run_119_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_52_1 : PLift (cut 119 52 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_52_1 : cut 119 52 13 10 = true := vizMemCalc_run_119_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_52_2 : PLift (cut 119 52 23 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_52_2 : cut 119 52 23 21 = true := vizMemCalc_run_119_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_52_3 : PLift (rest 119 52 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_52_3 : rest 119 52 44 = true := vizMemCalc_run_119_52_3.down
theorem row_119_52 : Rows 119 52 53 := single (bind run_119_52_0 (bind run_119_52_1 (bind run_119_52_2 run_119_52_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_0 : PLift (cut 119 56 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_0 : cut 119 56 0 5 = true := vizMemCalc_run_119_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_1 : PLift (cut 119 56 5 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_1 : cut 119 56 5 9 = true := vizMemCalc_run_119_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_2 : PLift (cut 119 56 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_2 : cut 119 56 14 5 = true := vizMemCalc_run_119_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_3 : PLift (cut 119 56 19 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_3 : cut 119 56 19 2 = true := vizMemCalc_run_119_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_4 : PLift (cut 119 56 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_4 : cut 119 56 21 4 = true := vizMemCalc_run_119_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_5 : PLift (cut 119 56 25 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_5 : cut 119 56 25 6 = true := vizMemCalc_run_119_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_6 : PLift (cut 119 56 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_6 : cut 119 56 31 4 = true := vizMemCalc_run_119_56_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_7 : PLift (cut 119 56 35 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_7 : cut 119 56 35 2 = true := vizMemCalc_run_119_56_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_8 : PLift (cut 119 56 37 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_56_8 : cut 119 56 37 2 = true := vizMemCalc_run_119_56_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_56_9 : PLift (rest 119 56 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_56_9 : rest 119 56 39 = true := vizMemCalc_run_119_56_9.down
theorem row_119_56 : Rows 119 56 57 := single (bind run_119_56_0 (bind run_119_56_1 (bind run_119_56_2 (bind run_119_56_3 (bind run_119_56_4 (bind run_119_56_5 (bind run_119_56_6 (bind run_119_56_7 (bind run_119_56_8 run_119_56_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_67_0 : PLift (cut 119 67 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_67_0 : cut 119 67 0 6 = true := vizMemCalc_run_119_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_67_1 : PLift (cut 119 67 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_67_1 : cut 119 67 6 7 = true := vizMemCalc_run_119_67_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_67_2 : PLift (rest 119 67 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_67_2 : rest 119 67 13 = true := vizMemCalc_run_119_67_2.down
theorem row_119_67 : Rows 119 67 68 := single (bind run_119_67_0 (bind run_119_67_1 run_119_67_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_21_0 : PLift (cut 122 21 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_21_0 : cut 122 21 0 10 = true := vizMemCalc_run_122_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_21_1 : PLift (cut 122 21 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_21_1 : cut 122 21 10 11 = true := vizMemCalc_run_122_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_21_2 : PLift (rest 122 21 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_21_2 : rest 122 21 21 = true := vizMemCalc_run_122_21_2.down
theorem row_122_21 : Rows 122 21 22 := single (bind run_122_21_0 (bind run_122_21_1 run_122_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_79_0 : PLift (cut 122 79 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_79_0 : cut 122 79 0 8 = true := vizMemCalc_run_122_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_79_1 : PLift (rest 122 79 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_79_1 : rest 122 79 8 = true := vizMemCalc_run_122_79_1.down
theorem row_122_79 : Rows 122 79 80 := single (bind run_122_79_0 run_122_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_4_0 : PLift (cut 129 4 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_4_0 : cut 129 4 0 22 = true := vizMemCalc_run_129_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_4_1 : PLift (rest 129 4 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_4_1 : rest 129 4 22 = true := vizMemCalc_run_129_4_1.down
theorem row_129_4 : Rows 129 4 5 := single (bind run_129_4_0 run_129_4_1)


end KTen.SupportBatch
