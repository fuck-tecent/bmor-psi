import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_5 : PLift (many 5 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_5_5 : many 5 5 2 = true := vizMemCalc_run_5_5.down
theorem row_5_5 : Rows 5 5 7 := block run_5_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_20_0 : PLift (cut 19 20 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_20_0 : cut 19 20 0 12 = true := vizMemCalc_run_19_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_20_1 : PLift (rest 19 20 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_20_1 : rest 19 20 12 = true := vizMemCalc_run_19_20_1.down
theorem row_19_20 : Rows 19 20 21 := single (bind run_19_20_0 run_19_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_45 : PLift (many 27 45 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_45 : many 27 45 10 = true := vizMemCalc_run_27_45.down
theorem row_27_45 : Rows 27 45 55 := block run_27_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_55 : PLift (many 27 55 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_55 : many 27 55 3 = true := vizMemCalc_run_27_55.down
theorem row_27_55 : Rows 27 55 58 := block run_27_55

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_11_0 : PLift (rest 36 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_11_0 : rest 36 11 0 = true := vizMemCalc_run_36_11_0.down
theorem row_36_11 : Rows 36 11 12 := single run_36_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_26_0 : PLift (rest 45 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_26_0 : rest 45 26 0 = true := vizMemCalc_run_45_26_0.down
theorem row_45_26 : Rows 45 26 27 := single run_45_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_29_0 : PLift (rest 45 29 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_29_0 : rest 45 29 0 = true := vizMemCalc_run_45_29_0.down
theorem row_45_29 : Rows 45 29 30 := single run_45_29_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_0_0 : PLift (cut 48 0 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_0_0 : cut 48 0 0 9 = true := vizMemCalc_run_48_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_0_1 : PLift (cut 48 0 9 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_0_1 : cut 48 0 9 17 = true := vizMemCalc_run_48_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_0_2 : PLift (rest 48 0 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_0_2 : rest 48 0 26 = true := vizMemCalc_run_48_0_2.down
theorem row_48_0 : Rows 48 0 1 := single (bind run_48_0_0 (bind run_48_0_1 run_48_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_114_0 : PLift (rest 48 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_114_0 : rest 48 114 0 = true := vizMemCalc_run_48_114_0.down
theorem row_48_114 : Rows 48 114 115 := single run_48_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_24_0 : PLift (cut 49 24 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_24_0 : cut 49 24 0 7 = true := vizMemCalc_run_49_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_24_1 : PLift (cut 49 24 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_24_1 : cut 49 24 7 10 = true := vizMemCalc_run_49_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_24_2 : PLift (cut 49 24 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_24_2 : cut 49 24 17 13 = true := vizMemCalc_run_49_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_24_3 : PLift (cut 49 24 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_24_3 : cut 49 24 30 6 = true := vizMemCalc_run_49_24_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_24_4 : PLift (rest 49 24 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_24_4 : rest 49 24 36 = true := vizMemCalc_run_49_24_4.down
theorem row_49_24 : Rows 49 24 25 := single (bind run_49_24_0 (bind run_49_24_1 (bind run_49_24_2 (bind run_49_24_3 run_49_24_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_64_0 : PLift (cut 50 64 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_64_0 : cut 50 64 0 18 = true := vizMemCalc_run_50_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_64_1 : PLift (rest 50 64 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_64_1 : rest 50 64 18 = true := vizMemCalc_run_50_64_1.down
theorem row_50_64 : Rows 50 64 65 := single (bind run_50_64_0 run_50_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_31_0 : PLift (cut 51 31 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_31_0 : cut 51 31 0 11 = true := vizMemCalc_run_51_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_31_1 : PLift (cut 51 31 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_31_1 : cut 51 31 11 8 = true := vizMemCalc_run_51_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_31_2 : PLift (cut 51 31 19 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_31_2 : cut 51 31 19 10 = true := vizMemCalc_run_51_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_31_3 : PLift (rest 51 31 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_31_3 : rest 51 31 29 = true := vizMemCalc_run_51_31_3.down
theorem row_51_31 : Rows 51 31 32 := single (bind run_51_31_0 (bind run_51_31_1 (bind run_51_31_2 run_51_31_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_68 : PLift (many 51 68 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_68 : many 51 68 2 = true := vizMemCalc_run_51_68.down
theorem row_51_68 : Rows 51 68 70 := block run_51_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_10_0 : PLift (rest 52 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_10_0 : rest 52 10 0 = true := vizMemCalc_run_52_10_0.down
theorem row_52_10 : Rows 52 10 11 := single run_52_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_44_0 : PLift (cut 52 44 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_44_0 : cut 52 44 0 11 = true := vizMemCalc_run_52_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_44_1 : PLift (cut 52 44 11 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_44_1 : cut 52 44 11 16 = true := vizMemCalc_run_52_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_44_2 : PLift (cut 52 44 27 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_44_2 : cut 52 44 27 16 = true := vizMemCalc_run_52_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_44_3 : PLift (rest 52 44 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_44_3 : rest 52 44 43 = true := vizMemCalc_run_52_44_3.down
theorem row_52_44 : Rows 52 44 45 := single (bind run_52_44_0 (bind run_52_44_1 (bind run_52_44_2 run_52_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_12_0 : PLift (rest 54 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_12_0 : rest 54 12 0 = true := vizMemCalc_run_54_12_0.down
theorem row_54_12 : Rows 54 12 13 := single run_54_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_95_0 : PLift (cut 54 95 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_95_0 : cut 54 95 0 4 = true := vizMemCalc_run_54_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_95_1 : PLift (rest 54 95 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_95_1 : rest 54 95 4 = true := vizMemCalc_run_54_95_1.down
theorem row_54_95 : Rows 54 95 96 := single (bind run_54_95_0 run_54_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_99_0 : PLift (rest 54 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_99_0 : rest 54 99 0 = true := vizMemCalc_run_54_99_0.down
theorem row_54_99 : Rows 54 99 100 := single run_54_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_22_0 : PLift (cut 55 22 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_22_0 : cut 55 22 0 20 = true := vizMemCalc_run_55_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_22_1 : PLift (cut 55 22 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_22_1 : cut 55 22 20 14 = true := vizMemCalc_run_55_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_22_2 : PLift (rest 55 22 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_22_2 : rest 55 22 34 = true := vizMemCalc_run_55_22_2.down
theorem row_55_22 : Rows 55 22 23 := single (bind run_55_22_0 (bind run_55_22_1 run_55_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_49_0 : PLift (rest 55 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_49_0 : rest 55 49 0 = true := vizMemCalc_run_55_49_0.down
theorem row_55_49 : Rows 55 49 50 := single run_55_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_68_0 : PLift (cut 55 68 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_68_0 : cut 55 68 0 5 = true := vizMemCalc_run_55_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_68_1 : PLift (rest 55 68 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_68_1 : rest 55 68 5 = true := vizMemCalc_run_55_68_1.down
theorem row_55_68 : Rows 55 68 69 := single (bind run_55_68_0 run_55_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_80_0 : PLift (cut 55 80 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_80_0 : cut 55 80 0 12 = true := vizMemCalc_run_55_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_80_1 : PLift (cut 55 80 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_80_1 : cut 55 80 12 14 = true := vizMemCalc_run_55_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_80_2 : PLift (rest 55 80 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_80_2 : rest 55 80 26 = true := vizMemCalc_run_55_80_2.down
theorem row_55_80 : Rows 55 80 81 := single (bind run_55_80_0 (bind run_55_80_1 run_55_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_46_0 : PLift (cut 58 46 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_46_0 : cut 58 46 0 26 = true := vizMemCalc_run_58_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_46_1 : PLift (rest 58 46 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_46_1 : rest 58 46 26 = true := vizMemCalc_run_58_46_1.down
theorem row_58_46 : Rows 58 46 47 := single (bind run_58_46_0 run_58_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_85_0 : PLift (rest 58 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_85_0 : rest 58 85 0 = true := vizMemCalc_run_58_85_0.down
theorem row_58_85 : Rows 58 85 86 := single run_58_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_30_0 : PLift (cut 59 30 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_30_0 : cut 59 30 0 24 = true := vizMemCalc_run_59_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_30_1 : PLift (cut 59 30 24 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_30_1 : cut 59 30 24 5 = true := vizMemCalc_run_59_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_30_2 : PLift (cut 59 30 29 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_30_2 : cut 59 30 29 14 = true := vizMemCalc_run_59_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_30_3 : PLift (rest 59 30 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_30_3 : rest 59 30 43 = true := vizMemCalc_run_59_30_3.down
theorem row_59_30 : Rows 59 30 31 := single (bind run_59_30_0 (bind run_59_30_1 (bind run_59_30_2 run_59_30_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_109_0 : PLift (cut 59 109 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_109_0 : cut 59 109 0 3 = true := vizMemCalc_run_59_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_109_1 : PLift (cut 59 109 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_109_1 : cut 59 109 3 5 = true := vizMemCalc_run_59_109_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_109_2 : PLift (rest 59 109 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_109_2 : rest 59 109 8 = true := vizMemCalc_run_59_109_2.down
theorem row_59_109 : Rows 59 109 110 := single (bind run_59_109_0 (bind run_59_109_1 run_59_109_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_125_0 : PLift (cut 59 125 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_125_0 : cut 59 125 0 9 = true := vizMemCalc_run_59_125_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_125_1 : PLift (cut 59 125 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_125_1 : cut 59 125 9 2 = true := vizMemCalc_run_59_125_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_125_2 : PLift (rest 59 125 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_125_2 : rest 59 125 11 = true := vizMemCalc_run_59_125_2.down
theorem row_59_125 : Rows 59 125 126 := single (bind run_59_125_0 (bind run_59_125_1 run_59_125_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_23 : PLift (many 64 23 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_23 : many 64 23 9 = true := vizMemCalc_run_64_23.down
theorem row_64_23 : Rows 64 23 32 := block run_64_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_41 : PLift (many 65 41 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_41 : many 65 41 4 = true := vizMemCalc_run_65_41.down
theorem row_65_41 : Rows 65 41 45 := block run_65_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_34_0 : PLift (cut 67 34 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_34_0 : cut 67 34 0 5 = true := vizMemCalc_run_67_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_34_1 : PLift (rest 67 34 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_34_1 : rest 67 34 5 = true := vizMemCalc_run_67_34_1.down
theorem row_67_34 : Rows 67 34 35 := single (bind run_67_34_0 run_67_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_62_0 : PLift (cut 69 62 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_62_0 : cut 69 62 0 18 = true := vizMemCalc_run_69_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_62_1 : PLift (cut 69 62 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_62_1 : cut 69 62 18 4 = true := vizMemCalc_run_69_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_62_2 : PLift (cut 69 62 22 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_62_2 : cut 69 62 22 9 = true := vizMemCalc_run_69_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_62_3 : PLift (rest 69 62 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_62_3 : rest 69 62 31 = true := vizMemCalc_run_69_62_3.down
theorem row_69_62 : Rows 69 62 63 := single (bind run_69_62_0 (bind run_69_62_1 (bind run_69_62_2 run_69_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_7_0 : PLift (cut 70 7 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_7_0 : cut 70 7 0 12 = true := vizMemCalc_run_70_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_7_1 : PLift (rest 70 7 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_7_1 : rest 70 7 12 = true := vizMemCalc_run_70_7_1.down
theorem row_70_7 : Rows 70 7 8 := single (bind run_70_7_0 run_70_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_17_0 : PLift (rest 70 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_17_0 : rest 70 17 0 = true := vizMemCalc_run_70_17_0.down
theorem row_70_17 : Rows 70 17 18 := single run_70_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_54_0 : PLift (cut 70 54 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_54_0 : cut 70 54 0 23 = true := vizMemCalc_run_70_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_54_1 : PLift (rest 70 54 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_54_1 : rest 70 54 23 = true := vizMemCalc_run_70_54_1.down
theorem row_70_54 : Rows 70 54 55 := single (bind run_70_54_0 run_70_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_59_0 : PLift (cut 70 59 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_59_0 : cut 70 59 0 10 = true := vizMemCalc_run_70_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_59_1 : PLift (cut 70 59 10 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_59_1 : cut 70 59 10 13 = true := vizMemCalc_run_70_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_59_2 : PLift (cut 70 59 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_59_2 : cut 70 59 23 9 = true := vizMemCalc_run_70_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_59_3 : PLift (rest 70 59 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_59_3 : rest 70 59 32 = true := vizMemCalc_run_70_59_3.down
theorem row_70_59 : Rows 70 59 60 := single (bind run_70_59_0 (bind run_70_59_1 (bind run_70_59_2 run_70_59_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_98_0 : PLift (rest 72 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_98_0 : rest 72 98 0 = true := vizMemCalc_run_72_98_0.down
theorem row_72_98 : Rows 72 98 99 := single run_72_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_87_0 : PLift (cut 73 87 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_87_0 : cut 73 87 0 15 = true := vizMemCalc_run_73_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_87_1 : PLift (cut 73 87 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_87_1 : cut 73 87 15 9 = true := vizMemCalc_run_73_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_87_2 : PLift (cut 73 87 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_87_2 : cut 73 87 24 4 = true := vizMemCalc_run_73_87_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_87_3 : PLift (rest 73 87 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_87_3 : rest 73 87 28 = true := vizMemCalc_run_73_87_3.down
theorem row_73_87 : Rows 73 87 88 := single (bind run_73_87_0 (bind run_73_87_1 (bind run_73_87_2 run_73_87_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_22_0 : PLift (cut 76 22 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_22_0 : cut 76 22 0 12 = true := vizMemCalc_run_76_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_22_1 : PLift (cut 76 22 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_22_1 : cut 76 22 12 9 = true := vizMemCalc_run_76_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_22_2 : PLift (cut 76 22 21 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_22_2 : cut 76 22 21 17 = true := vizMemCalc_run_76_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_22_3 : PLift (cut 76 22 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_22_3 : cut 76 22 38 1 = true := vizMemCalc_run_76_22_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_22_4 : PLift (rest 76 22 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_22_4 : rest 76 22 39 = true := vizMemCalc_run_76_22_4.down
theorem row_76_22 : Rows 76 22 23 := single (bind run_76_22_0 (bind run_76_22_1 (bind run_76_22_2 (bind run_76_22_3 run_76_22_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_0 : PLift (cut 76 33 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_33_0 : cut 76 33 0 15 = true := vizMemCalc_run_76_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_1 : PLift (cut 76 33 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_33_1 : cut 76 33 15 14 = true := vizMemCalc_run_76_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_2 : PLift (cut 76 33 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_33_2 : cut 76 33 29 3 = true := vizMemCalc_run_76_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_3 : PLift (cut 76 33 32 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_33_3 : cut 76 33 32 5 = true := vizMemCalc_run_76_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_4 : PLift (cut 76 33 37 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_33_4 : cut 76 33 37 1 = true := vizMemCalc_run_76_33_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_33_5 : PLift (rest 76 33 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_33_5 : rest 76 33 38 = true := vizMemCalc_run_76_33_5.down
theorem row_76_33 : Rows 76 33 34 := single (bind run_76_33_0 (bind run_76_33_1 (bind run_76_33_2 (bind run_76_33_3 (bind run_76_33_4 run_76_33_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_0 : PLift (cut 76 58 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_0 : cut 76 58 0 3 = true := vizMemCalc_run_76_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_1 : PLift (cut 76 58 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_1 : cut 76 58 3 1 = true := vizMemCalc_run_76_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_2 : PLift (cut 76 58 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_2 : cut 76 58 4 4 = true := vizMemCalc_run_76_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_3 : PLift (cut 76 58 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_3 : cut 76 58 8 5 = true := vizMemCalc_run_76_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_4 : PLift (cut 76 58 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_4 : cut 76 58 13 4 = true := vizMemCalc_run_76_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_5 : PLift (cut 76 58 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_5 : cut 76 58 17 5 = true := vizMemCalc_run_76_58_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_6 : PLift (cut 76 58 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_6 : cut 76 58 22 4 = true := vizMemCalc_run_76_58_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_7 : PLift (cut 76 58 26 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_7 : cut 76 58 26 8 = true := vizMemCalc_run_76_58_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_8 : PLift (cut 76 58 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_8 : cut 76 58 34 4 = true := vizMemCalc_run_76_58_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_9 : PLift (cut 76 58 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_9 : cut 76 58 38 2 = true := vizMemCalc_run_76_58_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_10 : PLift (cut 76 58 40 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_10 : cut 76 58 40 2 = true := vizMemCalc_run_76_58_10.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_11 : PLift (cut 76 58 42 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_58_11 : cut 76 58 42 2 = true := vizMemCalc_run_76_58_11.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_58_12 : PLift (rest 76 58 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_58_12 : rest 76 58 44 = true := vizMemCalc_run_76_58_12.down
theorem row_76_58 : Rows 76 58 59 := single (bind run_76_58_0 (bind run_76_58_1 (bind run_76_58_2 (bind run_76_58_3 (bind run_76_58_4 (bind run_76_58_5 (bind run_76_58_6 (bind run_76_58_7 (bind run_76_58_8 (bind run_76_58_9 (bind run_76_58_10 (bind run_76_58_11 run_76_58_12))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_17_0 : PLift (rest 77 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_17_0 : rest 77 17 0 = true := vizMemCalc_run_77_17_0.down
theorem row_77_17 : Rows 77 17 18 := single run_77_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_18_0 : PLift (rest 77 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_18_0 : rest 77 18 0 = true := vizMemCalc_run_77_18_0.down
theorem row_77_18 : Rows 77 18 19 := single run_77_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_30_0 : PLift (cut 77 30 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_30_0 : cut 77 30 0 8 = true := vizMemCalc_run_77_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_30_1 : PLift (cut 77 30 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_30_1 : cut 77 30 8 1 = true := vizMemCalc_run_77_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_30_2 : PLift (rest 77 30 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_30_2 : rest 77 30 9 = true := vizMemCalc_run_77_30_2.down
theorem row_77_30 : Rows 77 30 31 := single (bind run_77_30_0 (bind run_77_30_1 run_77_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_3_0 : PLift (cut 81 3 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_3_0 : cut 81 3 0 12 = true := vizMemCalc_run_81_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_3_1 : PLift (rest 81 3 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_3_1 : rest 81 3 12 = true := vizMemCalc_run_81_3_1.down
theorem row_81_3 : Rows 81 3 4 := single (bind run_81_3_0 run_81_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_16_0 : PLift (rest 81 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_16_0 : rest 81 16 0 = true := vizMemCalc_run_81_16_0.down
theorem row_81_16 : Rows 81 16 17 := single run_81_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_56_0 : PLift (rest 81 56 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_56_0 : rest 81 56 0 = true := vizMemCalc_run_81_56_0.down
theorem row_81_56 : Rows 81 56 57 := single run_81_56_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_29_0 : PLift (cut 84 29 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_29_0 : cut 84 29 0 28 = true := vizMemCalc_run_84_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_29_1 : PLift (rest 84 29 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_29_1 : rest 84 29 28 = true := vizMemCalc_run_84_29_1.down
theorem row_84_29 : Rows 84 29 30 := single (bind run_84_29_0 run_84_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_47_0 : PLift (cut 84 47 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_47_0 : cut 84 47 0 21 = true := vizMemCalc_run_84_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_47_1 : PLift (rest 84 47 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_47_1 : rest 84 47 21 = true := vizMemCalc_run_84_47_1.down
theorem row_84_47 : Rows 84 47 48 := single (bind run_84_47_0 run_84_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_38_0 : PLift (cut 89 38 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_38_0 : cut 89 38 0 18 = true := vizMemCalc_run_89_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_38_1 : PLift (rest 89 38 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_38_1 : rest 89 38 18 = true := vizMemCalc_run_89_38_1.down
theorem row_89_38 : Rows 89 38 39 := single (bind run_89_38_0 run_89_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_75_0 : PLift (cut 90 75 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_75_0 : cut 90 75 0 8 = true := vizMemCalc_run_90_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_75_1 : PLift (rest 90 75 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_75_1 : rest 90 75 8 = true := vizMemCalc_run_90_75_1.down
theorem row_90_75 : Rows 90 75 76 := single (bind run_90_75_0 run_90_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_34_0 : PLift (cut 98 34 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_34_0 : cut 98 34 0 20 = true := vizMemCalc_run_98_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_34_1 : PLift (cut 98 34 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_34_1 : cut 98 34 20 3 = true := vizMemCalc_run_98_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_34_2 : PLift (cut 98 34 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_34_2 : cut 98 34 23 9 = true := vizMemCalc_run_98_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_34_3 : PLift (rest 98 34 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_34_3 : rest 98 34 32 = true := vizMemCalc_run_98_34_3.down
theorem row_98_34 : Rows 98 34 35 := single (bind run_98_34_0 (bind run_98_34_1 (bind run_98_34_2 run_98_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_9_0 : PLift (rest 100 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_9_0 : rest 100 9 0 = true := vizMemCalc_run_100_9_0.down
theorem row_100_9 : Rows 100 9 10 := single run_100_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_12 : PLift (many 101 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_12 : many 101 12 2 = true := vizMemCalc_run_101_12.down
theorem row_101_12 : Rows 101 12 14 := block run_101_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_32_0 : PLift (cut 101 32 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_32_0 : cut 101 32 0 16 = true := vizMemCalc_run_101_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_32_1 : PLift (cut 101 32 16 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_32_1 : cut 101 32 16 12 = true := vizMemCalc_run_101_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_32_2 : PLift (rest 101 32 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_32_2 : rest 101 32 28 = true := vizMemCalc_run_101_32_2.down
theorem row_101_32 : Rows 101 32 33 := single (bind run_101_32_0 (bind run_101_32_1 run_101_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_10_0 : PLift (rest 102 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_10_0 : rest 102 10 0 = true := vizMemCalc_run_102_10_0.down
theorem row_102_10 : Rows 102 10 11 := single run_102_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_64_0 : PLift (cut 102 64 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_64_0 : cut 102 64 0 13 = true := vizMemCalc_run_102_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_64_1 : PLift (rest 102 64 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_64_1 : rest 102 64 13 = true := vizMemCalc_run_102_64_1.down
theorem row_102_64 : Rows 102 64 65 := single (bind run_102_64_0 run_102_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_81_0 : PLift (cut 102 81 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_81_0 : cut 102 81 0 6 = true := vizMemCalc_run_102_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_81_1 : PLift (cut 102 81 6 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_81_1 : cut 102 81 6 10 = true := vizMemCalc_run_102_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_81_2 : PLift (rest 102 81 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_81_2 : rest 102 81 16 = true := vizMemCalc_run_102_81_2.down
theorem row_102_81 : Rows 102 81 82 := single (bind run_102_81_0 (bind run_102_81_1 run_102_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_41_0 : PLift (cut 103 41 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_41_0 : cut 103 41 0 5 = true := vizMemCalc_run_103_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_41_1 : PLift (cut 103 41 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_41_1 : cut 103 41 5 3 = true := vizMemCalc_run_103_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_41_2 : PLift (cut 103 41 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_41_2 : cut 103 41 8 3 = true := vizMemCalc_run_103_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_41_3 : PLift (cut 103 41 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_41_3 : cut 103 41 11 6 = true := vizMemCalc_run_103_41_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_41_4 : PLift (rest 103 41 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_41_4 : rest 103 41 17 = true := vizMemCalc_run_103_41_4.down
theorem row_103_41 : Rows 103 41 42 := single (bind run_103_41_0 (bind run_103_41_1 (bind run_103_41_2 (bind run_103_41_3 run_103_41_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_87_0 : PLift (cut 105 87 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_87_0 : cut 105 87 0 24 = true := vizMemCalc_run_105_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_87_1 : PLift (rest 105 87 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_87_1 : rest 105 87 24 = true := vizMemCalc_run_105_87_1.down
theorem row_105_87 : Rows 105 87 88 := single (bind run_105_87_0 run_105_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_48_0 : PLift (cut 118 48 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_48_0 : cut 118 48 0 33 = true := vizMemCalc_run_118_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_48_1 : PLift (rest 118 48 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_48_1 : rest 118 48 33 = true := vizMemCalc_run_118_48_1.down
theorem row_118_48 : Rows 118 48 49 := single (bind run_118_48_0 run_118_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_69_0 : PLift (cut 118 69 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_69_0 : cut 118 69 0 10 = true := vizMemCalc_run_118_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_69_1 : PLift (cut 118 69 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_69_1 : cut 118 69 10 3 = true := vizMemCalc_run_118_69_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_69_2 : PLift (rest 118 69 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_69_2 : rest 118 69 13 = true := vizMemCalc_run_118_69_2.down
theorem row_118_69 : Rows 118 69 70 := single (bind run_118_69_0 (bind run_118_69_1 run_118_69_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_43_0 : PLift (cut 119 43 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_43_0 : cut 119 43 0 11 = true := vizMemCalc_run_119_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_43_1 : PLift (cut 119 43 11 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_43_1 : cut 119 43 11 19 = true := vizMemCalc_run_119_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_43_2 : PLift (cut 119 43 30 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_43_2 : cut 119 43 30 19 = true := vizMemCalc_run_119_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_43_3 : PLift (rest 119 43 49 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_43_3 : rest 119 43 49 = true := vizMemCalc_run_119_43_3.down
theorem row_119_43 : Rows 119 43 44 := single (bind run_119_43_0 (bind run_119_43_1 (bind run_119_43_2 run_119_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_44_0 : PLift (cut 119 44 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_44_0 : cut 119 44 0 11 = true := vizMemCalc_run_119_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_44_1 : PLift (cut 119 44 11 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_44_1 : cut 119 44 11 13 = true := vizMemCalc_run_119_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_44_2 : PLift (cut 119 44 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_44_2 : cut 119 44 24 6 = true := vizMemCalc_run_119_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_44_3 : PLift (rest 119 44 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_44_3 : rest 119 44 30 = true := vizMemCalc_run_119_44_3.down
theorem row_119_44 : Rows 119 44 45 := single (bind run_119_44_0 (bind run_119_44_1 (bind run_119_44_2 run_119_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_66_0 : PLift (cut 119 66 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_66_0 : cut 119 66 0 14 = true := vizMemCalc_run_119_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_66_1 : PLift (rest 119 66 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_66_1 : rest 119 66 14 = true := vizMemCalc_run_119_66_1.down
theorem row_119_66 : Rows 119 66 67 := single (bind run_119_66_0 run_119_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_30_0 : PLift (rest 121 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_30_0 : rest 121 30 0 = true := vizMemCalc_run_121_30_0.down
theorem row_121_30 : Rows 121 30 31 := single run_121_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_18_0 : PLift (cut 122 18 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_18_0 : cut 122 18 0 10 = true := vizMemCalc_run_122_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_18_1 : PLift (rest 122 18 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_18_1 : rest 122 18 10 = true := vizMemCalc_run_122_18_1.down
theorem row_122_18 : Rows 122 18 19 := single (bind run_122_18_0 run_122_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_21 : PLift (many 124 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_21 : many 124 21 2 = true := vizMemCalc_run_124_21.down
theorem row_124_21 : Rows 124 21 23 := block run_124_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_48_0 : PLift (cut 124 48 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_48_0 : cut 124 48 0 21 = true := vizMemCalc_run_124_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_48_1 : PLift (rest 124 48 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_48_1 : rest 124 48 21 = true := vizMemCalc_run_124_48_1.down
theorem row_124_48 : Rows 124 48 49 := single (bind run_124_48_0 run_124_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_22_0 : PLift (rest 125 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_22_0 : rest 125 22 0 = true := vizMemCalc_run_125_22_0.down
theorem row_125_22 : Rows 125 22 23 := single run_125_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_23_0 : PLift (cut 125 23 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_23_0 : cut 125 23 0 23 = true := vizMemCalc_run_125_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_23_1 : PLift (rest 125 23 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_23_1 : rest 125 23 23 = true := vizMemCalc_run_125_23_1.down
theorem row_125_23 : Rows 125 23 24 := single (bind run_125_23_0 run_125_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_57_0 : PLift (cut 125 57 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_57_0 : cut 125 57 0 20 = true := vizMemCalc_run_125_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_57_1 : PLift (rest 125 57 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_57_1 : rest 125 57 20 = true := vizMemCalc_run_125_57_1.down
theorem row_125_57 : Rows 125 57 58 := single (bind run_125_57_0 run_125_57_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_34 : PLift (many 126 34 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_34 : many 126 34 2 = true := vizMemCalc_run_126_34.down
theorem row_126_34 : Rows 126 34 36 := block run_126_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_49_0 : PLift (rest 127 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_49_0 : rest 127 49 0 = true := vizMemCalc_run_127_49_0.down
theorem row_127_49 : Rows 127 49 50 := single run_127_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_100_0 : PLift (cut 127 100 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_100_0 : cut 127 100 0 7 = true := vizMemCalc_run_127_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_100_1 : PLift (rest 127 100 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_100_1 : rest 127 100 7 = true := vizMemCalc_run_127_100_1.down
theorem row_127_100 : Rows 127 100 101 := single (bind run_127_100_0 run_127_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_101 : PLift (many 127 101 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_101 : many 127 101 12 = true := vizMemCalc_run_127_101.down
theorem row_127_101 : Rows 127 101 113 := block run_127_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_57_0 : PLift (rest 128 57 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_57_0 : rest 128 57 0 = true := vizMemCalc_run_128_57_0.down
theorem row_128_57 : Rows 128 57 58 := single run_128_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_43_0 : PLift (cut 129 43 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_43_0 : cut 129 43 0 23 = true := vizMemCalc_run_129_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_43_1 : PLift (rest 129 43 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_43_1 : rest 129 43 23 = true := vizMemCalc_run_129_43_1.down
theorem row_129_43 : Rows 129 43 44 := single (bind run_129_43_0 run_129_43_1)


end KTen.SupportBatch
