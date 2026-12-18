import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_18_0 : PLift (rest 16 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_16_18_0 : rest 16 18 0 = true := vizMemCalc_run_16_18_0.down
theorem row_16_18 : Rows 16 18 19 := single run_16_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_22_0 : PLift (cut 19 22 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_22_0 : cut 19 22 0 17 = true := vizMemCalc_run_19_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_22_1 : PLift (rest 19 22 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_22_1 : rest 19 22 17 = true := vizMemCalc_run_19_22_1.down
theorem row_19_22 : Rows 19 22 23 := single (bind run_19_22_0 run_19_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_11_0 : PLift (cut 20 11 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_20_11_0 : cut 20 11 0 5 = true := vizMemCalc_run_20_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_11_1 : PLift (rest 20 11 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_11_1 : rest 20 11 5 = true := vizMemCalc_run_20_11_1.down
theorem row_20_11 : Rows 20 11 12 := single (bind run_20_11_0 run_20_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_16_0 : PLift (cut 27 16 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_16_0 : cut 27 16 0 17 = true := vizMemCalc_run_27_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_16_1 : PLift (cut 27 16 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_16_1 : cut 27 16 17 3 = true := vizMemCalc_run_27_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_16_2 : PLift (cut 27 16 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_16_2 : cut 27 16 20 8 = true := vizMemCalc_run_27_16_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_16_3 : PLift (rest 27 16 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_16_3 : rest 27 16 28 = true := vizMemCalc_run_27_16_3.down
theorem row_27_16 : Rows 27 16 17 := single (bind run_27_16_0 (bind run_27_16_1 (bind run_27_16_2 run_27_16_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_12_0 : PLift (rest 36 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_12_0 : rest 36 12 0 = true := vizMemCalc_run_36_12_0.down
theorem row_36_12 : Rows 36 12 13 := single run_36_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_14_0 : PLift (rest 36 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_14_0 : rest 36 14 0 = true := vizMemCalc_run_36_14_0.down
theorem row_36_14 : Rows 36 14 15 := single run_36_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_39_0 : PLift (cut 36 39 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_39_0 : cut 36 39 0 3 = true := vizMemCalc_run_36_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_39_1 : PLift (rest 36 39 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_39_1 : rest 36 39 3 = true := vizMemCalc_run_36_39_1.down
theorem row_36_39 : Rows 36 39 40 := single (bind run_36_39_0 run_36_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_49_0 : PLift (cut 45 49 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_49_0 : cut 45 49 0 24 = true := vizMemCalc_run_45_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_49_1 : PLift (rest 45 49 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_49_1 : rest 45 49 24 = true := vizMemCalc_run_45_49_1.down
theorem row_45_49 : Rows 45 49 50 := single (bind run_45_49_0 run_45_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_22_0 : PLift (cut 46 22 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_22_0 : cut 46 22 0 28 = true := vizMemCalc_run_46_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_22_1 : PLift (rest 46 22 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_22_1 : rest 46 22 28 = true := vizMemCalc_run_46_22_1.down
theorem row_46_22 : Rows 46 22 23 := single (bind run_46_22_0 run_46_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_37_0 : PLift (cut 46 37 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_37_0 : cut 46 37 0 10 = true := vizMemCalc_run_46_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_37_1 : PLift (cut 46 37 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_37_1 : cut 46 37 10 10 = true := vizMemCalc_run_46_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_37_2 : PLift (cut 46 37 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_37_2 : cut 46 37 20 8 = true := vizMemCalc_run_46_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_37_3 : PLift (cut 46 37 28 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_37_3 : cut 46 37 28 2 = true := vizMemCalc_run_46_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_37_4 : PLift (rest 46 37 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_37_4 : rest 46 37 30 = true := vizMemCalc_run_46_37_4.down
theorem row_46_37 : Rows 46 37 38 := single (bind run_46_37_0 (bind run_46_37_1 (bind run_46_37_2 (bind run_46_37_3 run_46_37_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_42_0 : PLift (cut 47 42 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_42_0 : cut 47 42 0 27 = true := vizMemCalc_run_47_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_42_1 : PLift (rest 47 42 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_42_1 : rest 47 42 27 = true := vizMemCalc_run_47_42_1.down
theorem row_47_42 : Rows 47 42 43 := single (bind run_47_42_0 run_47_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_105 : PLift (many 48 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_105 : many 48 105 2 = true := vizMemCalc_run_48_105.down
theorem row_48_105 : Rows 48 105 107 := block run_48_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_32_0 : PLift (rest 49 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_32_0 : rest 49 32 0 = true := vizMemCalc_run_49_32_0.down
theorem row_49_32 : Rows 49 32 33 := single run_49_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_76_0 : PLift (cut 49 76 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_76_0 : cut 49 76 0 11 = true := vizMemCalc_run_49_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_76_1 : PLift (cut 49 76 11 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_76_1 : cut 49 76 11 9 = true := vizMemCalc_run_49_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_76_2 : PLift (rest 49 76 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_76_2 : rest 49 76 20 = true := vizMemCalc_run_49_76_2.down
theorem row_49_76 : Rows 49 76 77 := single (bind run_49_76_0 (bind run_49_76_1 run_49_76_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_71_0 : PLift (cut 50 71 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_71_0 : cut 50 71 0 10 = true := vizMemCalc_run_50_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_71_1 : PLift (cut 50 71 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_71_1 : cut 50 71 10 4 = true := vizMemCalc_run_50_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_71_2 : PLift (rest 50 71 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_71_2 : rest 50 71 14 = true := vizMemCalc_run_50_71_2.down
theorem row_50_71 : Rows 50 71 72 := single (bind run_50_71_0 (bind run_50_71_1 run_50_71_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_19_0 : PLift (rest 51 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_19_0 : rest 51 19 0 = true := vizMemCalc_run_51_19_0.down
theorem row_51_19 : Rows 51 19 20 := single run_51_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_98_0 : PLift (rest 51 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_98_0 : rest 51 98 0 = true := vizMemCalc_run_51_98_0.down
theorem row_51_98 : Rows 51 98 99 := single run_51_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_5_0 : PLift (cut 52 5 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_5_0 : cut 52 5 0 29 = true := vizMemCalc_run_52_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_5_1 : PLift (rest 52 5 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_5_1 : rest 52 5 29 = true := vizMemCalc_run_52_5_1.down
theorem row_52_5 : Rows 52 5 6 := single (bind run_52_5_0 run_52_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_11_0 : PLift (cut 52 11 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_11_0 : cut 52 11 0 28 = true := vizMemCalc_run_52_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_11_1 : PLift (rest 52 11 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_11_1 : rest 52 11 28 = true := vizMemCalc_run_52_11_1.down
theorem row_52_11 : Rows 52 11 12 := single (bind run_52_11_0 run_52_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_54_0 : PLift (cut 52 54 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_54_0 : cut 52 54 0 11 = true := vizMemCalc_run_52_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_54_1 : PLift (cut 52 54 11 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_54_1 : cut 52 54 11 13 = true := vizMemCalc_run_52_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_54_2 : PLift (cut 52 54 24 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_54_2 : cut 52 54 24 12 = true := vizMemCalc_run_52_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_54_3 : PLift (rest 52 54 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_54_3 : rest 52 54 36 = true := vizMemCalc_run_52_54_3.down
theorem row_52_54 : Rows 52 54 55 := single (bind run_52_54_0 (bind run_52_54_1 (bind run_52_54_2 run_52_54_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_2_0 : PLift (cut 54 2 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_2_0 : cut 54 2 0 6 = true := vizMemCalc_run_54_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_2_1 : PLift (cut 54 2 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_2_1 : cut 54 2 6 2 = true := vizMemCalc_run_54_2_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_2_2 : PLift (rest 54 2 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_2_2 : rest 54 2 8 = true := vizMemCalc_run_54_2_2.down
theorem row_54_2 : Rows 54 2 3 := single (bind run_54_2_0 (bind run_54_2_1 run_54_2_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_24_0 : PLift (rest 54 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_24_0 : rest 54 24 0 = true := vizMemCalc_run_54_24_0.down
theorem row_54_24 : Rows 54 24 25 := single run_54_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_73 : PLift (many 54 73 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_73 : many 54 73 2 = true := vizMemCalc_run_54_73.down
theorem row_54_73 : Rows 54 73 75 := block run_54_73

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_86_0 : PLift (cut 55 86 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_86_0 : cut 55 86 0 7 = true := vizMemCalc_run_55_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_86_1 : PLift (rest 55 86 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_86_1 : rest 55 86 7 = true := vizMemCalc_run_55_86_1.down
theorem row_55_86 : Rows 55 86 87 := single (bind run_55_86_0 run_55_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_86_0 : PLift (cut 58 86 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_86_0 : cut 58 86 0 8 = true := vizMemCalc_run_58_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_86_1 : PLift (rest 58 86 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_86_1 : rest 58 86 8 = true := vizMemCalc_run_58_86_1.down
theorem row_58_86 : Rows 58 86 87 := single (bind run_58_86_0 run_58_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_71_0 : PLift (cut 59 71 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_71_0 : cut 59 71 0 7 = true := vizMemCalc_run_59_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_71_1 : PLift (cut 59 71 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_71_1 : cut 59 71 7 8 = true := vizMemCalc_run_59_71_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_71_2 : PLift (rest 59 71 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_71_2 : rest 59 71 15 = true := vizMemCalc_run_59_71_2.down
theorem row_59_71 : Rows 59 71 72 := single (bind run_59_71_0 (bind run_59_71_1 run_59_71_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_120_0 : PLift (cut 59 120 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_120_0 : cut 59 120 0 10 = true := vizMemCalc_run_59_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_120_1 : PLift (rest 59 120 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_120_1 : rest 59 120 10 = true := vizMemCalc_run_59_120_1.down
theorem row_59_120 : Rows 59 120 121 := single (bind run_59_120_0 run_59_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_90 : PLift (many 69 90 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_90 : many 69 90 7 = true := vizMemCalc_run_69_90.down
theorem row_69_90 : Rows 69 90 97 := block run_69_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_25_0 : PLift (cut 70 25 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_25_0 : cut 70 25 0 24 = true := vizMemCalc_run_70_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_25_1 : PLift (rest 70 25 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_25_1 : rest 70 25 24 = true := vizMemCalc_run_70_25_1.down
theorem row_70_25 : Rows 70 25 26 := single (bind run_70_25_0 run_70_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_98_0 : PLift (rest 70 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_98_0 : rest 70 98 0 = true := vizMemCalc_run_70_98_0.down
theorem row_70_98 : Rows 70 98 99 := single run_70_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_53_0 : PLift (cut 71 53 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_53_0 : cut 71 53 0 13 = true := vizMemCalc_run_71_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_53_1 : PLift (cut 71 53 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_53_1 : cut 71 53 13 10 = true := vizMemCalc_run_71_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_53_2 : PLift (rest 71 53 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_53_2 : rest 71 53 23 = true := vizMemCalc_run_71_53_2.down
theorem row_71_53 : Rows 71 53 54 := single (bind run_71_53_0 (bind run_71_53_1 run_71_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_91_0 : PLift (rest 71 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_91_0 : rest 71 91 0 = true := vizMemCalc_run_71_91_0.down
theorem row_71_91 : Rows 71 91 92 := single run_71_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_52_0 : PLift (cut 72 52 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_52_0 : cut 72 52 0 16 = true := vizMemCalc_run_72_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_52_1 : PLift (cut 72 52 16 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_52_1 : cut 72 52 16 9 = true := vizMemCalc_run_72_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_52_2 : PLift (cut 72 52 25 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_52_2 : cut 72 52 25 12 = true := vizMemCalc_run_72_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_52_3 : PLift (cut 72 52 37 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_52_3 : cut 72 52 37 3 = true := vizMemCalc_run_72_52_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_52_4 : PLift (rest 72 52 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_52_4 : rest 72 52 40 = true := vizMemCalc_run_72_52_4.down
theorem row_72_52 : Rows 72 52 53 := single (bind run_72_52_0 (bind run_72_52_1 (bind run_72_52_2 (bind run_72_52_3 run_72_52_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_61_0 : PLift (cut 73 61 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_61_0 : cut 73 61 0 21 = true := vizMemCalc_run_73_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_61_1 : PLift (cut 73 61 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_61_1 : cut 73 61 21 6 = true := vizMemCalc_run_73_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_61_2 : PLift (cut 73 61 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_61_2 : cut 73 61 27 13 = true := vizMemCalc_run_73_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_61_3 : PLift (rest 73 61 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_61_3 : rest 73 61 40 = true := vizMemCalc_run_73_61_3.down
theorem row_73_61 : Rows 73 61 62 := single (bind run_73_61_0 (bind run_73_61_1 (bind run_73_61_2 run_73_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_68_0 : PLift (rest 73 68 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_68_0 : rest 73 68 0 = true := vizMemCalc_run_73_68_0.down
theorem row_73_68 : Rows 73 68 69 := single run_73_68_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_72_0 : PLift (cut 73 72 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_72_0 : cut 73 72 0 5 = true := vizMemCalc_run_73_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_72_1 : PLift (cut 73 72 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_72_1 : cut 73 72 5 4 = true := vizMemCalc_run_73_72_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_72_2 : PLift (rest 73 72 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_72_2 : rest 73 72 9 = true := vizMemCalc_run_73_72_2.down
theorem row_73_72 : Rows 73 72 73 := single (bind run_73_72_0 (bind run_73_72_1 run_73_72_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_121_0 : PLift (cut 73 121 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_121_0 : cut 73 121 0 7 = true := vizMemCalc_run_73_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_121_1 : PLift (cut 73 121 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_121_1 : cut 73 121 7 5 = true := vizMemCalc_run_73_121_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_121_2 : PLift (rest 73 121 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_121_2 : rest 73 121 12 = true := vizMemCalc_run_73_121_2.down
theorem row_73_121 : Rows 73 121 122 := single (bind run_73_121_0 (bind run_73_121_1 run_73_121_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_123_0 : PLift (cut 73 123 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_123_0 : cut 73 123 0 3 = true := vizMemCalc_run_73_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_123_1 : PLift (cut 73 123 3 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_123_1 : cut 73 123 3 5 = true := vizMemCalc_run_73_123_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_123_2 : PLift (rest 73 123 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_123_2 : rest 73 123 8 = true := vizMemCalc_run_73_123_2.down
theorem row_73_123 : Rows 73 123 124 := single (bind run_73_123_0 (bind run_73_123_1 run_73_123_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_0 : PLift (cut 75 75 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_75_0 : cut 75 75 0 1 = true := vizMemCalc_run_75_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_1 : PLift (cut 75 75 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_75_1 : cut 75 75 1 3 = true := vizMemCalc_run_75_75_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_2 : PLift (cut 75 75 4 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_75_2 : cut 75 75 4 6 = true := vizMemCalc_run_75_75_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_3 : PLift (cut 75 75 10 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_75_3 : cut 75 75 10 1 = true := vizMemCalc_run_75_75_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_4 : PLift (cut 75 75 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_75_4 : cut 75 75 11 2 = true := vizMemCalc_run_75_75_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_75_5 : PLift (rest 75 75 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_75_5 : rest 75 75 13 = true := vizMemCalc_run_75_75_5.down
theorem row_75_75 : Rows 75 75 76 := single (bind run_75_75_0 (bind run_75_75_1 (bind run_75_75_2 (bind run_75_75_3 (bind run_75_75_4 run_75_75_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_101 : PLift (many 75 101 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_101 : many 75 101 2 = true := vizMemCalc_run_75_101.down
theorem row_75_101 : Rows 75 101 103 := block run_75_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_46_0 : PLift (cut 76 46 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_46_0 : cut 76 46 0 11 = true := vizMemCalc_run_76_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_46_1 : PLift (cut 76 46 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_46_1 : cut 76 46 11 14 = true := vizMemCalc_run_76_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_46_2 : PLift (cut 76 46 25 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_46_2 : cut 76 46 25 15 = true := vizMemCalc_run_76_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_46_3 : PLift (rest 76 46 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_46_3 : rest 76 46 40 = true := vizMemCalc_run_76_46_3.down
theorem row_76_46 : Rows 76 46 47 := single (bind run_76_46_0 (bind run_76_46_1 (bind run_76_46_2 run_76_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_74_0 : PLift (cut 76 74 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_74_0 : cut 76 74 0 21 = true := vizMemCalc_run_76_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_74_1 : PLift (rest 76 74 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_74_1 : rest 76 74 21 = true := vizMemCalc_run_76_74_1.down
theorem row_76_74 : Rows 76 74 75 := single (bind run_76_74_0 run_76_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_0 : PLift (cut 76 84 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_0 : cut 76 84 0 7 = true := vizMemCalc_run_76_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_1 : PLift (cut 76 84 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_1 : cut 76 84 7 3 = true := vizMemCalc_run_76_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_2 : PLift (cut 76 84 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_2 : cut 76 84 10 3 = true := vizMemCalc_run_76_84_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_3 : PLift (cut 76 84 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_3 : cut 76 84 13 5 = true := vizMemCalc_run_76_84_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_4 : PLift (cut 76 84 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_4 : cut 76 84 18 2 = true := vizMemCalc_run_76_84_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_5 : PLift (cut 76 84 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_5 : cut 76 84 20 2 = true := vizMemCalc_run_76_84_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_6 : PLift (cut 76 84 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_84_6 : cut 76 84 22 3 = true := vizMemCalc_run_76_84_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_84_7 : PLift (rest 76 84 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_84_7 : rest 76 84 25 = true := vizMemCalc_run_76_84_7.down
theorem row_76_84 : Rows 76 84 85 := single (bind run_76_84_0 (bind run_76_84_1 (bind run_76_84_2 (bind run_76_84_3 (bind run_76_84_4 (bind run_76_84_5 (bind run_76_84_6 run_76_84_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_51_0 : PLift (cut 80 51 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_51_0 : cut 80 51 0 8 = true := vizMemCalc_run_80_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_51_1 : PLift (cut 80 51 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_51_1 : cut 80 51 8 4 = true := vizMemCalc_run_80_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_51_2 : PLift (cut 80 51 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_51_2 : cut 80 51 12 6 = true := vizMemCalc_run_80_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_51_3 : PLift (cut 80 51 18 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_51_3 : cut 80 51 18 12 = true := vizMemCalc_run_80_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_51_4 : PLift (rest 80 51 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_51_4 : rest 80 51 30 = true := vizMemCalc_run_80_51_4.down
theorem row_80_51 : Rows 80 51 52 := single (bind run_80_51_0 (bind run_80_51_1 (bind run_80_51_2 (bind run_80_51_3 run_80_51_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_27 : PLift (many 81 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_27 : many 81 27 2 = true := vizMemCalc_run_81_27.down
theorem row_81_27 : Rows 81 27 29 := block run_81_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_83_0 : PLift (rest 81 83 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_83_0 : rest 81 83 0 = true := vizMemCalc_run_81_83_0.down
theorem row_81_83 : Rows 81 83 84 := single run_81_83_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_15_0 : PLift (cut 85 15 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_15_0 : cut 85 15 0 9 = true := vizMemCalc_run_85_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_15_1 : PLift (cut 85 15 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_15_1 : cut 85 15 9 2 = true := vizMemCalc_run_85_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_15_2 : PLift (cut 85 15 11 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_15_2 : cut 85 15 11 2 = true := vizMemCalc_run_85_15_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_15_3 : PLift (cut 85 15 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_15_3 : cut 85 15 13 1 = true := vizMemCalc_run_85_15_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_15_4 : PLift (rest 85 15 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_15_4 : rest 85 15 14 = true := vizMemCalc_run_85_15_4.down
theorem row_85_15 : Rows 85 15 16 := single (bind run_85_15_0 (bind run_85_15_1 (bind run_85_15_2 (bind run_85_15_3 run_85_15_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_22_0 : PLift (cut 85 22 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_22_0 : cut 85 22 0 9 = true := vizMemCalc_run_85_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_22_1 : PLift (rest 85 22 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_22_1 : rest 85 22 9 = true := vizMemCalc_run_85_22_1.down
theorem row_85_22 : Rows 85 22 23 := single (bind run_85_22_0 run_85_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_50_0 : PLift (rest 86 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_50_0 : rest 86 50 0 = true := vizMemCalc_run_86_50_0.down
theorem row_86_50 : Rows 86 50 51 := single run_86_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_15_0 : PLift (rest 88 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_15_0 : rest 88 15 0 = true := vizMemCalc_run_88_15_0.down
theorem row_88_15 : Rows 88 15 16 := single run_88_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_28_0 : PLift (cut 88 28 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_28_0 : cut 88 28 0 40 = true := vizMemCalc_run_88_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_28_1 : PLift (rest 88 28 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_28_1 : rest 88 28 40 = true := vizMemCalc_run_88_28_1.down
theorem row_88_28 : Rows 88 28 29 := single (bind run_88_28_0 run_88_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_0 : PLift (cut 88 52 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_0 : cut 88 52 0 11 = true := vizMemCalc_run_88_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_1 : PLift (cut 88 52 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_1 : cut 88 52 11 5 = true := vizMemCalc_run_88_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_2 : PLift (cut 88 52 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_2 : cut 88 52 16 4 = true := vizMemCalc_run_88_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_3 : PLift (cut 88 52 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_3 : cut 88 52 20 2 = true := vizMemCalc_run_88_52_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_4 : PLift (cut 88 52 22 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_4 : cut 88 52 22 12 = true := vizMemCalc_run_88_52_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_5 : PLift (cut 88 52 34 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_52_5 : cut 88 52 34 7 = true := vizMemCalc_run_88_52_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_52_6 : PLift (rest 88 52 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_52_6 : rest 88 52 41 = true := vizMemCalc_run_88_52_6.down
theorem row_88_52 : Rows 88 52 53 := single (bind run_88_52_0 (bind run_88_52_1 (bind run_88_52_2 (bind run_88_52_3 (bind run_88_52_4 (bind run_88_52_5 run_88_52_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_96_0 : PLift (cut 88 96 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_96_0 : cut 88 96 0 7 = true := vizMemCalc_run_88_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_96_1 : PLift (rest 88 96 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_96_1 : rest 88 96 7 = true := vizMemCalc_run_88_96_1.down
theorem row_88_96 : Rows 88 96 97 := single (bind run_88_96_0 run_88_96_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_12_0 : PLift (cut 89 12 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_12_0 : cut 89 12 0 12 = true := vizMemCalc_run_89_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_12_1 : PLift (rest 89 12 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_12_1 : rest 89 12 12 = true := vizMemCalc_run_89_12_1.down
theorem row_89_12 : Rows 89 12 13 := single (bind run_89_12_0 run_89_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_14_0 : PLift (cut 89 14 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_14_0 : cut 89 14 0 15 = true := vizMemCalc_run_89_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_14_1 : PLift (rest 89 14 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_14_1 : rest 89 14 15 = true := vizMemCalc_run_89_14_1.down
theorem row_89_14 : Rows 89 14 15 := single (bind run_89_14_0 run_89_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_99 : PLift (many 90 99 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_99 : many 90 99 3 = true := vizMemCalc_run_90_99.down
theorem row_90_99 : Rows 90 99 102 := block run_90_99

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_133 : PLift (many 90 133 32 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_90_133 : many 90 133 32 = true := vizMemCalc_run_90_133.down
theorem row_90_133 : Rows 90 133 165 := block run_90_133

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_2_0 : PLift (rest 98 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_2_0 : rest 98 2 0 = true := vizMemCalc_run_98_2_0.down
theorem row_98_2 : Rows 98 2 3 := single run_98_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_38_0 : PLift (rest 98 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_38_0 : rest 98 38 0 = true := vizMemCalc_run_98_38_0.down
theorem row_98_38 : Rows 98 38 39 := single run_98_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_9_0 : PLift (cut 103 9 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_9_0 : cut 103 9 0 8 = true := vizMemCalc_run_103_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_9_1 : PLift (rest 103 9 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_9_1 : rest 103 9 8 = true := vizMemCalc_run_103_9_1.down
theorem row_103_9 : Rows 103 9 10 := single (bind run_103_9_0 run_103_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_81_0 : PLift (cut 103 81 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_81_0 : cut 103 81 0 6 = true := vizMemCalc_run_103_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_81_1 : PLift (rest 103 81 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_81_1 : rest 103 81 6 = true := vizMemCalc_run_103_81_1.down
theorem row_103_81 : Rows 103 81 82 := single (bind run_103_81_0 run_103_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_93_0 : PLift (rest 103 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_93_0 : rest 103 93 0 = true := vizMemCalc_run_103_93_0.down
theorem row_103_93 : Rows 103 93 94 := single run_103_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_24 : PLift (many 109 24 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_24 : many 109 24 3 = true := vizMemCalc_run_109_24.down
theorem row_109_24 : Rows 109 24 27 := block run_109_24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_13 : PLift (many 115 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_13 : many 115 13 2 = true := vizMemCalc_run_115_13.down
theorem row_115_13 : Rows 115 13 15 := block run_115_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_10_0 : PLift (cut 118 10 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_10_0 : cut 118 10 0 8 = true := vizMemCalc_run_118_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_10_1 : PLift (cut 118 10 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_10_1 : cut 118 10 8 9 = true := vizMemCalc_run_118_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_10_2 : PLift (rest 118 10 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_10_2 : rest 118 10 17 = true := vizMemCalc_run_118_10_2.down
theorem row_118_10 : Rows 118 10 11 := single (bind run_118_10_0 (bind run_118_10_1 run_118_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_107_0 : PLift (cut 118 107 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_107_0 : cut 118 107 0 8 = true := vizMemCalc_run_118_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_107_1 : PLift (rest 118 107 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_107_1 : rest 118 107 8 = true := vizMemCalc_run_118_107_1.down
theorem row_118_107 : Rows 118 107 108 := single (bind run_118_107_0 run_118_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_87_0 : PLift (cut 119 87 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_87_0 : cut 119 87 0 5 = true := vizMemCalc_run_119_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_87_1 : PLift (cut 119 87 5 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_87_1 : cut 119 87 5 15 = true := vizMemCalc_run_119_87_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_87_2 : PLift (rest 119 87 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_87_2 : rest 119 87 20 = true := vizMemCalc_run_119_87_2.down
theorem row_119_87 : Rows 119 87 88 := single (bind run_119_87_0 (bind run_119_87_1 run_119_87_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_2 : PLift (many 121 2 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_2 : many 121 2 3 = true := vizMemCalc_run_121_2.down
theorem row_121_2 : Rows 121 2 5 := block run_121_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_51_0 : PLift (cut 122 51 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_51_0 : cut 122 51 0 25 = true := vizMemCalc_run_122_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_51_1 : PLift (rest 122 51 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_51_1 : rest 122 51 25 = true := vizMemCalc_run_122_51_1.down
theorem row_122_51 : Rows 122 51 52 := single (bind run_122_51_0 run_122_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_24_0 : PLift (rest 124 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_24_0 : rest 124 24 0 = true := vizMemCalc_run_124_24_0.down
theorem row_124_24 : Rows 124 24 25 := single run_124_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_7_0 : PLift (cut 125 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_7_0 : cut 125 7 0 4 = true := vizMemCalc_run_125_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_7_1 : PLift (cut 125 7 4 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_7_1 : cut 125 7 4 11 = true := vizMemCalc_run_125_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_7_2 : PLift (rest 125 7 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_7_2 : rest 125 7 15 = true := vizMemCalc_run_125_7_2.down
theorem row_125_7 : Rows 125 7 8 := single (bind run_125_7_0 (bind run_125_7_1 run_125_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_34_0 : PLift (cut 125 34 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_34_0 : cut 125 34 0 13 = true := vizMemCalc_run_125_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_34_1 : PLift (cut 125 34 13 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_34_1 : cut 125 34 13 16 = true := vizMemCalc_run_125_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_34_2 : PLift (cut 125 34 29 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_34_2 : cut 125 34 29 10 = true := vizMemCalc_run_125_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_34_3 : PLift (rest 125 34 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_34_3 : rest 125 34 39 = true := vizMemCalc_run_125_34_3.down
theorem row_125_34 : Rows 125 34 35 := single (bind run_125_34_0 (bind run_125_34_1 (bind run_125_34_2 run_125_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_85_0 : PLift (cut 125 85 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_85_0 : cut 125 85 0 6 = true := vizMemCalc_run_125_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_85_1 : PLift (cut 125 85 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_85_1 : cut 125 85 6 7 = true := vizMemCalc_run_125_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_85_2 : PLift (rest 125 85 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_85_2 : rest 125 85 13 = true := vizMemCalc_run_125_85_2.down
theorem row_125_85 : Rows 125 85 86 := single (bind run_125_85_0 (bind run_125_85_1 run_125_85_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_23 : PLift (many 126 23 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_23 : many 126 23 2 = true := vizMemCalc_run_126_23.down
theorem row_126_23 : Rows 126 23 25 := block run_126_23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_44_0 : PLift (cut 127 44 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_44_0 : cut 127 44 0 6 = true := vizMemCalc_run_127_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_44_1 : PLift (rest 127 44 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_44_1 : rest 127 44 6 = true := vizMemCalc_run_127_44_1.down
theorem row_127_44 : Rows 127 44 45 := single (bind run_127_44_0 run_127_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_43_0 : PLift (rest 128 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_43_0 : rest 128 43 0 = true := vizMemCalc_run_128_43_0.down
theorem row_128_43 : Rows 128 43 44 := single run_128_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_48 : PLift (many 128 48 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_48 : many 128 48 2 = true := vizMemCalc_run_128_48.down
theorem row_128_48 : Rows 128 48 50 := block run_128_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_24_0 : PLift (rest 130 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_24_0 : rest 130 24 0 = true := vizMemCalc_run_130_24_0.down
theorem row_130_24 : Rows 130 24 25 := single run_130_24_0


end KTen.SupportBatch
