import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_22 : PLift (many 20 22 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_22 : many 20 22 3 = true := vizMemCalc_run_20_22.down
theorem row_20_22 : Rows 20 22 25 := block run_20_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_37 : PLift (many 20 37 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_37 : many 20 37 3 = true := vizMemCalc_run_20_37.down
theorem row_20_37 : Rows 20 37 40 := block run_20_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_25_0 : PLift (rest 21 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_25_0 : rest 21 25 0 = true := vizMemCalc_run_21_25_0.down
theorem row_21_25 : Rows 21 25 26 := single run_21_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_3_0 : PLift (cut 28 3 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_3_0 : cut 28 3 0 12 = true := vizMemCalc_run_28_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_3_1 : PLift (rest 28 3 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_3_1 : rest 28 3 12 = true := vizMemCalc_run_28_3_1.down
theorem row_28_3 : Rows 28 3 4 := single (bind run_28_3_0 run_28_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_17_0 : PLift (cut 28 17 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_17_0 : cut 28 17 0 15 = true := vizMemCalc_run_28_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_17_1 : PLift (cut 28 17 15 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_17_1 : cut 28 17 15 1 = true := vizMemCalc_run_28_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_17_2 : PLift (cut 28 17 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_17_2 : cut 28 17 16 11 = true := vizMemCalc_run_28_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_17_3 : PLift (cut 28 17 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_17_3 : cut 28 17 27 3 = true := vizMemCalc_run_28_17_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_17_4 : PLift (rest 28 17 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_17_4 : rest 28 17 30 = true := vizMemCalc_run_28_17_4.down
theorem row_28_17 : Rows 28 17 18 := single (bind run_28_17_0 (bind run_28_17_1 (bind run_28_17_2 (bind run_28_17_3 run_28_17_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_19_0 : PLift (cut 37 19 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_19_0 : cut 37 19 0 16 = true := vizMemCalc_run_37_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_19_1 : PLift (cut 37 19 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_19_1 : cut 37 19 16 6 = true := vizMemCalc_run_37_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_19_2 : PLift (rest 37 19 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_19_2 : rest 37 19 22 = true := vizMemCalc_run_37_19_2.down
theorem row_37_19 : Rows 37 19 20 := single (bind run_37_19_0 (bind run_37_19_1 run_37_19_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_12_0 : PLift (cut 38 12 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_12_0 : cut 38 12 0 11 = true := vizMemCalc_run_38_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_12_1 : PLift (rest 38 12 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_12_1 : rest 38 12 11 = true := vizMemCalc_run_38_12_1.down
theorem row_38_12 : Rows 38 12 13 := single (bind run_38_12_0 run_38_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_10_0 : PLift (rest 40 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_40_10_0 : rest 40 10 0 = true := vizMemCalc_run_40_10_0.down
theorem row_40_10 : Rows 40 10 11 := single run_40_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_42_0 : PLift (many 42 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_42_0 : many 42 0 5 = true := vizMemCalc_run_42_0.down
theorem row_42_0 : Rows 42 0 5 := block run_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_22_0 : PLift (cut 45 22 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_22_0 : cut 45 22 0 14 = true := vizMemCalc_run_45_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_22_1 : PLift (cut 45 22 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_22_1 : cut 45 22 14 7 = true := vizMemCalc_run_45_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_22_2 : PLift (cut 45 22 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_22_2 : cut 45 22 21 7 = true := vizMemCalc_run_45_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_22_3 : PLift (rest 45 22 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_22_3 : rest 45 22 28 = true := vizMemCalc_run_45_22_3.down
theorem row_45_22 : Rows 45 22 23 := single (bind run_45_22_0 (bind run_45_22_1 (bind run_45_22_2 run_45_22_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_88_0 : PLift (rest 45 88 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_88_0 : rest 45 88 0 = true := vizMemCalc_run_45_88_0.down
theorem row_45_88 : Rows 45 88 89 := single run_45_88_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_1_0 : PLift (cut 48 1 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_1_0 : cut 48 1 0 20 = true := vizMemCalc_run_48_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_1_1 : PLift (rest 48 1 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_1_1 : rest 48 1 20 = true := vizMemCalc_run_48_1_1.down
theorem row_48_1 : Rows 48 1 2 := single (bind run_48_1_0 run_48_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_121 : PLift (many 48 121 19 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_121 : many 48 121 19 = true := vizMemCalc_run_48_121.down
theorem row_48_121 : Rows 48 121 140 := block run_48_121

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_22_0 : PLift (cut 49 22 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_22_0 : cut 49 22 0 26 = true := vizMemCalc_run_49_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_22_1 : PLift (rest 49 22 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_22_1 : rest 49 22 26 = true := vizMemCalc_run_49_22_1.down
theorem row_49_22 : Rows 49 22 23 := single (bind run_49_22_0 run_49_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_59_0 : PLift (rest 49 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_59_0 : rest 49 59 0 = true := vizMemCalc_run_49_59_0.down
theorem row_49_59 : Rows 49 59 60 := single run_49_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_94_0 : PLift (rest 49 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_94_0 : rest 49 94 0 = true := vizMemCalc_run_49_94_0.down
theorem row_49_94 : Rows 49 94 95 := single run_49_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_0 : PLift (cut 50 48 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_0 : cut 50 48 0 5 = true := vizMemCalc_run_50_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_1 : PLift (cut 50 48 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_1 : cut 50 48 5 3 = true := vizMemCalc_run_50_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_2 : PLift (cut 50 48 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_2 : cut 50 48 8 6 = true := vizMemCalc_run_50_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_3 : PLift (cut 50 48 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_3 : cut 50 48 14 2 = true := vizMemCalc_run_50_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_4 : PLift (cut 50 48 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_4 : cut 50 48 16 7 = true := vizMemCalc_run_50_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_5 : PLift (cut 50 48 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_5 : cut 50 48 23 5 = true := vizMemCalc_run_50_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_6 : PLift (cut 50 48 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_6 : cut 50 48 28 4 = true := vizMemCalc_run_50_48_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_7 : PLift (cut 50 48 32 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_7 : cut 50 48 32 2 = true := vizMemCalc_run_50_48_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_8 : PLift (cut 50 48 34 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_8 : cut 50 48 34 7 = true := vizMemCalc_run_50_48_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_9 : PLift (cut 50 48 41 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_48_9 : cut 50 48 41 1 = true := vizMemCalc_run_50_48_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_48_10 : PLift (rest 50 48 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_48_10 : rest 50 48 42 = true := vizMemCalc_run_50_48_10.down
theorem row_50_48 : Rows 50 48 49 := single (bind run_50_48_0 (bind run_50_48_1 (bind run_50_48_2 (bind run_50_48_3 (bind run_50_48_4 (bind run_50_48_5 (bind run_50_48_6 (bind run_50_48_7 (bind run_50_48_8 (bind run_50_48_9 run_50_48_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_0 : PLift (cut 50 53 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_53_0 : cut 50 53 0 13 = true := vizMemCalc_run_50_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_1 : PLift (cut 50 53 13 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_53_1 : cut 50 53 13 8 = true := vizMemCalc_run_50_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_2 : PLift (cut 50 53 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_53_2 : cut 50 53 21 8 = true := vizMemCalc_run_50_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_3 : PLift (cut 50 53 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_53_3 : cut 50 53 29 8 = true := vizMemCalc_run_50_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_4 : PLift (cut 50 53 37 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_53_4 : cut 50 53 37 4 = true := vizMemCalc_run_50_53_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_53_5 : PLift (rest 50 53 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_53_5 : rest 50 53 41 = true := vizMemCalc_run_50_53_5.down
theorem row_50_53 : Rows 50 53 54 := single (bind run_50_53_0 (bind run_50_53_1 (bind run_50_53_2 (bind run_50_53_3 (bind run_50_53_4 run_50_53_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_131 : PLift (many 50 131 28 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_131 : many 50 131 28 = true := vizMemCalc_run_50_131.down
theorem row_50_131 : Rows 50 131 159 := block run_50_131

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_4 : PLift (many 51 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_4 : many 51 4 3 = true := vizMemCalc_run_51_4.down
theorem row_51_4 : Rows 51 4 7 := block run_51_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_81_0 : PLift (cut 51 81 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_81_0 : cut 51 81 0 13 = true := vizMemCalc_run_51_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_81_1 : PLift (cut 51 81 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_81_1 : cut 51 81 13 10 = true := vizMemCalc_run_51_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_81_2 : PLift (rest 51 81 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_81_2 : rest 51 81 23 = true := vizMemCalc_run_51_81_2.down
theorem row_51_81 : Rows 51 81 82 := single (bind run_51_81_0 (bind run_51_81_1 run_51_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_63_0 : PLift (cut 55 63 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_63_0 : cut 55 63 0 8 = true := vizMemCalc_run_55_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_63_1 : PLift (rest 55 63 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_63_1 : rest 55 63 8 = true := vizMemCalc_run_55_63_1.down
theorem row_55_63 : Rows 55 63 64 := single (bind run_55_63_0 run_55_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_78_0 : PLift (cut 55 78 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_78_0 : cut 55 78 0 9 = true := vizMemCalc_run_55_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_78_1 : PLift (cut 55 78 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_78_1 : cut 55 78 9 4 = true := vizMemCalc_run_55_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_78_2 : PLift (cut 55 78 13 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_78_2 : cut 55 78 13 11 = true := vizMemCalc_run_55_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_78_3 : PLift (rest 55 78 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_78_3 : rest 55 78 24 = true := vizMemCalc_run_55_78_3.down
theorem row_55_78 : Rows 55 78 79 := single (bind run_55_78_0 (bind run_55_78_1 (bind run_55_78_2 run_55_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_16 : PLift (many 62 16 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_16 : many 62 16 5 = true := vizMemCalc_run_62_16.down
theorem row_62_16 : Rows 62 16 21 := block run_62_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_17 : PLift (many 65 17 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_17 : many 65 17 3 = true := vizMemCalc_run_65_17.down
theorem row_65_17 : Rows 65 17 20 := block run_65_17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_11 : PLift (many 68 11 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_11 : many 68 11 3 = true := vizMemCalc_run_68_11.down
theorem row_68_11 : Rows 68 11 14 := block run_68_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_44 : PLift (many 68 44 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_44 : many 68 44 3 = true := vizMemCalc_run_68_44.down
theorem row_68_44 : Rows 68 44 47 := block run_68_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_35_0 : PLift (cut 69 35 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_35_0 : cut 69 35 0 10 = true := vizMemCalc_run_69_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_35_1 : PLift (cut 69 35 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_35_1 : cut 69 35 10 6 = true := vizMemCalc_run_69_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_35_2 : PLift (cut 69 35 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_35_2 : cut 69 35 16 5 = true := vizMemCalc_run_69_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_35_3 : PLift (cut 69 35 21 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_35_3 : cut 69 35 21 10 = true := vizMemCalc_run_69_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_35_4 : PLift (rest 69 35 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_35_4 : rest 69 35 31 = true := vizMemCalc_run_69_35_4.down
theorem row_69_35 : Rows 69 35 36 := single (bind run_69_35_0 (bind run_69_35_1 (bind run_69_35_2 (bind run_69_35_3 run_69_35_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_53_0 : PLift (rest 69 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_53_0 : rest 69 53 0 = true := vizMemCalc_run_69_53_0.down
theorem row_69_53 : Rows 69 53 54 := single run_69_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_98 : PLift (many 69 98 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_98 : many 69 98 2 = true := vizMemCalc_run_69_98.down
theorem row_69_98 : Rows 69 98 100 := block run_69_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_19_0 : PLift (rest 71 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_19_0 : rest 71 19 0 = true := vizMemCalc_run_71_19_0.down
theorem row_71_19 : Rows 71 19 20 := single run_71_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_0 : PLift (cut 71 57 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_57_0 : cut 71 57 0 4 = true := vizMemCalc_run_71_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_1 : PLift (cut 71 57 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_57_1 : cut 71 57 4 4 = true := vizMemCalc_run_71_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_2 : PLift (cut 71 57 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_57_2 : cut 71 57 8 9 = true := vizMemCalc_run_71_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_3 : PLift (cut 71 57 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_57_3 : cut 71 57 17 6 = true := vizMemCalc_run_71_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_4 : PLift (cut 71 57 23 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_57_4 : cut 71 57 23 10 = true := vizMemCalc_run_71_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_57_5 : PLift (rest 71 57 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_57_5 : rest 71 57 33 = true := vizMemCalc_run_71_57_5.down
theorem row_71_57 : Rows 71 57 58 := single (bind run_71_57_0 (bind run_71_57_1 (bind run_71_57_2 (bind run_71_57_3 (bind run_71_57_4 run_71_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_76_0 : PLift (cut 71 76 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_76_0 : cut 71 76 0 11 = true := vizMemCalc_run_71_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_76_1 : PLift (cut 71 76 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_76_1 : cut 71 76 11 5 = true := vizMemCalc_run_71_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_76_2 : PLift (rest 71 76 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_76_2 : rest 71 76 16 = true := vizMemCalc_run_71_76_2.down
theorem row_71_76 : Rows 71 76 77 := single (bind run_71_76_0 (bind run_71_76_1 run_71_76_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_105_0 : PLift (rest 71 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_105_0 : rest 71 105 0 = true := vizMemCalc_run_71_105_0.down
theorem row_71_105 : Rows 71 105 106 := single run_71_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_36_0 : PLift (cut 72 36 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_36_0 : cut 72 36 0 11 = true := vizMemCalc_run_72_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_36_1 : PLift (cut 72 36 11 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_36_1 : cut 72 36 11 14 = true := vizMemCalc_run_72_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_36_2 : PLift (cut 72 36 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_36_2 : cut 72 36 25 13 = true := vizMemCalc_run_72_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_36_3 : PLift (rest 72 36 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_36_3 : rest 72 36 38 = true := vizMemCalc_run_72_36_3.down
theorem row_72_36 : Rows 72 36 37 := single (bind run_72_36_0 (bind run_72_36_1 (bind run_72_36_2 run_72_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_48_0 : PLift (cut 73 48 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_48_0 : cut 73 48 0 23 = true := vizMemCalc_run_73_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_48_1 : PLift (cut 73 48 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_48_1 : cut 73 48 23 6 = true := vizMemCalc_run_73_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_48_2 : PLift (rest 73 48 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_48_2 : rest 73 48 29 = true := vizMemCalc_run_73_48_2.down
theorem row_73_48 : Rows 73 48 49 := single (bind run_73_48_0 (bind run_73_48_1 run_73_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_10_0 : PLift (cut 74 10 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_10_0 : cut 74 10 0 14 = true := vizMemCalc_run_74_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_10_1 : PLift (cut 74 10 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_10_1 : cut 74 10 14 13 = true := vizMemCalc_run_74_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_10_2 : PLift (cut 74 10 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_10_2 : cut 74 10 27 8 = true := vizMemCalc_run_74_10_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_10_3 : PLift (rest 74 10 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_10_3 : rest 74 10 35 = true := vizMemCalc_run_74_10_3.down
theorem row_74_10 : Rows 74 10 11 := single (bind run_74_10_0 (bind run_74_10_1 (bind run_74_10_2 run_74_10_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_38_0 : PLift (cut 75 38 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_38_0 : cut 75 38 0 30 = true := vizMemCalc_run_75_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_38_1 : PLift (rest 75 38 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_38_1 : rest 75 38 30 = true := vizMemCalc_run_75_38_1.down
theorem row_75_38 : Rows 75 38 39 := single (bind run_75_38_0 run_75_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_108_0 : PLift (cut 75 108 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_108_0 : cut 75 108 0 5 = true := vizMemCalc_run_75_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_108_1 : PLift (rest 75 108 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_108_1 : rest 75 108 5 = true := vizMemCalc_run_75_108_1.down
theorem row_75_108 : Rows 75 108 109 := single (bind run_75_108_0 run_75_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_65_0 : PLift (cut 76 65 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_65_0 : cut 76 65 0 7 = true := vizMemCalc_run_76_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_65_1 : PLift (rest 76 65 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_65_1 : rest 76 65 7 = true := vizMemCalc_run_76_65_1.down
theorem row_76_65 : Rows 76 65 66 := single (bind run_76_65_0 run_76_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_9 : PLift (many 78 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_9 : many 78 9 2 = true := vizMemCalc_run_78_9.down
theorem row_78_9 : Rows 78 9 11 := block run_78_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_13_0 : PLift (cut 78 13 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_13_0 : cut 78 13 0 3 = true := vizMemCalc_run_78_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_13_1 : PLift (cut 78 13 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_13_1 : cut 78 13 3 1 = true := vizMemCalc_run_78_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_13_2 : PLift (cut 78 13 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_13_2 : cut 78 13 4 4 = true := vizMemCalc_run_78_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_13_3 : PLift (rest 78 13 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_13_3 : rest 78 13 8 = true := vizMemCalc_run_78_13_3.down
theorem row_78_13 : Rows 78 13 14 := single (bind run_78_13_0 (bind run_78_13_1 (bind run_78_13_2 run_78_13_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_18_0 : PLift (cut 78 18 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_18_0 : cut 78 18 0 8 = true := vizMemCalc_run_78_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_18_1 : PLift (rest 78 18 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_18_1 : rest 78 18 8 = true := vizMemCalc_run_78_18_1.down
theorem row_78_18 : Rows 78 18 19 := single (bind run_78_18_0 run_78_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_30_0 : PLift (cut 78 30 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_30_0 : cut 78 30 0 2 = true := vizMemCalc_run_78_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_30_1 : PLift (cut 78 30 2 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_30_1 : cut 78 30 2 3 = true := vizMemCalc_run_78_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_30_2 : PLift (rest 78 30 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_30_2 : rest 78 30 5 = true := vizMemCalc_run_78_30_2.down
theorem row_78_30 : Rows 78 30 31 := single (bind run_78_30_0 (bind run_78_30_1 run_78_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_106_0 : PLift (rest 80 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_106_0 : rest 80 106 0 = true := vizMemCalc_run_80_106_0.down
theorem row_80_106 : Rows 80 106 107 := single run_80_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_12_0 : PLift (rest 81 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_12_0 : rest 81 12 0 = true := vizMemCalc_run_81_12_0.down
theorem row_81_12 : Rows 81 12 13 := single run_81_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_24_0 : PLift (cut 82 24 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_24_0 : cut 82 24 0 13 = true := vizMemCalc_run_82_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_24_1 : PLift (cut 82 24 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_24_1 : cut 82 24 13 9 = true := vizMemCalc_run_82_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_24_2 : PLift (cut 82 24 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_24_2 : cut 82 24 22 3 = true := vizMemCalc_run_82_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_24_3 : PLift (cut 82 24 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_24_3 : cut 82 24 25 8 = true := vizMemCalc_run_82_24_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_24_4 : PLift (rest 82 24 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_24_4 : rest 82 24 33 = true := vizMemCalc_run_82_24_4.down
theorem row_82_24 : Rows 82 24 25 := single (bind run_82_24_0 (bind run_82_24_1 (bind run_82_24_2 (bind run_82_24_3 run_82_24_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_32_0 : PLift (cut 82 32 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_32_0 : cut 82 32 0 30 = true := vizMemCalc_run_82_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_32_1 : PLift (rest 82 32 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_32_1 : rest 82 32 30 = true := vizMemCalc_run_82_32_1.down
theorem row_82_32 : Rows 82 32 33 := single (bind run_82_32_0 run_82_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_97_0 : PLift (rest 82 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_97_0 : rest 82 97 0 = true := vizMemCalc_run_82_97_0.down
theorem row_82_97 : Rows 82 97 98 := single run_82_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_30_0 : PLift (cut 84 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_30_0 : cut 84 30 0 19 = true := vizMemCalc_run_84_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_30_1 : PLift (rest 84 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_30_1 : rest 84 30 19 = true := vizMemCalc_run_84_30_1.down
theorem row_84_30 : Rows 84 30 31 := single (bind run_84_30_0 run_84_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_10_0 : PLift (cut 87 10 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_10_0 : cut 87 10 0 3 = true := vizMemCalc_run_87_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_10_1 : PLift (cut 87 10 3 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_10_1 : cut 87 10 3 10 = true := vizMemCalc_run_87_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_10_2 : PLift (rest 87 10 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_10_2 : rest 87 10 13 = true := vizMemCalc_run_87_10_2.down
theorem row_87_10 : Rows 87 10 11 := single (bind run_87_10_0 (bind run_87_10_1 run_87_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_47_0 : PLift (cut 87 47 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_47_0 : cut 87 47 0 23 = true := vizMemCalc_run_87_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_47_1 : PLift (rest 87 47 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_47_1 : rest 87 47 23 = true := vizMemCalc_run_87_47_1.down
theorem row_87_47 : Rows 87 47 48 := single (bind run_87_47_0 run_87_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_106 : PLift (many 89 106 29 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_89_106 : many 89 106 29 = true := vizMemCalc_run_89_106.down
theorem row_89_106 : Rows 89 106 135 := block run_89_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_0_0 : PLift (rest 90 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_0_0 : rest 90 0 0 = true := vizMemCalc_run_90_0_0.down
theorem row_90_0 : Rows 90 0 1 := single run_90_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_2_0 : PLift (cut 90 2 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_2_0 : cut 90 2 0 21 = true := vizMemCalc_run_90_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_2_1 : PLift (rest 90 2 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_2_1 : rest 90 2 21 = true := vizMemCalc_run_90_2_1.down
theorem row_90_2 : Rows 90 2 3 := single (bind run_90_2_0 run_90_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_36_0 : PLift (cut 90 36 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_36_0 : cut 90 36 0 24 = true := vizMemCalc_run_90_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_36_1 : PLift (cut 90 36 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_36_1 : cut 90 36 24 6 = true := vizMemCalc_run_90_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_36_2 : PLift (cut 90 36 30 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_36_2 : cut 90 36 30 13 = true := vizMemCalc_run_90_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_36_3 : PLift (rest 90 36 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_36_3 : rest 90 36 43 = true := vizMemCalc_run_90_36_3.down
theorem row_90_36 : Rows 90 36 37 := single (bind run_90_36_0 (bind run_90_36_1 (bind run_90_36_2 run_90_36_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_122_0 : PLift (cut 90 122 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_122_0 : cut 90 122 0 7 = true := vizMemCalc_run_90_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_122_1 : PLift (cut 90 122 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_122_1 : cut 90 122 7 3 = true := vizMemCalc_run_90_122_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_122_2 : PLift (rest 90 122 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_122_2 : rest 90 122 10 = true := vizMemCalc_run_90_122_2.down
theorem row_90_122 : Rows 90 122 123 := single (bind run_90_122_0 (bind run_90_122_1 run_90_122_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_18_0 : PLift (cut 97 18 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_18_0 : cut 97 18 0 7 = true := vizMemCalc_run_97_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_18_1 : PLift (cut 97 18 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_18_1 : cut 97 18 7 7 = true := vizMemCalc_run_97_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_18_2 : PLift (rest 97 18 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_18_2 : rest 97 18 14 = true := vizMemCalc_run_97_18_2.down
theorem row_97_18 : Rows 97 18 19 := single (bind run_97_18_0 (bind run_97_18_1 run_97_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_109_0 : PLift (rest 97 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_109_0 : rest 97 109 0 = true := vizMemCalc_run_97_109_0.down
theorem row_97_109 : Rows 97 109 110 := single run_97_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_59_0 : PLift (cut 98 59 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_59_0 : cut 98 59 0 28 = true := vizMemCalc_run_98_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_59_1 : PLift (rest 98 59 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_59_1 : rest 98 59 28 = true := vizMemCalc_run_98_59_1.down
theorem row_98_59 : Rows 98 59 60 := single (bind run_98_59_0 run_98_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_40_0 : PLift (cut 101 40 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_40_0 : cut 101 40 0 25 = true := vizMemCalc_run_101_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_40_1 : PLift (rest 101 40 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_40_1 : rest 101 40 25 = true := vizMemCalc_run_101_40_1.down
theorem row_101_40 : Rows 101 40 41 := single (bind run_101_40_0 run_101_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_6 : PLift (many 102 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_6 : many 102 6 2 = true := vizMemCalc_run_102_6.down
theorem row_102_6 : Rows 102 6 8 := block run_102_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_19_0 : PLift (cut 102 19 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_19_0 : cut 102 19 0 17 = true := vizMemCalc_run_102_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_19_1 : PLift (cut 102 19 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_19_1 : cut 102 19 17 1 = true := vizMemCalc_run_102_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_19_2 : PLift (rest 102 19 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_19_2 : rest 102 19 18 = true := vizMemCalc_run_102_19_2.down
theorem row_102_19 : Rows 102 19 20 := single (bind run_102_19_0 (bind run_102_19_1 run_102_19_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_50_0 : PLift (cut 102 50 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_50_0 : cut 102 50 0 25 = true := vizMemCalc_run_102_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_50_1 : PLift (rest 102 50 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_50_1 : rest 102 50 25 = true := vizMemCalc_run_102_50_1.down
theorem row_102_50 : Rows 102 50 51 := single (bind run_102_50_0 run_102_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_59_0 : PLift (rest 102 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_59_0 : rest 102 59 0 = true := vizMemCalc_run_102_59_0.down
theorem row_102_59 : Rows 102 59 60 := single run_102_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_4_0 : PLift (cut 104 4 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_4_0 : cut 104 4 0 4 = true := vizMemCalc_run_104_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_4_1 : PLift (rest 104 4 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_4_1 : rest 104 4 4 = true := vizMemCalc_run_104_4_1.down
theorem row_104_4 : Rows 104 4 5 := single (bind run_104_4_0 run_104_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_6 : PLift (many 109 6 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_6 : many 109 6 2 = true := vizMemCalc_run_109_6.down
theorem row_109_6 : Rows 109 6 8 := block run_109_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_43_0 : PLift (cut 118 43 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_43_0 : cut 118 43 0 14 = true := vizMemCalc_run_118_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_43_1 : PLift (cut 118 43 14 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_43_1 : cut 118 43 14 24 = true := vizMemCalc_run_118_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_43_2 : PLift (rest 118 43 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_43_2 : rest 118 43 38 = true := vizMemCalc_run_118_43_2.down
theorem row_118_43 : Rows 118 43 44 := single (bind run_118_43_0 (bind run_118_43_1 run_118_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_89_0 : PLift (cut 118 89 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_89_0 : cut 118 89 0 14 = true := vizMemCalc_run_118_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_89_1 : PLift (cut 118 89 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_89_1 : cut 118 89 14 2 = true := vizMemCalc_run_118_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_89_2 : PLift (rest 118 89 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_89_2 : rest 118 89 16 = true := vizMemCalc_run_118_89_2.down
theorem row_118_89 : Rows 118 89 90 := single (bind run_118_89_0 (bind run_118_89_1 run_118_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_63_0 : PLift (cut 119 63 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_63_0 : cut 119 63 0 18 = true := vizMemCalc_run_119_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_63_1 : PLift (rest 119 63 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_63_1 : rest 119 63 18 = true := vizMemCalc_run_119_63_1.down
theorem row_119_63 : Rows 119 63 64 := single (bind run_119_63_0 run_119_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_109_0 : PLift (cut 119 109 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_109_0 : cut 119 109 0 4 = true := vizMemCalc_run_119_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_109_1 : PLift (cut 119 109 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_109_1 : cut 119 109 4 4 = true := vizMemCalc_run_119_109_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_109_2 : PLift (rest 119 109 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_109_2 : rest 119 109 8 = true := vizMemCalc_run_119_109_2.down
theorem row_119_109 : Rows 119 109 110 := single (bind run_119_109_0 (bind run_119_109_1 run_119_109_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_10_0 : PLift (rest 124 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_10_0 : rest 124 10 0 = true := vizMemCalc_run_124_10_0.down
theorem row_124_10 : Rows 124 10 11 := single run_124_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_115_0 : PLift (cut 125 115 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_115_0 : cut 125 115 0 10 = true := vizMemCalc_run_125_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_115_1 : PLift (rest 125 115 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_115_1 : rest 125 115 10 = true := vizMemCalc_run_125_115_1.down
theorem row_125_115 : Rows 125 115 116 := single (bind run_125_115_0 run_125_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_3 : PLift (many 126 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_3 : many 126 3 2 = true := vizMemCalc_run_126_3.down
theorem row_126_3 : Rows 126 3 5 := block run_126_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_50_0 : PLift (cut 127 50 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_50_0 : cut 127 50 0 14 = true := vizMemCalc_run_127_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_50_1 : PLift (rest 127 50 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_50_1 : rest 127 50 14 = true := vizMemCalc_run_127_50_1.down
theorem row_127_50 : Rows 127 50 51 := single (bind run_127_50_0 run_127_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_78 : PLift (many 127 78 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_78 : many 127 78 2 = true := vizMemCalc_run_127_78.down
theorem row_127_78 : Rows 127 78 80 := block run_127_78

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_39_0 : PLift (cut 129 39 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_39_0 : cut 129 39 0 14 = true := vizMemCalc_run_129_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_39_1 : PLift (cut 129 39 14 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_39_1 : cut 129 39 14 16 = true := vizMemCalc_run_129_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_39_2 : PLift (rest 129 39 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_39_2 : rest 129 39 30 = true := vizMemCalc_run_129_39_2.down
theorem row_129_39 : Rows 129 39 40 := single (bind run_129_39_0 (bind run_129_39_1 run_129_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_113_0 : PLift (cut 129 113 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_113_0 : cut 129 113 0 15 = true := vizMemCalc_run_129_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_113_1 : PLift (rest 129 113 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_113_1 : rest 129 113 15 = true := vizMemCalc_run_129_113_1.down
theorem row_129_113 : Rows 129 113 114 := single (bind run_129_113_0 run_129_113_1)


end KTen.SupportBatch
