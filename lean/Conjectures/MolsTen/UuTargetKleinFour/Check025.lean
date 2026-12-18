import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_14_0 : PLift (many 14 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_14_0 : many 14 0 2 = true := vizMemCalc_run_14_0.down
theorem row_14_0 : Rows 14 0 2 := block run_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_11_0 : PLift (rest 16 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_16_11_0 : rest 16 11 0 = true := vizMemCalc_run_16_11_0.down
theorem row_16_11 : Rows 16 11 12 := single run_16_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_18_0 : PLift (many 18 0 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_18_0 : many 18 0 7 = true := vizMemCalc_run_18_0.down
theorem row_18_0 : Rows 18 0 7 := block run_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_29 : PLift (many 20 29 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_29 : many 20 29 8 = true := vizMemCalc_run_20_29.down
theorem row_20_29 : Rows 20 29 37 := block run_20_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_37 : PLift (many 22 37 16 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_37 : many 22 37 16 = true := vizMemCalc_run_22_37.down
theorem row_22_37 : Rows 22 37 53 := block run_22_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_26 : PLift (many 26 26 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_26 : many 26 26 2 = true := vizMemCalc_run_26_26.down
theorem row_26_26 : Rows 26 26 28 := block run_26_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_15_0 : PLift (cut 27 15 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_15_0 : cut 27 15 0 20 = true := vizMemCalc_run_27_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_15_1 : PLift (cut 27 15 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_15_1 : cut 27 15 20 10 = true := vizMemCalc_run_27_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_15_2 : PLift (rest 27 15 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_15_2 : rest 27 15 30 = true := vizMemCalc_run_27_15_2.down
theorem row_27_15 : Rows 27 15 16 := single (bind run_27_15_0 (bind run_27_15_1 run_27_15_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_19_0 : PLift (cut 27 19 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_19_0 : cut 27 19 0 23 = true := vizMemCalc_run_27_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_19_1 : PLift (rest 27 19 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_19_1 : rest 27 19 23 = true := vizMemCalc_run_27_19_1.down
theorem row_27_19 : Rows 27 19 20 := single (bind run_27_19_0 run_27_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_22_0 : PLift (cut 27 22 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_22_0 : cut 27 22 0 19 = true := vizMemCalc_run_27_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_22_1 : PLift (cut 27 22 19 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_22_1 : cut 27 22 19 11 = true := vizMemCalc_run_27_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_22_2 : PLift (rest 27 22 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_22_2 : rest 27 22 30 = true := vizMemCalc_run_27_22_2.down
theorem row_27_22 : Rows 27 22 23 := single (bind run_27_22_0 (bind run_27_22_1 run_27_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_12_0 : PLift (rest 40 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_40_12_0 : rest 40 12 0 = true := vizMemCalc_run_40_12_0.down
theorem row_40_12 : Rows 40 12 13 := single run_40_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_98 : PLift (many 45 98 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_98 : many 45 98 2 = true := vizMemCalc_run_45_98.down
theorem row_45_98 : Rows 45 98 100 := block run_45_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_84 : PLift (many 46 84 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_84 : many 46 84 3 = true := vizMemCalc_run_46_84.down
theorem row_46_84 : Rows 46 84 87 := block run_46_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_15_0 : PLift (cut 47 15 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_15_0 : cut 47 15 0 10 = true := vizMemCalc_run_47_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_15_1 : PLift (rest 47 15 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_15_1 : rest 47 15 10 = true := vizMemCalc_run_47_15_1.down
theorem row_47_15 : Rows 47 15 16 := single (bind run_47_15_0 run_47_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_45_0 : PLift (cut 47 45 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_45_0 : cut 47 45 0 28 = true := vizMemCalc_run_47_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_45_1 : PLift (rest 47 45 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_45_1 : rest 47 45 28 = true := vizMemCalc_run_47_45_1.down
theorem row_47_45 : Rows 47 45 46 := single (bind run_47_45_0 run_47_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_38_0 : PLift (cut 48 38 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_38_0 : cut 48 38 0 10 = true := vizMemCalc_run_48_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_38_1 : PLift (cut 48 38 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_38_1 : cut 48 38 10 9 = true := vizMemCalc_run_48_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_38_2 : PLift (cut 48 38 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_38_2 : cut 48 38 19 4 = true := vizMemCalc_run_48_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_38_3 : PLift (cut 48 38 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_38_3 : cut 48 38 23 9 = true := vizMemCalc_run_48_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_38_4 : PLift (rest 48 38 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_38_4 : rest 48 38 32 = true := vizMemCalc_run_48_38_4.down
theorem row_48_38 : Rows 48 38 39 := single (bind run_48_38_0 (bind run_48_38_1 (bind run_48_38_2 (bind run_48_38_3 run_48_38_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_0 : PLift (cut 48 51 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_51_0 : cut 48 51 0 12 = true := vizMemCalc_run_48_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_1 : PLift (cut 48 51 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_51_1 : cut 48 51 12 6 = true := vizMemCalc_run_48_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_2 : PLift (cut 48 51 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_51_2 : cut 48 51 18 6 = true := vizMemCalc_run_48_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_3 : PLift (cut 48 51 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_51_3 : cut 48 51 24 3 = true := vizMemCalc_run_48_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_4 : PLift (cut 48 51 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_51_4 : cut 48 51 27 8 = true := vizMemCalc_run_48_51_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_51_5 : PLift (rest 48 51 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_51_5 : rest 48 51 35 = true := vizMemCalc_run_48_51_5.down
theorem row_48_51 : Rows 48 51 52 := single (bind run_48_51_0 (bind run_48_51_1 (bind run_48_51_2 (bind run_48_51_3 (bind run_48_51_4 run_48_51_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_46_0 : PLift (cut 49 46 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_46_0 : cut 49 46 0 31 = true := vizMemCalc_run_49_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_46_1 : PLift (rest 49 46 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_46_1 : rest 49 46 31 = true := vizMemCalc_run_49_46_1.down
theorem row_49_46 : Rows 49 46 47 := single (bind run_49_46_0 run_49_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_68_0 : PLift (cut 49 68 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_68_0 : cut 49 68 0 6 = true := vizMemCalc_run_49_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_68_1 : PLift (rest 49 68 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_68_1 : rest 49 68 6 = true := vizMemCalc_run_49_68_1.down
theorem row_49_68 : Rows 49 68 69 := single (bind run_49_68_0 run_49_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_21_0 : PLift (cut 50 21 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_21_0 : cut 50 21 0 11 = true := vizMemCalc_run_50_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_21_1 : PLift (cut 50 21 11 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_21_1 : cut 50 21 11 12 = true := vizMemCalc_run_50_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_21_2 : PLift (cut 50 21 23 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_21_2 : cut 50 21 23 15 = true := vizMemCalc_run_50_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_21_3 : PLift (cut 50 21 38 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_21_3 : cut 50 21 38 3 = true := vizMemCalc_run_50_21_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_21_4 : PLift (rest 50 21 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_21_4 : rest 50 21 41 = true := vizMemCalc_run_50_21_4.down
theorem row_50_21 : Rows 50 21 22 := single (bind run_50_21_0 (bind run_50_21_1 (bind run_50_21_2 (bind run_50_21_3 run_50_21_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_73_0 : PLift (rest 50 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_73_0 : rest 50 73 0 = true := vizMemCalc_run_50_73_0.down
theorem row_50_73 : Rows 50 73 74 := single run_50_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_109_0 : PLift (cut 50 109 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_109_0 : cut 50 109 0 9 = true := vizMemCalc_run_50_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_109_1 : PLift (rest 50 109 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_109_1 : rest 50 109 9 = true := vizMemCalc_run_50_109_1.down
theorem row_50_109 : Rows 50 109 110 := single (bind run_50_109_0 run_50_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_110_0 : PLift (cut 50 110 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_110_0 : cut 50 110 0 7 = true := vizMemCalc_run_50_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_110_1 : PLift (rest 50 110 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_110_1 : rest 50 110 7 = true := vizMemCalc_run_50_110_1.down
theorem row_50_110 : Rows 50 110 111 := single (bind run_50_110_0 run_50_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_105_0 : PLift (rest 51 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_105_0 : rest 51 105 0 = true := vizMemCalc_run_51_105_0.down
theorem row_51_105 : Rows 51 105 106 := single run_51_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_24_0 : PLift (rest 55 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_24_0 : rest 55 24 0 = true := vizMemCalc_run_55_24_0.down
theorem row_55_24 : Rows 55 24 25 := single run_55_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_31_0 : PLift (cut 59 31 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_31_0 : cut 59 31 0 10 = true := vizMemCalc_run_59_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_31_1 : PLift (cut 59 31 10 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_31_1 : cut 59 31 10 23 = true := vizMemCalc_run_59_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_31_2 : PLift (rest 59 31 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_31_2 : rest 59 31 33 = true := vizMemCalc_run_59_31_2.down
theorem row_59_31 : Rows 59 31 32 := single (bind run_59_31_0 (bind run_59_31_1 run_59_31_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_73_0 : PLift (rest 59 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_73_0 : rest 59 73 0 = true := vizMemCalc_run_59_73_0.down
theorem row_59_73 : Rows 59 73 74 := single run_59_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_89_0 : PLift (cut 59 89 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_89_0 : cut 59 89 0 10 = true := vizMemCalc_run_59_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_89_1 : PLift (cut 59 89 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_89_1 : cut 59 89 10 5 = true := vizMemCalc_run_59_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_89_2 : PLift (cut 59 89 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_89_2 : cut 59 89 15 10 = true := vizMemCalc_run_59_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_89_3 : PLift (rest 59 89 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_89_3 : rest 59 89 25 = true := vizMemCalc_run_59_89_3.down
theorem row_59_89 : Rows 59 89 90 := single (bind run_59_89_0 (bind run_59_89_1 (bind run_59_89_2 run_59_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_95_0 : PLift (cut 59 95 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_95_0 : cut 59 95 0 6 = true := vizMemCalc_run_59_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_95_1 : PLift (rest 59 95 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_95_1 : rest 59 95 6 = true := vizMemCalc_run_59_95_1.down
theorem row_59_95 : Rows 59 95 96 := single (bind run_59_95_0 run_59_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_25_0 : PLift (cut 63 25 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_25_0 : cut 63 25 0 9 = true := vizMemCalc_run_63_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_25_1 : PLift (rest 63 25 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_25_1 : rest 63 25 9 = true := vizMemCalc_run_63_25_1.down
theorem row_63_25 : Rows 63 25 26 := single (bind run_63_25_0 run_63_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_27 : PLift (many 63 27 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_27 : many 63 27 2 = true := vizMemCalc_run_63_27.down
theorem row_63_27 : Rows 63 27 29 := block run_63_27

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_25_0 : PLift (cut 67 25 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_25_0 : cut 67 25 0 8 = true := vizMemCalc_run_67_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_25_1 : PLift (rest 67 25 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_25_1 : rest 67 25 8 = true := vizMemCalc_run_67_25_1.down
theorem row_67_25 : Rows 67 25 26 := single (bind run_67_25_0 run_67_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_47_0 : PLift (cut 69 47 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_47_0 : cut 69 47 0 16 = true := vizMemCalc_run_69_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_47_1 : PLift (cut 69 47 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_47_1 : cut 69 47 16 5 = true := vizMemCalc_run_69_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_47_2 : PLift (cut 69 47 21 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_47_2 : cut 69 47 21 10 = true := vizMemCalc_run_69_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_47_3 : PLift (rest 69 47 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_47_3 : rest 69 47 31 = true := vizMemCalc_run_69_47_3.down
theorem row_69_47 : Rows 69 47 48 := single (bind run_69_47_0 (bind run_69_47_1 (bind run_69_47_2 run_69_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_0_0 : PLift (cut 70 0 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_0_0 : cut 70 0 0 18 = true := vizMemCalc_run_70_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_0_1 : PLift (cut 70 0 18 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_0_1 : cut 70 0 18 1 = true := vizMemCalc_run_70_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_0_2 : PLift (rest 70 0 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_0_2 : rest 70 0 19 = true := vizMemCalc_run_70_0_2.down
theorem row_70_0 : Rows 70 0 1 := single (bind run_70_0_0 (bind run_70_0_1 run_70_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_16_0 : PLift (rest 71 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_16_0 : rest 71 16 0 = true := vizMemCalc_run_71_16_0.down
theorem row_71_16 : Rows 71 16 17 := single run_71_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_0 : PLift (cut 71 37 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_0 : cut 71 37 0 6 = true := vizMemCalc_run_71_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_1 : PLift (cut 71 37 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_1 : cut 71 37 6 2 = true := vizMemCalc_run_71_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_2 : PLift (cut 71 37 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_2 : cut 71 37 8 5 = true := vizMemCalc_run_71_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_3 : PLift (cut 71 37 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_3 : cut 71 37 13 7 = true := vizMemCalc_run_71_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_4 : PLift (cut 71 37 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_4 : cut 71 37 20 1 = true := vizMemCalc_run_71_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_5 : PLift (cut 71 37 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_5 : cut 71 37 21 3 = true := vizMemCalc_run_71_37_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_6 : PLift (cut 71 37 24 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_6 : cut 71 37 24 3 = true := vizMemCalc_run_71_37_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_7 : PLift (cut 71 37 27 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_7 : cut 71 37 27 1 = true := vizMemCalc_run_71_37_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_8 : PLift (cut 71 37 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_37_8 : cut 71 37 28 7 = true := vizMemCalc_run_71_37_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_37_9 : PLift (rest 71 37 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_37_9 : rest 71 37 35 = true := vizMemCalc_run_71_37_9.down
theorem row_71_37 : Rows 71 37 38 := single (bind run_71_37_0 (bind run_71_37_1 (bind run_71_37_2 (bind run_71_37_3 (bind run_71_37_4 (bind run_71_37_5 (bind run_71_37_6 (bind run_71_37_7 (bind run_71_37_8 run_71_37_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_67 : PLift (many 71 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_67 : many 71 67 2 = true := vizMemCalc_run_71_67.down
theorem row_71_67 : Rows 71 67 69 := block run_71_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_45_0 : PLift (cut 72 45 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_45_0 : cut 72 45 0 10 = true := vizMemCalc_run_72_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_45_1 : PLift (cut 72 45 10 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_45_1 : cut 72 45 10 16 = true := vizMemCalc_run_72_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_45_2 : PLift (cut 72 45 26 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_45_2 : cut 72 45 26 13 = true := vizMemCalc_run_72_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_45_3 : PLift (rest 72 45 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_45_3 : rest 72 45 39 = true := vizMemCalc_run_72_45_3.down
theorem row_72_45 : Rows 72 45 46 := single (bind run_72_45_0 (bind run_72_45_1 (bind run_72_45_2 run_72_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_62_0 : PLift (cut 73 62 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_62_0 : cut 73 62 0 14 = true := vizMemCalc_run_73_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_62_1 : PLift (rest 73 62 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_62_1 : rest 73 62 14 = true := vizMemCalc_run_73_62_1.down
theorem row_73_62 : Rows 73 62 63 := single (bind run_73_62_0 run_73_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_117_0 : PLift (cut 74 117 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_117_0 : cut 74 117 0 7 = true := vizMemCalc_run_74_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_117_1 : PLift (cut 74 117 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_117_1 : cut 74 117 7 2 = true := vizMemCalc_run_74_117_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_117_2 : PLift (rest 74 117 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_117_2 : rest 74 117 9 = true := vizMemCalc_run_74_117_2.down
theorem row_74_117 : Rows 74 117 118 := single (bind run_74_117_0 (bind run_74_117_1 run_74_117_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_59_0 : PLift (cut 75 59 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_59_0 : cut 75 59 0 17 = true := vizMemCalc_run_75_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_59_1 : PLift (cut 75 59 17 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_59_1 : cut 75 59 17 15 = true := vizMemCalc_run_75_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_59_2 : PLift (rest 75 59 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_59_2 : rest 75 59 32 = true := vizMemCalc_run_75_59_2.down
theorem row_75_59 : Rows 75 59 60 := single (bind run_75_59_0 (bind run_75_59_1 run_75_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_82_0 : PLift (cut 75 82 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_82_0 : cut 75 82 0 6 = true := vizMemCalc_run_75_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_82_1 : PLift (cut 75 82 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_82_1 : cut 75 82 6 5 = true := vizMemCalc_run_75_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_82_2 : PLift (rest 75 82 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_82_2 : rest 75 82 11 = true := vizMemCalc_run_75_82_2.down
theorem row_75_82 : Rows 75 82 83 := single (bind run_75_82_0 (bind run_75_82_1 run_75_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_98 : PLift (many 75 98 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_75_98 : many 75 98 2 = true := vizMemCalc_run_75_98.down
theorem row_75_98 : Rows 75 98 100 := block run_75_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_0 : PLift (cut 76 25 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_25_0 : cut 76 25 0 8 = true := vizMemCalc_run_76_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_1 : PLift (cut 76 25 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_25_1 : cut 76 25 8 11 = true := vizMemCalc_run_76_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_2 : PLift (cut 76 25 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_25_2 : cut 76 25 19 8 = true := vizMemCalc_run_76_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_3 : PLift (cut 76 25 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_25_3 : cut 76 25 27 8 = true := vizMemCalc_run_76_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_4 : PLift (cut 76 25 35 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_25_4 : cut 76 25 35 3 = true := vizMemCalc_run_76_25_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_25_5 : PLift (rest 76 25 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_25_5 : rest 76 25 38 = true := vizMemCalc_run_76_25_5.down
theorem row_76_25 : Rows 76 25 26 := single (bind run_76_25_0 (bind run_76_25_1 (bind run_76_25_2 (bind run_76_25_3 (bind run_76_25_4 run_76_25_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_29_0 : PLift (cut 76 29 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_29_0 : cut 76 29 0 26 = true := vizMemCalc_run_76_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_29_1 : PLift (cut 76 29 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_29_1 : cut 76 29 26 2 = true := vizMemCalc_run_76_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_29_2 : PLift (cut 76 29 28 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_29_2 : cut 76 29 28 15 = true := vizMemCalc_run_76_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_29_3 : PLift (rest 76 29 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_29_3 : rest 76 29 43 = true := vizMemCalc_run_76_29_3.down
theorem row_76_29 : Rows 76 29 30 := single (bind run_76_29_0 (bind run_76_29_1 (bind run_76_29_2 run_76_29_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_56_0 : PLift (cut 76 56 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_56_0 : cut 76 56 0 27 = true := vizMemCalc_run_76_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_56_1 : PLift (cut 76 56 27 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_56_1 : cut 76 56 27 9 = true := vizMemCalc_run_76_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_56_2 : PLift (cut 76 56 36 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_56_2 : cut 76 56 36 9 = true := vizMemCalc_run_76_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_56_3 : PLift (rest 76 56 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_56_3 : rest 76 56 45 = true := vizMemCalc_run_76_56_3.down
theorem row_76_56 : Rows 76 56 57 := single (bind run_76_56_0 (bind run_76_56_1 (bind run_76_56_2 run_76_56_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_78_0 : PLift (cut 76 78 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_78_0 : cut 76 78 0 12 = true := vizMemCalc_run_76_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_78_1 : PLift (cut 76 78 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_78_1 : cut 76 78 12 12 = true := vizMemCalc_run_76_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_78_2 : PLift (rest 76 78 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_78_2 : rest 76 78 24 = true := vizMemCalc_run_76_78_2.down
theorem row_76_78 : Rows 76 78 79 := single (bind run_76_78_0 (bind run_76_78_1 run_76_78_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_127_0 : PLift (rest 76 127 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_127_0 : rest 76 127 0 = true := vizMemCalc_run_76_127_0.down
theorem row_76_127 : Rows 76 127 128 := single run_76_127_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_26 : PLift (many 77 26 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_26 : many 77 26 2 = true := vizMemCalc_run_77_26.down
theorem row_77_26 : Rows 77 26 28 := block run_77_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_22 : PLift (many 78 22 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_22 : many 78 22 2 = true := vizMemCalc_run_78_22.down
theorem row_78_22 : Rows 78 22 24 := block run_78_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_55 : PLift (many 79 55 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_55 : many 79 55 5 = true := vizMemCalc_run_79_55.down
theorem row_79_55 : Rows 79 55 60 := block run_79_55

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_26_0 : PLift (cut 81 26 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_26_0 : cut 81 26 0 20 = true := vizMemCalc_run_81_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_26_1 : PLift (rest 81 26 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_26_1 : rest 81 26 20 = true := vizMemCalc_run_81_26_1.down
theorem row_81_26 : Rows 81 26 27 := single (bind run_81_26_0 run_81_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_11_0 : PLift (rest 82 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_11_0 : rest 82 11 0 = true := vizMemCalc_run_82_11_0.down
theorem row_82_11 : Rows 82 11 12 := single run_82_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_20_0 : PLift (cut 87 20 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_20_0 : cut 87 20 0 16 = true := vizMemCalc_run_87_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_20_1 : PLift (rest 87 20 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_20_1 : rest 87 20 16 = true := vizMemCalc_run_87_20_1.down
theorem row_87_20 : Rows 87 20 21 := single (bind run_87_20_0 run_87_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_65_0 : PLift (cut 87 65 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_65_0 : cut 87 65 0 16 = true := vizMemCalc_run_87_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_65_1 : PLift (rest 87 65 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_65_1 : rest 87 65 16 = true := vizMemCalc_run_87_65_1.down
theorem row_87_65 : Rows 87 65 66 := single (bind run_87_65_0 run_87_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_94 : PLift (many 89 94 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_89_94 : many 89 94 2 = true := vizMemCalc_run_89_94.down
theorem row_89_94 : Rows 89 94 96 := block run_89_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_100_0 : PLift (cut 89 100 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_100_0 : cut 89 100 0 8 = true := vizMemCalc_run_89_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_100_1 : PLift (rest 89 100 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_100_1 : rest 89 100 8 = true := vizMemCalc_run_89_100_1.down
theorem row_89_100 : Rows 89 100 101 := single (bind run_89_100_0 run_89_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_9_0 : PLift (rest 97 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_9_0 : rest 97 9 0 = true := vizMemCalc_run_97_9_0.down
theorem row_97_9 : Rows 97 9 10 := single run_97_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_102_0 : PLift (rest 97 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_102_0 : rest 97 102 0 = true := vizMemCalc_run_97_102_0.down
theorem row_97_102 : Rows 97 102 103 := single run_97_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_75_0 : PLift (cut 98 75 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_75_0 : cut 98 75 0 11 = true := vizMemCalc_run_98_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_75_1 : PLift (rest 98 75 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_75_1 : rest 98 75 11 = true := vizMemCalc_run_98_75_1.down
theorem row_98_75 : Rows 98 75 76 := single (bind run_98_75_0 run_98_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_25_0 : PLift (cut 101 25 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_25_0 : cut 101 25 0 8 = true := vizMemCalc_run_101_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_25_1 : PLift (cut 101 25 8 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_25_1 : cut 101 25 8 17 = true := vizMemCalc_run_101_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_25_2 : PLift (rest 101 25 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_25_2 : rest 101 25 25 = true := vizMemCalc_run_101_25_2.down
theorem row_101_25 : Rows 101 25 26 := single (bind run_101_25_0 (bind run_101_25_1 run_101_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_36_0 : PLift (cut 102 36 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_36_0 : cut 102 36 0 14 = true := vizMemCalc_run_102_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_36_1 : PLift (cut 102 36 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_36_1 : cut 102 36 14 13 = true := vizMemCalc_run_102_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_36_2 : PLift (rest 102 36 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_36_2 : rest 102 36 27 = true := vizMemCalc_run_102_36_2.down
theorem row_102_36 : Rows 102 36 37 := single (bind run_102_36_0 (bind run_102_36_1 run_102_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_88_0 : PLift (cut 102 88 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_88_0 : cut 102 88 0 9 = true := vizMemCalc_run_102_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_88_1 : PLift (cut 102 88 9 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_88_1 : cut 102 88 9 11 = true := vizMemCalc_run_102_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_88_2 : PLift (rest 102 88 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_88_2 : rest 102 88 20 = true := vizMemCalc_run_102_88_2.down
theorem row_102_88 : Rows 102 88 89 := single (bind run_102_88_0 (bind run_102_88_1 run_102_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_11_0 : PLift (cut 105 11 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_11_0 : cut 105 11 0 20 = true := vizMemCalc_run_105_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_11_1 : PLift (cut 105 11 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_11_1 : cut 105 11 20 10 = true := vizMemCalc_run_105_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_11_2 : PLift (rest 105 11 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_11_2 : rest 105 11 30 = true := vizMemCalc_run_105_11_2.down
theorem row_105_11 : Rows 105 11 12 := single (bind run_105_11_0 (bind run_105_11_1 run_105_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_77_0 : PLift (cut 105 77 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_77_0 : cut 105 77 0 16 = true := vizMemCalc_run_105_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_77_1 : PLift (rest 105 77 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_77_1 : rest 105 77 16 = true := vizMemCalc_run_105_77_1.down
theorem row_105_77 : Rows 105 77 78 := single (bind run_105_77_0 run_105_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_110_0 : PLift (cut 105 110 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_110_0 : cut 105 110 0 1 = true := vizMemCalc_run_105_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_110_1 : PLift (cut 105 110 1 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_110_1 : cut 105 110 1 1 = true := vizMemCalc_run_105_110_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_110_2 : PLift (cut 105 110 2 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_110_2 : cut 105 110 2 9 = true := vizMemCalc_run_105_110_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_110_3 : PLift (rest 105 110 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_110_3 : rest 105 110 11 = true := vizMemCalc_run_105_110_3.down
theorem row_105_110 : Rows 105 110 111 := single (bind run_105_110_0 (bind run_105_110_1 (bind run_105_110_2 run_105_110_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_0 : PLift (cut 105 118 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_118_0 : cut 105 118 0 3 = true := vizMemCalc_run_105_118_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_1 : PLift (cut 105 118 3 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_118_1 : cut 105 118 3 1 = true := vizMemCalc_run_105_118_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_2 : PLift (cut 105 118 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_118_2 : cut 105 118 4 7 = true := vizMemCalc_run_105_118_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_3 : PLift (cut 105 118 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_118_3 : cut 105 118 11 1 = true := vizMemCalc_run_105_118_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_4 : PLift (cut 105 118 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_118_4 : cut 105 118 12 2 = true := vizMemCalc_run_105_118_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_118_5 : PLift (rest 105 118 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_118_5 : rest 105 118 14 = true := vizMemCalc_run_105_118_5.down
theorem row_105_118 : Rows 105 118 119 := single (bind run_105_118_0 (bind run_105_118_1 (bind run_105_118_2 (bind run_105_118_3 (bind run_105_118_4 run_105_118_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_24_0 : PLift (cut 121 24 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_24_0 : cut 121 24 0 10 = true := vizMemCalc_run_121_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_24_1 : PLift (rest 121 24 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_24_1 : rest 121 24 10 = true := vizMemCalc_run_121_24_1.down
theorem row_121_24 : Rows 121 24 25 := single (bind run_121_24_0 run_121_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_60_0 : PLift (cut 122 60 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_60_0 : cut 122 60 0 10 = true := vizMemCalc_run_122_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_60_1 : PLift (rest 122 60 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_60_1 : rest 122 60 10 = true := vizMemCalc_run_122_60_1.down
theorem row_122_60 : Rows 122 60 61 := single (bind run_122_60_0 run_122_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_106 : PLift (many 122 106 13 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_106 : many 122 106 13 = true := vizMemCalc_run_122_106.down
theorem row_122_106 : Rows 122 106 119 := block run_122_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_20_0 : PLift (rest 124 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_20_0 : rest 124 20 0 = true := vizMemCalc_run_124_20_0.down
theorem row_124_20 : Rows 124 20 21 := single run_124_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_22_0 : PLift (rest 126 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_22_0 : rest 126 22 0 = true := vizMemCalc_run_126_22_0.down
theorem row_126_22 : Rows 126 22 23 := single run_126_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_23_0 : PLift (cut 127 23 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_23_0 : cut 127 23 0 19 = true := vizMemCalc_run_127_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_23_1 : PLift (rest 127 23 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_23_1 : rest 127 23 19 = true := vizMemCalc_run_127_23_1.down
theorem row_127_23 : Rows 127 23 24 := single (bind run_127_23_0 run_127_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_37_0 : PLift (cut 127 37 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_37_0 : cut 127 37 0 18 = true := vizMemCalc_run_127_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_37_1 : PLift (rest 127 37 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_37_1 : rest 127 37 18 = true := vizMemCalc_run_127_37_1.down
theorem row_127_37 : Rows 127 37 38 := single (bind run_127_37_0 run_127_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_51 : PLift (many 128 51 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_51 : many 128 51 3 = true := vizMemCalc_run_128_51.down
theorem row_128_51 : Rows 128 51 54 := block run_128_51

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_75_0 : PLift (rest 128 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_75_0 : rest 128 75 0 = true := vizMemCalc_run_128_75_0.down
theorem row_128_75 : Rows 128 75 76 := single run_128_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_82_0 : PLift (cut 129 82 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_82_0 : cut 129 82 0 8 = true := vizMemCalc_run_129_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_82_1 : PLift (cut 129 82 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_82_1 : cut 129 82 8 11 = true := vizMemCalc_run_129_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_82_2 : PLift (rest 129 82 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_82_2 : rest 129 82 19 = true := vizMemCalc_run_129_82_2.down
theorem row_129_82 : Rows 129 82 83 := single (bind run_129_82_0 (bind run_129_82_1 run_129_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_127_0 : PLift (cut 129 127 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_127_0 : cut 129 127 0 4 = true := vizMemCalc_run_129_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_127_1 : PLift (cut 129 127 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_127_1 : cut 129 127 4 1 = true := vizMemCalc_run_129_127_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_127_2 : PLift (cut 129 127 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_127_2 : cut 129 127 5 6 = true := vizMemCalc_run_129_127_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_127_3 : PLift (rest 129 127 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_127_3 : rest 129 127 11 = true := vizMemCalc_run_129_127_3.down
theorem row_129_127 : Rows 129 127 128 := single (bind run_129_127_0 (bind run_129_127_1 (bind run_129_127_2 run_129_127_3)))


end KTen.SupportBatch
