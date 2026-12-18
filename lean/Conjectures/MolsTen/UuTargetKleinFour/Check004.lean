import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_0 : PLift (many 16 0 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_16_0 : many 16 0 7 = true := vizMemCalc_run_16_0.down
theorem row_16_0 : Rows 16 0 7 := block run_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_21_0 : PLift (cut 19 21 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_21_0 : cut 19 21 0 9 = true := vizMemCalc_run_19_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_21_1 : PLift (rest 19 21 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_21_1 : rest 19 21 9 = true := vizMemCalc_run_19_21_1.down
theorem row_19_21 : Rows 19 21 22 := single (bind run_19_21_0 run_19_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_7_0 : PLift (rest 31 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_31_7_0 : rest 31 7 0 = true := vizMemCalc_run_31_7_0.down
theorem row_31_7 : Rows 31 7 8 := single run_31_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_10_0 : PLift (rest 36 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_10_0 : rest 36 10 0 = true := vizMemCalc_run_36_10_0.down
theorem row_36_10 : Rows 36 10 11 := single run_36_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_33 : PLift (many 36 33 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_33 : many 36 33 2 = true := vizMemCalc_run_36_33.down
theorem row_36_33 : Rows 36 33 35 := block run_36_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_8 : PLift (many 38 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_38_8 : many 38 8 2 = true := vizMemCalc_run_38_8.down
theorem row_38_8 : Rows 38 8 10 := block run_38_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_29_0 : PLift (cut 47 29 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_29_0 : cut 47 29 0 14 = true := vizMemCalc_run_47_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_29_1 : PLift (cut 47 29 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_29_1 : cut 47 29 14 6 = true := vizMemCalc_run_47_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_29_2 : PLift (rest 47 29 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_29_2 : rest 47 29 20 = true := vizMemCalc_run_47_29_2.down
theorem row_47_29 : Rows 47 29 30 := single (bind run_47_29_0 (bind run_47_29_1 run_47_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_54_0 : PLift (rest 47 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_54_0 : rest 47 54 0 = true := vizMemCalc_run_47_54_0.down
theorem row_47_54 : Rows 47 54 55 := single run_47_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_63 : PLift (many 47 63 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_63 : many 47 63 2 = true := vizMemCalc_run_47_63.down
theorem row_47_63 : Rows 47 63 65 := block run_47_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_74_0 : PLift (rest 47 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_74_0 : rest 47 74 0 = true := vizMemCalc_run_47_74_0.down
theorem row_47_74 : Rows 47 74 75 := single run_47_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_89_0 : PLift (cut 48 89 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_89_0 : cut 48 89 0 15 = true := vizMemCalc_run_48_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_89_1 : PLift (cut 48 89 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_89_1 : cut 48 89 15 6 = true := vizMemCalc_run_48_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_89_2 : PLift (rest 48 89 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_89_2 : rest 48 89 21 = true := vizMemCalc_run_48_89_2.down
theorem row_48_89 : Rows 48 89 90 := single (bind run_48_89_0 (bind run_48_89_1 run_48_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_107_0 : PLift (rest 49 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_107_0 : rest 49 107 0 = true := vizMemCalc_run_49_107_0.down
theorem row_49_107 : Rows 49 107 108 := single run_49_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_79_0 : PLift (cut 50 79 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_79_0 : cut 50 79 0 14 = true := vizMemCalc_run_50_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_79_1 : PLift (cut 50 79 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_79_1 : cut 50 79 14 4 = true := vizMemCalc_run_50_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_79_2 : PLift (cut 50 79 18 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_79_2 : cut 50 79 18 10 = true := vizMemCalc_run_50_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_79_3 : PLift (rest 50 79 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_79_3 : rest 50 79 28 = true := vizMemCalc_run_50_79_3.down
theorem row_50_79 : Rows 50 79 80 := single (bind run_50_79_0 (bind run_50_79_1 (bind run_50_79_2 run_50_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_99 : PLift (many 50 99 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_50_99 : many 50 99 3 = true := vizMemCalc_run_50_99.down
theorem row_50_99 : Rows 50 99 102 := block run_50_99

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_36_0 : PLift (cut 51 36 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_36_0 : cut 51 36 0 10 = true := vizMemCalc_run_51_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_36_1 : PLift (cut 51 36 10 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_36_1 : cut 51 36 10 13 = true := vizMemCalc_run_51_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_36_2 : PLift (cut 51 36 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_36_2 : cut 51 36 23 6 = true := vizMemCalc_run_51_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_36_3 : PLift (cut 51 36 29 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_36_3 : cut 51 36 29 1 = true := vizMemCalc_run_51_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_36_4 : PLift (rest 51 36 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_36_4 : rest 51 36 30 = true := vizMemCalc_run_51_36_4.down
theorem row_51_36 : Rows 51 36 37 := single (bind run_51_36_0 (bind run_51_36_1 (bind run_51_36_2 (bind run_51_36_3 run_51_36_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_86_0 : PLift (cut 52 86 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_86_0 : cut 52 86 0 11 = true := vizMemCalc_run_52_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_86_1 : PLift (rest 52 86 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_86_1 : rest 52 86 11 = true := vizMemCalc_run_52_86_1.down
theorem row_52_86 : Rows 52 86 87 := single (bind run_52_86_0 run_52_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_13_0 : PLift (cut 54 13 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_13_0 : cut 54 13 0 6 = true := vizMemCalc_run_54_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_13_1 : PLift (cut 54 13 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_13_1 : cut 54 13 6 6 = true := vizMemCalc_run_54_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_13_2 : PLift (rest 54 13 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_13_2 : rest 54 13 12 = true := vizMemCalc_run_54_13_2.down
theorem row_54_13 : Rows 54 13 14 := single (bind run_54_13_0 (bind run_54_13_1 run_54_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_55_0 : PLift (cut 54 55 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_55_0 : cut 54 55 0 11 = true := vizMemCalc_run_54_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_55_1 : PLift (cut 54 55 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_55_1 : cut 54 55 11 4 = true := vizMemCalc_run_54_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_55_2 : PLift (cut 54 55 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_55_2 : cut 54 55 15 4 = true := vizMemCalc_run_54_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_55_3 : PLift (rest 54 55 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_55_3 : rest 54 55 19 = true := vizMemCalc_run_54_55_3.down
theorem row_54_55 : Rows 54 55 56 := single (bind run_54_55_0 (bind run_54_55_1 (bind run_54_55_2 run_54_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_56_8_0 : PLift (rest 56 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_56_8_0 : rest 56 8 0 = true := vizMemCalc_run_56_8_0.down
theorem row_56_8 : Rows 56 8 9 := single run_56_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_5_0 : PLift (rest 58 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_5_0 : rest 58 5 0 = true := vizMemCalc_run_58_5_0.down
theorem row_58_5 : Rows 58 5 6 := single run_58_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_45_0 : PLift (cut 59 45 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_45_0 : cut 59 45 0 22 = true := vizMemCalc_run_59_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_45_1 : PLift (cut 59 45 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_45_1 : cut 59 45 22 8 = true := vizMemCalc_run_59_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_45_2 : PLift (rest 59 45 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_45_2 : rest 59 45 30 = true := vizMemCalc_run_59_45_2.down
theorem row_59_45 : Rows 59 45 46 := single (bind run_59_45_0 (bind run_59_45_1 run_59_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_20 : PLift (many 63 20 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_20 : many 63 20 2 = true := vizMemCalc_run_63_20.down
theorem row_63_20 : Rows 63 20 22 := block run_63_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_50_0 : PLift (cut 63 50 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_50_0 : cut 63 50 0 10 = true := vizMemCalc_run_63_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_50_1 : PLift (rest 63 50 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_50_1 : rest 63 50 10 = true := vizMemCalc_run_63_50_1.down
theorem row_63_50 : Rows 63 50 51 := single (bind run_63_50_0 run_63_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_5_0 : PLift (cut 66 5 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_66_5_0 : cut 66 5 0 7 = true := vizMemCalc_run_66_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_5_1 : PLift (rest 66 5 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_5_1 : rest 66 5 7 = true := vizMemCalc_run_66_5_1.down
theorem row_66_5 : Rows 66 5 6 := single (bind run_66_5_0 run_66_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_28_0 : PLift (cut 69 28 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_28_0 : cut 69 28 0 11 = true := vizMemCalc_run_69_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_28_1 : PLift (cut 69 28 11 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_28_1 : cut 69 28 11 16 = true := vizMemCalc_run_69_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_28_2 : PLift (rest 69 28 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_28_2 : rest 69 28 27 = true := vizMemCalc_run_69_28_2.down
theorem row_69_28 : Rows 69 28 29 := single (bind run_69_28_0 (bind run_69_28_1 run_69_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_0 : PLift (cut 69 44 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_44_0 : cut 69 44 0 7 = true := vizMemCalc_run_69_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_1 : PLift (cut 69 44 7 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_44_1 : cut 69 44 7 9 = true := vizMemCalc_run_69_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_2 : PLift (cut 69 44 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_44_2 : cut 69 44 16 1 = true := vizMemCalc_run_69_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_3 : PLift (cut 69 44 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_44_3 : cut 69 44 17 3 = true := vizMemCalc_run_69_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_4 : PLift (cut 69 44 20 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_44_4 : cut 69 44 20 8 = true := vizMemCalc_run_69_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_44_5 : PLift (rest 69 44 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_44_5 : rest 69 44 28 = true := vizMemCalc_run_69_44_5.down
theorem row_69_44 : Rows 69 44 45 := single (bind run_69_44_0 (bind run_69_44_1 (bind run_69_44_2 (bind run_69_44_3 (bind run_69_44_4 run_69_44_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_20_0 : PLift (rest 70 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_20_0 : rest 70 20 0 = true := vizMemCalc_run_70_20_0.down
theorem row_70_20 : Rows 70 20 21 := single run_70_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_39_0 : PLift (cut 73 39 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_39_0 : cut 73 39 0 28 = true := vizMemCalc_run_73_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_39_1 : PLift (rest 73 39 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_39_1 : rest 73 39 28 = true := vizMemCalc_run_73_39_1.down
theorem row_73_39 : Rows 73 39 40 := single (bind run_73_39_0 run_73_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_107_0 : PLift (rest 73 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_107_0 : rest 73 107 0 = true := vizMemCalc_run_73_107_0.down
theorem row_73_107 : Rows 73 107 108 := single run_73_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_37_0 : PLift (cut 74 37 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_37_0 : cut 74 37 0 14 = true := vizMemCalc_run_74_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_37_1 : PLift (cut 74 37 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_37_1 : cut 74 37 14 13 = true := vizMemCalc_run_74_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_37_2 : PLift (cut 74 37 27 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_37_2 : cut 74 37 27 16 = true := vizMemCalc_run_74_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_37_3 : PLift (rest 74 37 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_37_3 : rest 74 37 43 = true := vizMemCalc_run_74_37_3.down
theorem row_74_37 : Rows 74 37 38 := single (bind run_74_37_0 (bind run_74_37_1 (bind run_74_37_2 run_74_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_70_0 : PLift (cut 75 70 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_70_0 : cut 75 70 0 10 = true := vizMemCalc_run_75_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_70_1 : PLift (rest 75 70 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_70_1 : rest 75 70 10 = true := vizMemCalc_run_75_70_1.down
theorem row_75_70 : Rows 75 70 71 := single (bind run_75_70_0 run_75_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_73_0 : PLift (rest 75 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_73_0 : rest 75 73 0 = true := vizMemCalc_run_75_73_0.down
theorem row_75_73 : Rows 75 73 74 := single run_75_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_112_0 : PLift (cut 75 112 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_112_0 : cut 75 112 0 8 = true := vizMemCalc_run_75_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_112_1 : PLift (rest 75 112 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_112_1 : rest 75 112 8 = true := vizMemCalc_run_75_112_1.down
theorem row_75_112 : Rows 75 112 113 := single (bind run_75_112_0 run_75_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_116_0 : PLift (cut 75 116 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_116_0 : cut 75 116 0 7 = true := vizMemCalc_run_75_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_116_1 : PLift (rest 75 116 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_116_1 : rest 75 116 7 = true := vizMemCalc_run_75_116_1.down
theorem row_75_116 : Rows 75 116 117 := single (bind run_75_116_0 run_75_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_24_0 : PLift (cut 76 24 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_24_0 : cut 76 24 0 25 = true := vizMemCalc_run_76_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_24_1 : PLift (rest 76 24 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_24_1 : rest 76 24 25 = true := vizMemCalc_run_76_24_1.down
theorem row_76_24 : Rows 76 24 25 := single (bind run_76_24_0 run_76_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_14_0 : PLift (rest 78 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_14_0 : rest 78 14 0 = true := vizMemCalc_run_78_14_0.down
theorem row_78_14 : Rows 78 14 15 := single run_78_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_8_0 : PLift (rest 80 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_8_0 : rest 80 8 0 = true := vizMemCalc_run_80_8_0.down
theorem row_80_8 : Rows 80 8 9 := single run_80_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_14_0 : PLift (cut 80 14 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_14_0 : cut 80 14 0 11 = true := vizMemCalc_run_80_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_14_1 : PLift (rest 80 14 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_14_1 : rest 80 14 11 = true := vizMemCalc_run_80_14_1.down
theorem row_80_14 : Rows 80 14 15 := single (bind run_80_14_0 run_80_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_49_0 : PLift (cut 80 49 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_49_0 : cut 80 49 0 21 = true := vizMemCalc_run_80_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_49_1 : PLift (rest 80 49 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_49_1 : rest 80 49 21 = true := vizMemCalc_run_80_49_1.down
theorem row_80_49 : Rows 80 49 50 := single (bind run_80_49_0 run_80_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_61_0 : PLift (cut 80 61 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_61_0 : cut 80 61 0 32 = true := vizMemCalc_run_80_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_61_1 : PLift (rest 80 61 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_61_1 : rest 80 61 32 = true := vizMemCalc_run_80_61_1.down
theorem row_80_61 : Rows 80 61 62 := single (bind run_80_61_0 run_80_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_54_0 : PLift (cut 81 54 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_54_0 : cut 81 54 0 4 = true := vizMemCalc_run_81_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_54_1 : PLift (cut 81 54 4 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_54_1 : cut 81 54 4 8 = true := vizMemCalc_run_81_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_54_2 : PLift (rest 81 54 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_54_2 : rest 81 54 12 = true := vizMemCalc_run_81_54_2.down
theorem row_81_54 : Rows 81 54 55 := single (bind run_81_54_0 (bind run_81_54_1 run_81_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_55_0 : PLift (cut 81 55 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_55_0 : cut 81 55 0 2 = true := vizMemCalc_run_81_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_55_1 : PLift (cut 81 55 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_55_1 : cut 81 55 2 2 = true := vizMemCalc_run_81_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_55_2 : PLift (cut 81 55 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_55_2 : cut 81 55 4 2 = true := vizMemCalc_run_81_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_55_3 : PLift (rest 81 55 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_55_3 : rest 81 55 6 = true := vizMemCalc_run_81_55_3.down
theorem row_81_55 : Rows 81 55 56 := single (bind run_81_55_0 (bind run_81_55_1 (bind run_81_55_2 run_81_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_58_0 : PLift (rest 81 58 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_58_0 : rest 81 58 0 = true := vizMemCalc_run_81_58_0.down
theorem row_81_58 : Rows 81 58 59 := single run_81_58_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_28_0 : PLift (cut 82 28 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_28_0 : cut 82 28 0 24 = true := vizMemCalc_run_82_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_28_1 : PLift (cut 82 28 24 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_28_1 : cut 82 28 24 9 = true := vizMemCalc_run_82_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_28_2 : PLift (rest 82 28 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_28_2 : rest 82 28 33 = true := vizMemCalc_run_82_28_2.down
theorem row_82_28 : Rows 82 28 29 := single (bind run_82_28_0 (bind run_82_28_1 run_82_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_87_0 : PLift (cut 84 87 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_87_0 : cut 84 87 0 4 = true := vizMemCalc_run_84_87_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_87_1 : PLift (rest 84 87 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_87_1 : rest 84 87 4 = true := vizMemCalc_run_84_87_1.down
theorem row_84_87 : Rows 84 87 88 := single (bind run_84_87_0 run_84_87_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_0 : PLift (cut 85 35 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_0 : cut 85 35 0 4 = true := vizMemCalc_run_85_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_1 : PLift (cut 85 35 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_1 : cut 85 35 4 1 = true := vizMemCalc_run_85_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_2 : PLift (cut 85 35 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_2 : cut 85 35 5 3 = true := vizMemCalc_run_85_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_3 : PLift (cut 85 35 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_3 : cut 85 35 8 3 = true := vizMemCalc_run_85_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_4 : PLift (cut 85 35 11 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_4 : cut 85 35 11 3 = true := vizMemCalc_run_85_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_5 : PLift (cut 85 35 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_35_5 : cut 85 35 14 3 = true := vizMemCalc_run_85_35_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_35_6 : PLift (rest 85 35 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_35_6 : rest 85 35 17 = true := vizMemCalc_run_85_35_6.down
theorem row_85_35 : Rows 85 35 36 := single (bind run_85_35_0 (bind run_85_35_1 (bind run_85_35_2 (bind run_85_35_3 (bind run_85_35_4 (bind run_85_35_5 run_85_35_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_36_0 : PLift (rest 85 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_36_0 : rest 85 36 0 = true := vizMemCalc_run_85_36_0.down
theorem row_85_36 : Rows 85 36 37 := single run_85_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_4_0 : PLift (rest 87 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_4_0 : rest 87 4 0 = true := vizMemCalc_run_87_4_0.down
theorem row_87_4 : Rows 87 4 5 := single run_87_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_79_0 : PLift (cut 88 79 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_79_0 : cut 88 79 0 9 = true := vizMemCalc_run_88_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_79_1 : PLift (cut 88 79 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_79_1 : cut 88 79 9 9 = true := vizMemCalc_run_88_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_79_2 : PLift (cut 88 79 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_79_2 : cut 88 79 18 6 = true := vizMemCalc_run_88_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_79_3 : PLift (rest 88 79 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_79_3 : rest 88 79 24 = true := vizMemCalc_run_88_79_3.down
theorem row_88_79 : Rows 88 79 80 := single (bind run_88_79_0 (bind run_88_79_1 (bind run_88_79_2 run_88_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_2_0 : PLift (cut 89 2 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_2_0 : cut 89 2 0 12 = true := vizMemCalc_run_89_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_2_1 : PLift (rest 89 2 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_2_1 : rest 89 2 12 = true := vizMemCalc_run_89_2_1.down
theorem row_89_2 : Rows 89 2 3 := single (bind run_89_2_0 run_89_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_0 : PLift (cut 90 35 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_0 : cut 90 35 0 8 = true := vizMemCalc_run_90_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_1 : PLift (cut 90 35 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_1 : cut 90 35 8 5 = true := vizMemCalc_run_90_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_2 : PLift (cut 90 35 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_2 : cut 90 35 13 6 = true := vizMemCalc_run_90_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_3 : PLift (cut 90 35 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_3 : cut 90 35 19 3 = true := vizMemCalc_run_90_35_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_4 : PLift (cut 90 35 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_4 : cut 90 35 22 3 = true := vizMemCalc_run_90_35_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_5 : PLift (cut 90 35 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_5 : cut 90 35 25 1 = true := vizMemCalc_run_90_35_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_6 : PLift (cut 90 35 26 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_6 : cut 90 35 26 2 = true := vizMemCalc_run_90_35_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_7 : PLift (cut 90 35 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_7 : cut 90 35 28 4 = true := vizMemCalc_run_90_35_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_8 : PLift (cut 90 35 32 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_8 : cut 90 35 32 5 = true := vizMemCalc_run_90_35_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_9 : PLift (cut 90 35 37 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_35_9 : cut 90 35 37 5 = true := vizMemCalc_run_90_35_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_35_10 : PLift (rest 90 35 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_35_10 : rest 90 35 42 = true := vizMemCalc_run_90_35_10.down
theorem row_90_35 : Rows 90 35 36 := single (bind run_90_35_0 (bind run_90_35_1 (bind run_90_35_2 (bind run_90_35_3 (bind run_90_35_4 (bind run_90_35_5 (bind run_90_35_6 (bind run_90_35_7 (bind run_90_35_8 (bind run_90_35_9 run_90_35_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_95_0 : PLift (many 95 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_95_0 : many 95 0 4 = true := vizMemCalc_run_95_0.down
theorem row_95_0 : Rows 95 0 4 := block run_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_62_0 : PLift (cut 97 62 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_62_0 : cut 97 62 0 23 = true := vizMemCalc_run_97_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_62_1 : PLift (rest 97 62 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_62_1 : rest 97 62 23 = true := vizMemCalc_run_97_62_1.down
theorem row_97_62 : Rows 97 62 63 := single (bind run_97_62_0 run_97_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_106_0 : PLift (cut 97 106 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_106_0 : cut 97 106 0 8 = true := vizMemCalc_run_97_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_106_1 : PLift (rest 97 106 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_106_1 : rest 97 106 8 = true := vizMemCalc_run_97_106_1.down
theorem row_97_106 : Rows 97 106 107 := single (bind run_97_106_0 run_97_106_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_86_0 : PLift (cut 98 86 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_86_0 : cut 98 86 0 4 = true := vizMemCalc_run_98_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_86_1 : PLift (cut 98 86 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_86_1 : cut 98 86 4 2 = true := vizMemCalc_run_98_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_86_2 : PLift (cut 98 86 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_86_2 : cut 98 86 6 5 = true := vizMemCalc_run_98_86_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_86_3 : PLift (cut 98 86 11 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_86_3 : cut 98 86 11 8 = true := vizMemCalc_run_98_86_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_86_4 : PLift (rest 98 86 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_86_4 : rest 98 86 19 = true := vizMemCalc_run_98_86_4.down
theorem row_98_86 : Rows 98 86 87 := single (bind run_98_86_0 (bind run_98_86_1 (bind run_98_86_2 (bind run_98_86_3 run_98_86_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_101 : PLift (many 98 101 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_101 : many 98 101 4 = true := vizMemCalc_run_98_101.down
theorem row_98_101 : Rows 98 101 105 := block run_98_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_2_0 : PLift (cut 101 2 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_2_0 : cut 101 2 0 14 = true := vizMemCalc_run_101_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_2_1 : PLift (rest 101 2 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_2_1 : rest 101 2 14 = true := vizMemCalc_run_101_2_1.down
theorem row_101_2 : Rows 101 2 3 := single (bind run_101_2_0 run_101_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_59_0 : PLift (rest 101 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_59_0 : rest 101 59 0 = true := vizMemCalc_run_101_59_0.down
theorem row_101_59 : Rows 101 59 60 := single run_101_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_79_0 : PLift (cut 101 79 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_79_0 : cut 101 79 0 12 = true := vizMemCalc_run_101_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_79_1 : PLift (rest 101 79 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_79_1 : rest 101 79 12 = true := vizMemCalc_run_101_79_1.down
theorem row_101_79 : Rows 101 79 80 := single (bind run_101_79_0 run_101_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_109_0 : PLift (cut 101 109 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_109_0 : cut 101 109 0 7 = true := vizMemCalc_run_101_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_109_1 : PLift (rest 101 109 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_109_1 : rest 101 109 7 = true := vizMemCalc_run_101_109_1.down
theorem row_101_109 : Rows 101 109 110 := single (bind run_101_109_0 run_101_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_61_0 : PLift (cut 102 61 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_61_0 : cut 102 61 0 25 = true := vizMemCalc_run_102_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_61_1 : PLift (cut 102 61 25 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_61_1 : cut 102 61 25 7 = true := vizMemCalc_run_102_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_61_2 : PLift (rest 102 61 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_61_2 : rest 102 61 32 = true := vizMemCalc_run_102_61_2.down
theorem row_102_61 : Rows 102 61 62 := single (bind run_102_61_0 (bind run_102_61_1 run_102_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_80_0 : PLift (cut 102 80 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_80_0 : cut 102 80 0 6 = true := vizMemCalc_run_102_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_80_1 : PLift (cut 102 80 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_80_1 : cut 102 80 6 7 = true := vizMemCalc_run_102_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_80_2 : PLift (rest 102 80 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_80_2 : rest 102 80 13 = true := vizMemCalc_run_102_80_2.down
theorem row_102_80 : Rows 102 80 81 := single (bind run_102_80_0 (bind run_102_80_1 run_102_80_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_52_0 : PLift (cut 103 52 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_52_0 : cut 103 52 0 14 = true := vizMemCalc_run_103_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_52_1 : PLift (cut 103 52 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_52_1 : cut 103 52 14 13 = true := vizMemCalc_run_103_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_52_2 : PLift (rest 103 52 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_52_2 : rest 103 52 27 = true := vizMemCalc_run_103_52_2.down
theorem row_103_52 : Rows 103 52 53 := single (bind run_103_52_0 (bind run_103_52_1 run_103_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_73_0 : PLift (cut 105 73 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_73_0 : cut 105 73 0 16 = true := vizMemCalc_run_105_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_73_1 : PLift (rest 105 73 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_73_1 : rest 105 73 16 = true := vizMemCalc_run_105_73_1.down
theorem row_105_73 : Rows 105 73 74 := single (bind run_105_73_0 run_105_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_50 : PLift (many 109 50 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_50 : many 109 50 3 = true := vizMemCalc_run_109_50.down
theorem row_109_50 : Rows 109 50 53 := block run_109_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_77_0 : PLift (cut 118 77 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_77_0 : cut 118 77 0 16 = true := vizMemCalc_run_118_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_77_1 : PLift (rest 118 77 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_77_1 : rest 118 77 16 = true := vizMemCalc_run_118_77_1.down
theorem row_118_77 : Rows 118 77 78 := single (bind run_118_77_0 run_118_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_96_0 : PLift (cut 118 96 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_96_0 : cut 118 96 0 3 = true := vizMemCalc_run_118_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_96_1 : PLift (cut 118 96 3 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_96_1 : cut 118 96 3 3 = true := vizMemCalc_run_118_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_96_2 : PLift (rest 118 96 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_96_2 : rest 118 96 6 = true := vizMemCalc_run_118_96_2.down
theorem row_118_96 : Rows 118 96 97 := single (bind run_118_96_0 (bind run_118_96_1 run_118_96_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_53_0 : PLift (cut 119 53 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_53_0 : cut 119 53 0 32 = true := vizMemCalc_run_119_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_53_1 : PLift (cut 119 53 32 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_53_1 : cut 119 53 32 19 = true := vizMemCalc_run_119_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_53_2 : PLift (rest 119 53 51 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_53_2 : rest 119 53 51 = true := vizMemCalc_run_119_53_2.down
theorem row_119_53 : Rows 119 53 54 := single (bind run_119_53_0 (bind run_119_53_1 run_119_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_102_0 : PLift (cut 119 102 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_102_0 : cut 119 102 0 8 = true := vizMemCalc_run_119_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_102_1 : PLift (rest 119 102 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_102_1 : rest 119 102 8 = true := vizMemCalc_run_119_102_1.down
theorem row_119_102 : Rows 119 102 103 := single (bind run_119_102_0 run_119_102_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_16 : PLift (many 120 16 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_120_16 : many 120 16 11 = true := vizMemCalc_run_120_16.down
theorem row_120_16 : Rows 120 16 27 := block run_120_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_33 : PLift (many 121 33 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_33 : many 121 33 3 = true := vizMemCalc_run_121_33.down
theorem row_121_33 : Rows 121 33 36 := block run_121_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_30_0 : PLift (rest 122 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_30_0 : rest 122 30 0 = true := vizMemCalc_run_122_30_0.down
theorem row_122_30 : Rows 122 30 31 := single run_122_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_28_0 : PLift (cut 125 28 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_28_0 : cut 125 28 0 22 = true := vizMemCalc_run_125_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_28_1 : PLift (cut 125 28 22 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_28_1 : cut 125 28 22 15 = true := vizMemCalc_run_125_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_28_2 : PLift (rest 125 28 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_28_2 : rest 125 28 37 = true := vizMemCalc_run_125_28_2.down
theorem row_125_28 : Rows 125 28 29 := single (bind run_125_28_0 (bind run_125_28_1 run_125_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_42_0 : PLift (cut 125 42 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_42_0 : cut 125 42 0 26 = true := vizMemCalc_run_125_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_42_1 : PLift (cut 125 42 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_42_1 : cut 125 42 26 12 = true := vizMemCalc_run_125_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_42_2 : PLift (rest 125 42 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_42_2 : rest 125 42 38 = true := vizMemCalc_run_125_42_2.down
theorem row_125_42 : Rows 125 42 43 := single (bind run_125_42_0 (bind run_125_42_1 run_125_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_14_0 : PLift (rest 127 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_14_0 : rest 127 14 0 = true := vizMemCalc_run_127_14_0.down
theorem row_127_14 : Rows 127 14 15 := single run_127_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_67 : PLift (many 128 67 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_67 : many 128 67 7 = true := vizMemCalc_run_128_67.down
theorem row_128_67 : Rows 128 67 74 := block run_128_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_37_0 : PLift (cut 129 37 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_37_0 : cut 129 37 0 9 = true := vizMemCalc_run_129_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_37_1 : PLift (cut 129 37 9 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_37_1 : cut 129 37 9 15 = true := vizMemCalc_run_129_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_37_2 : PLift (cut 129 37 24 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_37_2 : cut 129 37 24 20 = true := vizMemCalc_run_129_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_37_3 : PLift (rest 129 37 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_37_3 : rest 129 37 44 = true := vizMemCalc_run_129_37_3.down
theorem row_129_37 : Rows 129 37 38 := single (bind run_129_37_0 (bind run_129_37_1 (bind run_129_37_2 run_129_37_3)))


end KTen.SupportBatch
