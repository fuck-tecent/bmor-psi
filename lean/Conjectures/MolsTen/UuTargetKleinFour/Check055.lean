import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_18_7 : PLift (many 18 7 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_18_7 : many 18 7 10 = true := vizMemCalc_run_18_7.down
theorem row_18_7 : Rows 18 7 17 := block run_18_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_39_0 : PLift (cut 28 39 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_39_0 : cut 28 39 0 21 = true := vizMemCalc_run_28_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_39_1 : PLift (rest 28 39 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_39_1 : rest 28 39 21 = true := vizMemCalc_run_28_39_1.down
theorem row_28_39 : Rows 28 39 40 := single (bind run_28_39_0 run_28_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_0 : PLift (many 36 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_0 : many 36 0 2 = true := vizMemCalc_run_36_0.down
theorem row_36_0 : Rows 36 0 2 := block run_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_10_0 : PLift (cut 38 10 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_10_0 : cut 38 10 0 5 = true := vizMemCalc_run_38_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_10_1 : PLift (rest 38 10 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_10_1 : rest 38 10 5 = true := vizMemCalc_run_38_10_1.down
theorem row_38_10 : Rows 38 10 11 := single (bind run_38_10_0 run_38_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_78_0 : PLift (cut 45 78 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_78_0 : cut 45 78 0 14 = true := vizMemCalc_run_45_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_78_1 : PLift (rest 45 78 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_78_1 : rest 45 78 14 = true := vizMemCalc_run_45_78_1.down
theorem row_45_78 : Rows 45 78 79 := single (bind run_45_78_0 run_45_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_100_0 : PLift (rest 45 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_100_0 : rest 45 100 0 = true := vizMemCalc_run_45_100_0.down
theorem row_45_100 : Rows 45 100 101 := single run_45_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_7_0 : PLift (rest 46 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_7_0 : rest 46 7 0 = true := vizMemCalc_run_46_7_0.down
theorem row_46_7 : Rows 46 7 8 := single run_46_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_32_0 : PLift (cut 46 32 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_32_0 : cut 46 32 0 31 = true := vizMemCalc_run_46_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_32_1 : PLift (rest 46 32 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_32_1 : rest 46 32 31 = true := vizMemCalc_run_46_32_1.down
theorem row_46_32 : Rows 46 32 33 := single (bind run_46_32_0 run_46_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_39_0 : PLift (cut 46 39 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_39_0 : cut 46 39 0 27 = true := vizMemCalc_run_46_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_39_1 : PLift (rest 46 39 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_39_1 : rest 46 39 27 = true := vizMemCalc_run_46_39_1.down
theorem row_46_39 : Rows 46 39 40 := single (bind run_46_39_0 run_46_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_81_0 : PLift (cut 48 81 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_81_0 : cut 48 81 0 7 = true := vizMemCalc_run_48_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_81_1 : PLift (cut 48 81 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_81_1 : cut 48 81 7 10 = true := vizMemCalc_run_48_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_81_2 : PLift (cut 48 81 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_81_2 : cut 48 81 17 5 = true := vizMemCalc_run_48_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_81_3 : PLift (rest 48 81 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_81_3 : rest 48 81 22 = true := vizMemCalc_run_48_81_3.down
theorem row_48_81 : Rows 48 81 82 := single (bind run_48_81_0 (bind run_48_81_1 (bind run_48_81_2 run_48_81_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_34_0 : PLift (cut 49 34 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_34_0 : cut 49 34 0 26 = true := vizMemCalc_run_49_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_34_1 : PLift (cut 49 34 26 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_34_1 : cut 49 34 26 16 = true := vizMemCalc_run_49_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_34_2 : PLift (rest 49 34 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_34_2 : rest 49 34 42 = true := vizMemCalc_run_49_34_2.down
theorem row_49_34 : Rows 49 34 35 := single (bind run_49_34_0 (bind run_49_34_1 run_49_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_24_0 : PLift (cut 52 24 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_24_0 : cut 52 24 0 22 = true := vizMemCalc_run_52_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_24_1 : PLift (cut 52 24 22 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_24_1 : cut 52 24 22 24 = true := vizMemCalc_run_52_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_24_2 : PLift (rest 52 24 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_24_2 : rest 52 24 46 = true := vizMemCalc_run_52_24_2.down
theorem row_52_24 : Rows 52 24 25 := single (bind run_52_24_0 (bind run_52_24_1 run_52_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_79_0 : PLift (cut 54 79 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_79_0 : cut 54 79 0 10 = true := vizMemCalc_run_54_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_79_1 : PLift (cut 54 79 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_79_1 : cut 54 79 10 11 = true := vizMemCalc_run_54_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_79_2 : PLift (rest 54 79 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_79_2 : rest 54 79 21 = true := vizMemCalc_run_54_79_2.down
theorem row_54_79 : Rows 54 79 80 := single (bind run_54_79_0 (bind run_54_79_1 run_54_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_99_0 : PLift (cut 55 99 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_99_0 : cut 55 99 0 7 = true := vizMemCalc_run_55_99_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_99_1 : PLift (rest 55 99 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_99_1 : rest 55 99 7 = true := vizMemCalc_run_55_99_1.down
theorem row_55_99 : Rows 55 99 100 := single (bind run_55_99_0 run_55_99_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_52_0 : PLift (cut 59 52 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_52_0 : cut 59 52 0 39 = true := vizMemCalc_run_59_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_52_1 : PLift (rest 59 52 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_52_1 : rest 59 52 39 = true := vizMemCalc_run_59_52_1.down
theorem row_59_52 : Rows 59 52 53 := single (bind run_59_52_0 run_59_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_0 : PLift (cut 59 59 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_0 : cut 59 59 0 9 = true := vizMemCalc_run_59_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_1 : PLift (cut 59 59 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_1 : cut 59 59 9 5 = true := vizMemCalc_run_59_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_2 : PLift (cut 59 59 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_2 : cut 59 59 14 13 = true := vizMemCalc_run_59_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_3 : PLift (cut 59 59 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_3 : cut 59 59 27 7 = true := vizMemCalc_run_59_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_4 : PLift (cut 59 59 34 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_4 : cut 59 59 34 4 = true := vizMemCalc_run_59_59_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_5 : PLift (cut 59 59 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_59_5 : cut 59 59 38 2 = true := vizMemCalc_run_59_59_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_59_6 : PLift (rest 59 59 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_59_6 : rest 59 59 40 = true := vizMemCalc_run_59_59_6.down
theorem row_59_59 : Rows 59 59 60 := single (bind run_59_59_0 (bind run_59_59_1 (bind run_59_59_2 (bind run_59_59_3 (bind run_59_59_4 (bind run_59_59_5 run_59_59_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_119_0 : PLift (cut 59 119 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_119_0 : cut 59 119 0 2 = true := vizMemCalc_run_59_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_119_1 : PLift (cut 59 119 2 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_119_1 : cut 59 119 2 4 = true := vizMemCalc_run_59_119_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_119_2 : PLift (cut 59 119 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_119_2 : cut 59 119 6 6 = true := vizMemCalc_run_59_119_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_119_3 : PLift (rest 59 119 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_119_3 : rest 59 119 12 = true := vizMemCalc_run_59_119_3.down
theorem row_59_119 : Rows 59 119 120 := single (bind run_59_119_0 (bind run_59_119_1 (bind run_59_119_2 run_59_119_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_10_0 : PLift (cut 63 10 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_10_0 : cut 63 10 0 9 = true := vizMemCalc_run_63_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_10_1 : PLift (rest 63 10 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_10_1 : rest 63 10 9 = true := vizMemCalc_run_63_10_1.down
theorem row_63_10 : Rows 63 10 11 := single (bind run_63_10_0 run_63_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_48 : PLift (many 66 48 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_48 : many 66 48 7 = true := vizMemCalc_run_66_48.down
theorem row_66_48 : Rows 66 48 55 := block run_66_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_20_0 : PLift (rest 69 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_20_0 : rest 69 20 0 = true := vizMemCalc_run_69_20_0.down
theorem row_69_20 : Rows 69 20 21 := single run_69_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_31_0 : PLift (rest 69 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_31_0 : rest 69 31 0 = true := vizMemCalc_run_69_31_0.down
theorem row_69_31 : Rows 69 31 32 := single run_69_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_83_0 : PLift (cut 70 83 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_83_0 : cut 70 83 0 13 = true := vizMemCalc_run_70_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_83_1 : PLift (cut 70 83 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_83_1 : cut 70 83 13 10 = true := vizMemCalc_run_70_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_83_2 : PLift (rest 70 83 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_83_2 : rest 70 83 23 = true := vizMemCalc_run_70_83_2.down
theorem row_70_83 : Rows 70 83 84 := single (bind run_70_83_0 (bind run_70_83_1 run_70_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_15_0 : PLift (cut 71 15 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_15_0 : cut 71 15 0 11 = true := vizMemCalc_run_71_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_15_1 : PLift (rest 71 15 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_15_1 : rest 71 15 11 = true := vizMemCalc_run_71_15_1.down
theorem row_71_15 : Rows 71 15 16 := single (bind run_71_15_0 run_71_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_1_0 : PLift (rest 72 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_1_0 : rest 72 1 0 = true := vizMemCalc_run_72_1_0.down
theorem row_72_1 : Rows 72 1 2 := single run_72_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_0_0 : PLift (cut 73 0 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_0_0 : cut 73 0 0 8 = true := vizMemCalc_run_73_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_0_1 : PLift (cut 73 0 8 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_0_1 : cut 73 0 8 17 = true := vizMemCalc_run_73_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_0_2 : PLift (cut 73 0 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_0_2 : cut 73 0 25 8 = true := vizMemCalc_run_73_0_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_0_3 : PLift (rest 73 0 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_0_3 : rest 73 0 33 = true := vizMemCalc_run_73_0_3.down
theorem row_73_0 : Rows 73 0 1 := single (bind run_73_0_0 (bind run_73_0_1 (bind run_73_0_2 run_73_0_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_20_0 : PLift (rest 73 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_20_0 : rest 73 20 0 = true := vizMemCalc_run_73_20_0.down
theorem row_73_20 : Rows 73 20 21 := single run_73_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_35_0 : PLift (rest 73 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_35_0 : rest 73 35 0 = true := vizMemCalc_run_73_35_0.down
theorem row_73_35 : Rows 73 35 36 := single run_73_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_33_0 : PLift (cut 74 33 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_33_0 : cut 74 33 0 26 = true := vizMemCalc_run_74_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_33_1 : PLift (rest 74 33 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_33_1 : rest 74 33 26 = true := vizMemCalc_run_74_33_1.down
theorem row_74_33 : Rows 74 33 34 := single (bind run_74_33_0 run_74_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_44_0 : PLift (cut 74 44 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_44_0 : cut 74 44 0 14 = true := vizMemCalc_run_74_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_44_1 : PLift (cut 74 44 14 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_44_1 : cut 74 44 14 14 = true := vizMemCalc_run_74_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_44_2 : PLift (cut 74 44 28 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_44_2 : cut 74 44 28 9 = true := vizMemCalc_run_74_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_44_3 : PLift (cut 74 44 37 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_44_3 : cut 74 44 37 6 = true := vizMemCalc_run_74_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_44_4 : PLift (rest 74 44 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_44_4 : rest 74 44 43 = true := vizMemCalc_run_74_44_4.down
theorem row_74_44 : Rows 74 44 45 := single (bind run_74_44_0 (bind run_74_44_1 (bind run_74_44_2 (bind run_74_44_3 run_74_44_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_0 : PLift (cut 74 58 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_0 : cut 74 58 0 17 = true := vizMemCalc_run_74_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_1 : PLift (cut 74 58 17 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_1 : cut 74 58 17 11 = true := vizMemCalc_run_74_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_2 : PLift (cut 74 58 28 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_2 : cut 74 58 28 5 = true := vizMemCalc_run_74_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_3 : PLift (cut 74 58 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_3 : cut 74 58 33 3 = true := vizMemCalc_run_74_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_4 : PLift (cut 74 58 36 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_4 : cut 74 58 36 6 = true := vizMemCalc_run_74_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_5 : PLift (cut 74 58 42 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_58_5 : cut 74 58 42 4 = true := vizMemCalc_run_74_58_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_58_6 : PLift (rest 74 58 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_58_6 : rest 74 58 46 = true := vizMemCalc_run_74_58_6.down
theorem row_74_58 : Rows 74 58 59 := single (bind run_74_58_0 (bind run_74_58_1 (bind run_74_58_2 (bind run_74_58_3 (bind run_74_58_4 (bind run_74_58_5 run_74_58_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_123_0 : PLift (cut 74 123 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_123_0 : cut 74 123 0 12 = true := vizMemCalc_run_74_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_123_1 : PLift (rest 74 123 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_123_1 : rest 74 123 12 = true := vizMemCalc_run_74_123_1.down
theorem row_74_123 : Rows 74 123 124 := single (bind run_74_123_0 run_74_123_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_134_0 : PLift (cut 74 134 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_134_0 : cut 74 134 0 2 = true := vizMemCalc_run_74_134_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_134_1 : PLift (cut 74 134 2 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_134_1 : cut 74 134 2 4 = true := vizMemCalc_run_74_134_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_134_2 : PLift (cut 74 134 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_134_2 : cut 74 134 6 3 = true := vizMemCalc_run_74_134_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_134_3 : PLift (rest 74 134 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_134_3 : rest 74 134 9 = true := vizMemCalc_run_74_134_3.down
theorem row_74_134 : Rows 74 134 135 := single (bind run_74_134_0 (bind run_74_134_1 (bind run_74_134_2 run_74_134_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_47_0 : PLift (cut 76 47 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_47_0 : cut 76 47 0 17 = true := vizMemCalc_run_76_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_47_1 : PLift (cut 76 47 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_47_1 : cut 76 47 17 12 = true := vizMemCalc_run_76_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_47_2 : PLift (cut 76 47 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_47_2 : cut 76 47 29 8 = true := vizMemCalc_run_76_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_47_3 : PLift (rest 76 47 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_47_3 : rest 76 47 37 = true := vizMemCalc_run_76_47_3.down
theorem row_76_47 : Rows 76 47 48 := single (bind run_76_47_0 (bind run_76_47_1 (bind run_76_47_2 run_76_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_81_0 : PLift (cut 76 81 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_81_0 : cut 76 81 0 14 = true := vizMemCalc_run_76_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_81_1 : PLift (rest 76 81 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_81_1 : rest 76 81 14 = true := vizMemCalc_run_76_81_1.down
theorem row_76_81 : Rows 76 81 82 := single (bind run_76_81_0 run_76_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_15_0 : PLift (rest 77 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_15_0 : rest 77 15 0 = true := vizMemCalc_run_77_15_0.down
theorem row_77_15 : Rows 77 15 16 := single run_77_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_43_0 : PLift (rest 81 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_43_0 : rest 81 43 0 = true := vizMemCalc_run_81_43_0.down
theorem row_81_43 : Rows 81 43 44 := single run_81_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_81_0 : PLift (rest 81 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_81_0 : rest 81 81 0 = true := vizMemCalc_run_81_81_0.down
theorem row_81_81 : Rows 81 81 82 := single run_81_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_67_0 : PLift (cut 82 67 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_67_0 : cut 82 67 0 13 = true := vizMemCalc_run_82_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_67_1 : PLift (rest 82 67 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_67_1 : rest 82 67 13 = true := vizMemCalc_run_82_67_1.down
theorem row_82_67 : Rows 82 67 68 := single (bind run_82_67_0 run_82_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_98_0 : PLift (cut 84 98 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_98_0 : cut 84 98 0 5 = true := vizMemCalc_run_84_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_98_1 : PLift (rest 84 98 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_98_1 : rest 84 98 5 = true := vizMemCalc_run_84_98_1.down
theorem row_84_98 : Rows 84 98 99 := single (bind run_84_98_0 run_84_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_69_0 : PLift (cut 86 69 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_69_0 : cut 86 69 0 6 = true := vizMemCalc_run_86_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_69_1 : PLift (rest 86 69 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_69_1 : rest 86 69 6 = true := vizMemCalc_run_86_69_1.down
theorem row_86_69 : Rows 86 69 70 := single (bind run_86_69_0 run_86_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_30_0 : PLift (cut 87 30 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_30_0 : cut 87 30 0 18 = true := vizMemCalc_run_87_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_30_1 : PLift (rest 87 30 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_30_1 : rest 87 30 18 = true := vizMemCalc_run_87_30_1.down
theorem row_87_30 : Rows 87 30 31 := single (bind run_87_30_0 run_87_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_81_0 : PLift (cut 88 81 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_81_0 : cut 88 81 0 11 = true := vizMemCalc_run_88_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_81_1 : PLift (cut 88 81 11 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_81_1 : cut 88 81 11 12 = true := vizMemCalc_run_88_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_81_2 : PLift (rest 88 81 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_81_2 : rest 88 81 23 = true := vizMemCalc_run_88_81_2.down
theorem row_88_81 : Rows 88 81 82 := single (bind run_88_81_0 (bind run_88_81_1 run_88_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_22_0 : PLift (cut 89 22 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_22_0 : cut 89 22 0 15 = true := vizMemCalc_run_89_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_22_1 : PLift (cut 89 22 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_22_1 : cut 89 22 15 9 = true := vizMemCalc_run_89_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_22_2 : PLift (rest 89 22 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_22_2 : rest 89 22 24 = true := vizMemCalc_run_89_22_2.down
theorem row_89_22 : Rows 89 22 23 := single (bind run_89_22_0 (bind run_89_22_1 run_89_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_92_0 : PLift (many 92 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_92_0 : many 92 0 4 = true := vizMemCalc_run_92_0.down
theorem row_92_0 : Rows 92 0 4 := block run_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_94_0 : PLift (many 94 0 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_94_0 : many 94 0 5 = true := vizMemCalc_run_94_0.down
theorem row_94_0 : Rows 94 0 5 := block run_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_82_0 : PLift (cut 97 82 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_82_0 : cut 97 82 0 16 = true := vizMemCalc_run_97_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_82_1 : PLift (rest 97 82 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_82_1 : rest 97 82 16 = true := vizMemCalc_run_97_82_1.down
theorem row_97_82 : Rows 97 82 83 := single (bind run_97_82_0 run_97_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_18_0 : PLift (cut 98 18 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_18_0 : cut 98 18 0 8 = true := vizMemCalc_run_98_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_18_1 : PLift (cut 98 18 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_18_1 : cut 98 18 8 7 = true := vizMemCalc_run_98_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_18_2 : PLift (rest 98 18 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_18_2 : rest 98 18 15 = true := vizMemCalc_run_98_18_2.down
theorem row_98_18 : Rows 98 18 19 := single (bind run_98_18_0 (bind run_98_18_1 run_98_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_93 : PLift (many 98 93 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_93 : many 98 93 2 = true := vizMemCalc_run_98_93.down
theorem row_98_93 : Rows 98 93 95 := block run_98_93

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_98 : PLift (many 98 98 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_98 : many 98 98 3 = true := vizMemCalc_run_98_98.down
theorem row_98_98 : Rows 98 98 101 := block run_98_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_7_0 : PLift (cut 101 7 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_7_0 : cut 101 7 0 11 = true := vizMemCalc_run_101_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_7_1 : PLift (rest 101 7 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_7_1 : rest 101 7 11 = true := vizMemCalc_run_101_7_1.down
theorem row_101_7 : Rows 101 7 8 := single (bind run_101_7_0 run_101_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_62_0 : PLift (cut 101 62 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_62_0 : cut 101 62 0 12 = true := vizMemCalc_run_101_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_62_1 : PLift (cut 101 62 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_62_1 : cut 101 62 12 5 = true := vizMemCalc_run_101_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_62_2 : PLift (cut 101 62 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_62_2 : cut 101 62 17 9 = true := vizMemCalc_run_101_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_62_3 : PLift (rest 101 62 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_62_3 : rest 101 62 26 = true := vizMemCalc_run_101_62_3.down
theorem row_101_62 : Rows 101 62 63 := single (bind run_101_62_0 (bind run_101_62_1 (bind run_101_62_2 run_101_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_77_0 : PLift (rest 101 77 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_77_0 : rest 101 77 0 = true := vizMemCalc_run_101_77_0.down
theorem row_101_77 : Rows 101 77 78 := single run_101_77_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_105 : PLift (many 102 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_105 : many 102 105 2 = true := vizMemCalc_run_102_105.down
theorem row_102_105 : Rows 102 105 107 := block run_102_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_113_0 : PLift (rest 102 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_113_0 : rest 102 113 0 = true := vizMemCalc_run_102_113_0.down
theorem row_102_113 : Rows 102 113 114 := single run_102_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_0_0 : PLift (rest 103 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_0_0 : rest 103 0 0 = true := vizMemCalc_run_103_0_0.down
theorem row_103_0 : Rows 103 0 1 := single run_103_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_19_0 : PLift (cut 103 19 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_19_0 : cut 103 19 0 8 = true := vizMemCalc_run_103_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_19_1 : PLift (rest 103 19 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_19_1 : rest 103 19 8 = true := vizMemCalc_run_103_19_1.down
theorem row_103_19 : Rows 103 19 20 := single (bind run_103_19_0 run_103_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_0 : PLift (cut 103 23 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_0 : cut 103 23 0 5 = true := vizMemCalc_run_103_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_1 : PLift (cut 103 23 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_1 : cut 103 23 5 2 = true := vizMemCalc_run_103_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_2 : PLift (cut 103 23 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_2 : cut 103 23 7 7 = true := vizMemCalc_run_103_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_3 : PLift (cut 103 23 14 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_3 : cut 103 23 14 3 = true := vizMemCalc_run_103_23_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_4 : PLift (cut 103 23 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_4 : cut 103 23 17 1 = true := vizMemCalc_run_103_23_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_5 : PLift (cut 103 23 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_23_5 : cut 103 23 18 2 = true := vizMemCalc_run_103_23_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_23_6 : PLift (rest 103 23 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_23_6 : rest 103 23 20 = true := vizMemCalc_run_103_23_6.down
theorem row_103_23 : Rows 103 23 24 := single (bind run_103_23_0 (bind run_103_23_1 (bind run_103_23_2 (bind run_103_23_3 (bind run_103_23_4 (bind run_103_23_5 run_103_23_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_94_0 : PLift (rest 103 94 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_94_0 : rest 103 94 0 = true := vizMemCalc_run_103_94_0.down
theorem row_103_94 : Rows 103 94 95 := single run_103_94_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_10_0 : PLift (rest 104 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_10_0 : rest 104 10 0 = true := vizMemCalc_run_104_10_0.down
theorem row_104_10 : Rows 104 10 11 := single run_104_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_37_0 : PLift (cut 105 37 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_37_0 : cut 105 37 0 24 = true := vizMemCalc_run_105_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_37_1 : PLift (cut 105 37 24 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_37_1 : cut 105 37 24 20 = true := vizMemCalc_run_105_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_37_2 : PLift (rest 105 37 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_37_2 : rest 105 37 44 = true := vizMemCalc_run_105_37_2.down
theorem row_105_37 : Rows 105 37 38 := single (bind run_105_37_0 (bind run_105_37_1 run_105_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_55_0 : PLift (cut 105 55 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_55_0 : cut 105 55 0 15 = true := vizMemCalc_run_105_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_55_1 : PLift (cut 105 55 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_55_1 : cut 105 55 15 13 = true := vizMemCalc_run_105_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_55_2 : PLift (cut 105 55 28 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_55_2 : cut 105 55 28 5 = true := vizMemCalc_run_105_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_55_3 : PLift (cut 105 55 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_55_3 : cut 105 55 33 3 = true := vizMemCalc_run_105_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_55_4 : PLift (rest 105 55 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_55_4 : rest 105 55 36 = true := vizMemCalc_run_105_55_4.down
theorem row_105_55 : Rows 105 55 56 := single (bind run_105_55_0 (bind run_105_55_1 (bind run_105_55_2 (bind run_105_55_3 run_105_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_112_10 : PLift (many 112 10 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_112_10 : many 112 10 7 = true := vizMemCalc_run_112_10.down
theorem row_112_10 : Rows 112 10 17 := block run_112_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_19_0 : PLift (cut 118 19 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_19_0 : cut 118 19 0 6 = true := vizMemCalc_run_118_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_19_1 : PLift (cut 118 19 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_19_1 : cut 118 19 6 1 = true := vizMemCalc_run_118_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_19_2 : PLift (cut 118 19 7 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_19_2 : cut 118 19 7 13 = true := vizMemCalc_run_118_19_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_19_3 : PLift (rest 118 19 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_19_3 : rest 118 19 20 = true := vizMemCalc_run_118_19_3.down
theorem row_118_19 : Rows 118 19 20 := single (bind run_118_19_0 (bind run_118_19_1 (bind run_118_19_2 run_118_19_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_79_0 : PLift (cut 118 79 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_79_0 : cut 118 79 0 8 = true := vizMemCalc_run_118_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_79_1 : PLift (cut 118 79 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_79_1 : cut 118 79 8 9 = true := vizMemCalc_run_118_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_79_2 : PLift (rest 118 79 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_79_2 : rest 118 79 17 = true := vizMemCalc_run_118_79_2.down
theorem row_118_79 : Rows 118 79 80 := single (bind run_118_79_0 (bind run_118_79_1 run_118_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_68_0 : PLift (cut 119 68 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_68_0 : cut 119 68 0 8 = true := vizMemCalc_run_119_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_68_1 : PLift (cut 119 68 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_68_1 : cut 119 68 8 9 = true := vizMemCalc_run_119_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_68_2 : PLift (rest 119 68 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_68_2 : rest 119 68 17 = true := vizMemCalc_run_119_68_2.down
theorem row_119_68 : Rows 119 68 69 := single (bind run_119_68_0 (bind run_119_68_1 run_119_68_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_70_0 : PLift (cut 119 70 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_70_0 : cut 119 70 0 6 = true := vizMemCalc_run_119_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_70_1 : PLift (cut 119 70 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_70_1 : cut 119 70 6 6 = true := vizMemCalc_run_119_70_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_70_2 : PLift (cut 119 70 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_70_2 : cut 119 70 12 3 = true := vizMemCalc_run_119_70_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_70_3 : PLift (rest 119 70 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_70_3 : rest 119 70 15 = true := vizMemCalc_run_119_70_3.down
theorem row_119_70 : Rows 119 70 71 := single (bind run_119_70_0 (bind run_119_70_1 (bind run_119_70_2 run_119_70_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_0 : PLift (many 121 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_121_0 : many 121 0 2 = true := vizMemCalc_run_121_0.down
theorem row_121_0 : Rows 121 0 2 := block run_121_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_8_0 : PLift (rest 122 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_8_0 : rest 122 8 0 = true := vizMemCalc_run_122_8_0.down
theorem row_122_8 : Rows 122 8 9 := single run_122_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_22_0 : PLift (cut 122 22 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_22_0 : cut 122 22 0 13 = true := vizMemCalc_run_122_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_22_1 : PLift (rest 122 22 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_22_1 : rest 122 22 13 = true := vizMemCalc_run_122_22_1.down
theorem row_122_22 : Rows 122 22 23 := single (bind run_122_22_0 run_122_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_105_0 : PLift (cut 122 105 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_105_0 : cut 122 105 0 6 = true := vizMemCalc_run_122_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_105_1 : PLift (rest 122 105 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_105_1 : rest 122 105 6 = true := vizMemCalc_run_122_105_1.down
theorem row_122_105 : Rows 122 105 106 := single (bind run_122_105_0 run_122_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_16 : PLift (many 124 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_124_16 : many 124 16 2 = true := vizMemCalc_run_124_16.down
theorem row_124_16 : Rows 124 16 18 := block run_124_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_27_0 : PLift (rest 125 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_27_0 : rest 125 27 0 = true := vizMemCalc_run_125_27_0.down
theorem row_125_27 : Rows 125 27 28 := single run_125_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_76_0 : PLift (cut 125 76 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_76_0 : cut 125 76 0 6 = true := vizMemCalc_run_125_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_76_1 : PLift (cut 125 76 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_76_1 : cut 125 76 6 4 = true := vizMemCalc_run_125_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_76_2 : PLift (cut 125 76 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_76_2 : cut 125 76 10 4 = true := vizMemCalc_run_125_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_76_3 : PLift (rest 125 76 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_76_3 : rest 125 76 14 = true := vizMemCalc_run_125_76_3.down
theorem row_125_76 : Rows 125 76 77 := single (bind run_125_76_0 (bind run_125_76_1 (bind run_125_76_2 run_125_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_27_0 : PLift (cut 127 27 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_27_0 : cut 127 27 0 10 = true := vizMemCalc_run_127_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_27_1 : PLift (cut 127 27 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_27_1 : cut 127 27 10 10 = true := vizMemCalc_run_127_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_27_2 : PLift (rest 127 27 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_27_2 : rest 127 27 20 = true := vizMemCalc_run_127_27_2.down
theorem row_127_27 : Rows 127 27 28 := single (bind run_127_27_0 (bind run_127_27_1 run_127_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_58 : PLift (many 127 58 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_58 : many 127 58 3 = true := vizMemCalc_run_127_58.down
theorem row_127_58 : Rows 127 58 61 := block run_127_58

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_10_0 : PLift (rest 128 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_10_0 : rest 128 10 0 = true := vizMemCalc_run_128_10_0.down
theorem row_128_10 : Rows 128 10 11 := single run_128_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_24_0 : PLift (rest 128 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_24_0 : rest 128 24 0 = true := vizMemCalc_run_128_24_0.down
theorem row_128_24 : Rows 128 24 25 := single run_128_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_17_0 : PLift (cut 129 17 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_17_0 : cut 129 17 0 35 = true := vizMemCalc_run_129_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_17_1 : PLift (rest 129 17 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_17_1 : rest 129 17 35 = true := vizMemCalc_run_129_17_1.down
theorem row_129_17 : Rows 129 17 18 := single (bind run_129_17_0 run_129_17_1)


end KTen.SupportBatch
