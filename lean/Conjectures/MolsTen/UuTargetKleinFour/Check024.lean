import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_15 : PLift (many 20 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_15 : many 20 15 2 = true := vizMemCalc_run_20_15.down
theorem row_20_15 : Rows 20 15 17 := block run_20_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_27_0 : PLift (rest 20 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_20_27_0 : rest 20 27 0 = true := vizMemCalc_run_20_27_0.down
theorem row_20_27 : Rows 20 27 28 := single run_20_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_20_0 : PLift (cut 25 20 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_20_0 : cut 25 20 0 8 = true := vizMemCalc_run_25_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_20_1 : PLift (rest 25 20 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_20_1 : rest 25 20 8 = true := vizMemCalc_run_25_20_1.down
theorem row_25_20 : Rows 25 20 21 := single (bind run_25_20_0 run_25_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_20 : PLift (many 26 20 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_20 : many 26 20 6 = true := vizMemCalc_run_26_20.down
theorem row_26_20 : Rows 26 20 26 := block run_26_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_42_0 : PLift (cut 28 42 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_42_0 : cut 28 42 0 9 = true := vizMemCalc_run_28_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_42_1 : PLift (cut 28 42 9 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_42_1 : cut 28 42 9 13 = true := vizMemCalc_run_28_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_42_2 : PLift (rest 28 42 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_42_2 : rest 28 42 22 = true := vizMemCalc_run_28_42_2.down
theorem row_28_42 : Rows 28 42 43 := single (bind run_28_42_0 (bind run_28_42_1 run_28_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_30_4 : PLift (many 30 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_30_4 : many 30 4 2 = true := vizMemCalc_run_30_4.down
theorem row_30_4 : Rows 30 4 6 := block run_30_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_15 : PLift (many 36 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_36_15 : many 36 15 2 = true := vizMemCalc_run_36_15.down
theorem row_36_15 : Rows 36 15 17 := block run_36_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_0 : PLift (cut 46 36 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_36_0 : cut 46 36 0 10 = true := vizMemCalc_run_46_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_1 : PLift (cut 46 36 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_36_1 : cut 46 36 10 7 = true := vizMemCalc_run_46_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_2 : PLift (cut 46 36 17 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_36_2 : cut 46 36 17 5 = true := vizMemCalc_run_46_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_3 : PLift (cut 46 36 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_36_3 : cut 46 36 22 5 = true := vizMemCalc_run_46_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_4 : PLift (cut 46 36 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_36_4 : cut 46 36 27 5 = true := vizMemCalc_run_46_36_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_36_5 : PLift (rest 46 36 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_36_5 : rest 46 36 32 = true := vizMemCalc_run_46_36_5.down
theorem row_46_36 : Rows 46 36 37 := single (bind run_46_36_0 (bind run_46_36_1 (bind run_46_36_2 (bind run_46_36_3 (bind run_46_36_4 run_46_36_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_26_0 : PLift (cut 47 26 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_26_0 : cut 47 26 0 25 = true := vizMemCalc_run_47_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_26_1 : PLift (rest 47 26 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_26_1 : rest 47 26 25 = true := vizMemCalc_run_47_26_1.down
theorem row_47_26 : Rows 47 26 27 := single (bind run_47_26_0 run_47_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_38_0 : PLift (cut 47 38 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_38_0 : cut 47 38 0 16 = true := vizMemCalc_run_47_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_38_1 : PLift (cut 47 38 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_38_1 : cut 47 38 16 4 = true := vizMemCalc_run_47_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_38_2 : PLift (cut 47 38 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_38_2 : cut 47 38 20 9 = true := vizMemCalc_run_47_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_38_3 : PLift (cut 47 38 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_38_3 : cut 47 38 29 3 = true := vizMemCalc_run_47_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_38_4 : PLift (rest 47 38 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_38_4 : rest 47 38 32 = true := vizMemCalc_run_47_38_4.down
theorem row_47_38 : Rows 47 38 39 := single (bind run_47_38_0 (bind run_47_38_1 (bind run_47_38_2 (bind run_47_38_3 run_47_38_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_97_0 : PLift (rest 47 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_97_0 : rest 47 97 0 = true := vizMemCalc_run_47_97_0.down
theorem row_47_97 : Rows 47 97 98 := single run_47_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_45_0 : PLift (cut 48 45 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_45_0 : cut 48 45 0 20 = true := vizMemCalc_run_48_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_45_1 : PLift (cut 48 45 20 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_45_1 : cut 48 45 20 16 = true := vizMemCalc_run_48_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_45_2 : PLift (rest 48 45 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_45_2 : rest 48 45 36 = true := vizMemCalc_run_48_45_2.down
theorem row_48_45 : Rows 48 45 46 := single (bind run_48_45_0 (bind run_48_45_1 run_48_45_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_60_0 : PLift (cut 48 60 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_60_0 : cut 48 60 0 16 = true := vizMemCalc_run_48_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_60_1 : PLift (cut 48 60 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_60_1 : cut 48 60 16 10 = true := vizMemCalc_run_48_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_60_2 : PLift (rest 48 60 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_60_2 : rest 48 60 26 = true := vizMemCalc_run_48_60_2.down
theorem row_48_60 : Rows 48 60 61 := single (bind run_48_60_0 (bind run_48_60_1 run_48_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_30_0 : PLift (cut 49 30 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_30_0 : cut 49 30 0 27 = true := vizMemCalc_run_49_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_30_1 : PLift (rest 49 30 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_30_1 : rest 49 30 27 = true := vizMemCalc_run_49_30_1.down
theorem row_49_30 : Rows 49 30 31 := single (bind run_49_30_0 run_49_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_85_0 : PLift (cut 49 85 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_85_0 : cut 49 85 0 21 = true := vizMemCalc_run_49_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_85_1 : PLift (rest 49 85 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_85_1 : rest 49 85 21 = true := vizMemCalc_run_49_85_1.down
theorem row_49_85 : Rows 49 85 86 := single (bind run_49_85_0 run_49_85_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_42_0 : PLift (cut 50 42 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_42_0 : cut 50 42 0 13 = true := vizMemCalc_run_50_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_42_1 : PLift (cut 50 42 13 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_42_1 : cut 50 42 13 15 = true := vizMemCalc_run_50_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_42_2 : PLift (cut 50 42 28 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_42_2 : cut 50 42 28 15 = true := vizMemCalc_run_50_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_42_3 : PLift (rest 50 42 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_42_3 : rest 50 42 43 = true := vizMemCalc_run_50_42_3.down
theorem row_50_42 : Rows 50 42 43 := single (bind run_50_42_0 (bind run_50_42_1 (bind run_50_42_2 run_50_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_114_0 : PLift (rest 50 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_114_0 : rest 50 114 0 = true := vizMemCalc_run_50_114_0.down
theorem row_50_114 : Rows 50 114 115 := single run_50_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_15_0 : PLift (rest 51 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_15_0 : rest 51 15 0 = true := vizMemCalc_run_51_15_0.down
theorem row_51_15 : Rows 51 15 16 := single run_51_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_25_0 : PLift (cut 52 25 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_25_0 : cut 52 25 0 20 = true := vizMemCalc_run_52_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_25_1 : PLift (cut 52 25 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_25_1 : cut 52 25 20 14 = true := vizMemCalc_run_52_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_25_2 : PLift (rest 52 25 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_25_2 : rest 52 25 34 = true := vizMemCalc_run_52_25_2.down
theorem row_52_25 : Rows 52 25 26 := single (bind run_52_25_0 (bind run_52_25_1 run_52_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_67_0 : PLift (cut 52 67 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_67_0 : cut 52 67 0 13 = true := vizMemCalc_run_52_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_67_1 : PLift (rest 52 67 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_67_1 : rest 52 67 13 = true := vizMemCalc_run_52_67_1.down
theorem row_52_67 : Rows 52 67 68 := single (bind run_52_67_0 run_52_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_68_0 : PLift (cut 52 68 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_68_0 : cut 52 68 0 9 = true := vizMemCalc_run_52_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_68_1 : PLift (cut 52 68 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_68_1 : cut 52 68 9 4 = true := vizMemCalc_run_52_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_68_2 : PLift (cut 52 68 13 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_68_2 : cut 52 68 13 3 = true := vizMemCalc_run_52_68_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_68_3 : PLift (rest 52 68 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_68_3 : rest 52 68 16 = true := vizMemCalc_run_52_68_3.down
theorem row_52_68 : Rows 52 68 69 := single (bind run_52_68_0 (bind run_52_68_1 (bind run_52_68_2 run_52_68_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_89 : PLift (many 54 89 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_89 : many 54 89 3 = true := vizMemCalc_run_54_89.down
theorem row_54_89 : Rows 54 89 92 := block run_54_89

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_96_0 : PLift (cut 55 96 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_96_0 : cut 55 96 0 5 = true := vizMemCalc_run_55_96_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_96_1 : PLift (cut 55 96 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_96_1 : cut 55 96 5 5 = true := vizMemCalc_run_55_96_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_96_2 : PLift (rest 55 96 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_96_2 : rest 55 96 10 = true := vizMemCalc_run_55_96_2.down
theorem row_55_96 : Rows 55 96 97 := single (bind run_55_96_0 (bind run_55_96_1 run_55_96_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_106_0 : PLift (rest 59 106 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_106_0 : rest 59 106 0 = true := vizMemCalc_run_59_106_0.down
theorem row_59_106 : Rows 59 106 107 := single run_59_106_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_128_0 : PLift (cut 59 128 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_128_0 : cut 59 128 0 9 = true := vizMemCalc_run_59_128_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_128_1 : PLift (rest 59 128 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_128_1 : rest 59 128 9 = true := vizMemCalc_run_59_128_1.down
theorem row_59_128 : Rows 59 128 129 := single (bind run_59_128_0 run_59_128_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_11_0 : PLift (cut 63 11 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_11_0 : cut 63 11 0 10 = true := vizMemCalc_run_63_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_11_1 : PLift (rest 63 11 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_11_1 : rest 63 11 10 = true := vizMemCalc_run_63_11_1.down
theorem row_63_11 : Rows 63 11 12 := single (bind run_63_11_0 run_63_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_69_0 : PLift (cut 63 69 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_69_0 : cut 63 69 0 8 = true := vizMemCalc_run_63_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_69_1 : PLift (rest 63 69 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_69_1 : rest 63 69 8 = true := vizMemCalc_run_63_69_1.down
theorem row_63_69 : Rows 63 69 70 := single (bind run_63_69_0 run_63_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_19_0 : PLift (rest 67 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_19_0 : rest 67 19 0 = true := vizMemCalc_run_67_19_0.down
theorem row_67_19 : Rows 67 19 20 := single run_67_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_61_0 : PLift (cut 67 61 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_61_0 : cut 67 61 0 1 = true := vizMemCalc_run_67_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_61_1 : PLift (cut 67 61 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_61_1 : cut 67 61 1 3 = true := vizMemCalc_run_67_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_61_2 : PLift (rest 67 61 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_61_2 : rest 67 61 4 = true := vizMemCalc_run_67_61_2.down
theorem row_67_61 : Rows 67 61 62 := single (bind run_67_61_0 (bind run_67_61_1 run_67_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_14_0 : PLift (rest 68 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_14_0 : rest 68 14 0 = true := vizMemCalc_run_68_14_0.down
theorem row_68_14 : Rows 68 14 15 := single run_68_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_42_0 : PLift (rest 68 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_42_0 : rest 68 42 0 = true := vizMemCalc_run_68_42_0.down
theorem row_68_42 : Rows 68 42 43 := single run_68_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_56_0 : PLift (cut 70 56 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_56_0 : cut 70 56 0 23 = true := vizMemCalc_run_70_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_56_1 : PLift (rest 70 56 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_56_1 : rest 70 56 23 = true := vizMemCalc_run_70_56_1.down
theorem row_70_56 : Rows 70 56 57 := single (bind run_70_56_0 run_70_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_83_0 : PLift (cut 71 83 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_83_0 : cut 71 83 0 9 = true := vizMemCalc_run_71_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_83_1 : PLift (cut 71 83 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_83_1 : cut 71 83 9 9 = true := vizMemCalc_run_71_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_83_2 : PLift (cut 71 83 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_83_2 : cut 71 83 18 3 = true := vizMemCalc_run_71_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_83_3 : PLift (rest 71 83 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_83_3 : rest 71 83 21 = true := vizMemCalc_run_71_83_3.down
theorem row_71_83 : Rows 71 83 84 := single (bind run_71_83_0 (bind run_71_83_1 (bind run_71_83_2 run_71_83_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_9_0 : PLift (rest 73 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_9_0 : rest 73 9 0 = true := vizMemCalc_run_73_9_0.down
theorem row_73_9 : Rows 73 9 10 := single run_73_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_0 : PLift (cut 74 56 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_0 : cut 74 56 0 3 = true := vizMemCalc_run_74_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_1 : PLift (cut 74 56 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_1 : cut 74 56 3 7 = true := vizMemCalc_run_74_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_2 : PLift (cut 74 56 10 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_2 : cut 74 56 10 14 = true := vizMemCalc_run_74_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_3 : PLift (cut 74 56 24 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_3 : cut 74 56 24 13 = true := vizMemCalc_run_74_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_4 : PLift (cut 74 56 37 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_4 : cut 74 56 37 1 = true := vizMemCalc_run_74_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_5 : PLift (cut 74 56 38 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_5 : cut 74 56 38 4 = true := vizMemCalc_run_74_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_6 : PLift (cut 74 56 42 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_56_6 : cut 74 56 42 2 = true := vizMemCalc_run_74_56_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_56_7 : PLift (rest 74 56 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_56_7 : rest 74 56 44 = true := vizMemCalc_run_74_56_7.down
theorem row_74_56 : Rows 74 56 57 := single (bind run_74_56_0 (bind run_74_56_1 (bind run_74_56_2 (bind run_74_56_3 (bind run_74_56_4 (bind run_74_56_5 (bind run_74_56_6 run_74_56_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_68_0 : PLift (cut 74 68 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_68_0 : cut 74 68 0 18 = true := vizMemCalc_run_74_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_68_1 : PLift (rest 74 68 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_68_1 : rest 74 68 18 = true := vizMemCalc_run_74_68_1.down
theorem row_74_68 : Rows 74 68 69 := single (bind run_74_68_0 run_74_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_7_0 : PLift (rest 75 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_7_0 : rest 75 7 0 = true := vizMemCalc_run_75_7_0.down
theorem row_75_7 : Rows 75 7 8 := single run_75_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_34_0 : PLift (cut 75 34 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_34_0 : cut 75 34 0 19 = true := vizMemCalc_run_75_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_34_1 : PLift (cut 75 34 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_34_1 : cut 75 34 19 8 = true := vizMemCalc_run_75_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_34_2 : PLift (cut 75 34 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_34_2 : cut 75 34 27 7 = true := vizMemCalc_run_75_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_34_3 : PLift (rest 75 34 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_34_3 : rest 75 34 34 = true := vizMemCalc_run_75_34_3.down
theorem row_75_34 : Rows 75 34 35 := single (bind run_75_34_0 (bind run_75_34_1 (bind run_75_34_2 run_75_34_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_42_0 : PLift (cut 76 42 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_42_0 : cut 76 42 0 39 = true := vizMemCalc_run_76_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_42_1 : PLift (rest 76 42 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_42_1 : rest 76 42 39 = true := vizMemCalc_run_76_42_1.down
theorem row_76_42 : Rows 76 42 43 := single (bind run_76_42_0 run_76_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_91_0 : PLift (cut 76 91 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_91_0 : cut 76 91 0 8 = true := vizMemCalc_run_76_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_91_1 : PLift (cut 76 91 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_91_1 : cut 76 91 8 11 = true := vizMemCalc_run_76_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_91_2 : PLift (cut 76 91 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_91_2 : cut 76 91 19 3 = true := vizMemCalc_run_76_91_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_91_3 : PLift (rest 76 91 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_91_3 : rest 76 91 22 = true := vizMemCalc_run_76_91_3.down
theorem row_76_91 : Rows 76 91 92 := single (bind run_76_91_0 (bind run_76_91_1 (bind run_76_91_2 run_76_91_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_63_0 : PLift (rest 81 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_63_0 : rest 81 63 0 = true := vizMemCalc_run_81_63_0.down
theorem row_81_63 : Rows 81 63 64 := single run_81_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_73_0 : PLift (cut 82 73 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_73_0 : cut 82 73 0 5 = true := vizMemCalc_run_82_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_73_1 : PLift (rest 82 73 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_73_1 : rest 82 73 5 = true := vizMemCalc_run_82_73_1.down
theorem row_82_73 : Rows 82 73 74 := single (bind run_82_73_0 run_82_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_1 : PLift (many 84 1 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_1 : many 84 1 2 = true := vizMemCalc_run_84_1.down
theorem row_84_1 : Rows 84 1 3 := block run_84_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_18_0 : PLift (cut 86 18 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_18_0 : cut 86 18 0 3 = true := vizMemCalc_run_86_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_18_1 : PLift (rest 86 18 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_18_1 : rest 86 18 3 = true := vizMemCalc_run_86_18_1.down
theorem row_86_18 : Rows 86 18 19 := single (bind run_86_18_0 run_86_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_0_0 : PLift (cut 87 0 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_0_0 : cut 87 0 0 16 = true := vizMemCalc_run_87_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_0_1 : PLift (cut 87 0 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_0_1 : cut 87 0 16 4 = true := vizMemCalc_run_87_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_0_2 : PLift (rest 87 0 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_0_2 : rest 87 0 20 = true := vizMemCalc_run_87_0_2.down
theorem row_87_0 : Rows 87 0 1 := single (bind run_87_0_0 (bind run_87_0_1 run_87_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_39_0 : PLift (rest 87 39 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_39_0 : rest 87 39 0 = true := vizMemCalc_run_87_39_0.down
theorem row_87_39 : Rows 87 39 40 := single run_87_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_70_0 : PLift (rest 87 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_70_0 : rest 87 70 0 = true := vizMemCalc_run_87_70_0.down
theorem row_87_70 : Rows 87 70 71 := single run_87_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_50_0 : PLift (cut 88 50 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_50_0 : cut 88 50 0 34 = true := vizMemCalc_run_88_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_50_1 : PLift (rest 88 50 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_50_1 : rest 88 50 34 = true := vizMemCalc_run_88_50_1.down
theorem row_88_50 : Rows 88 50 51 := single (bind run_88_50_0 run_88_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_0 : PLift (cut 90 61 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_0 : cut 90 61 0 9 = true := vizMemCalc_run_90_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_1 : PLift (cut 90 61 9 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_1 : cut 90 61 9 13 = true := vizMemCalc_run_90_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_2 : PLift (cut 90 61 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_2 : cut 90 61 22 6 = true := vizMemCalc_run_90_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_3 : PLift (cut 90 61 28 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_3 : cut 90 61 28 7 = true := vizMemCalc_run_90_61_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_4 : PLift (cut 90 61 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_4 : cut 90 61 35 4 = true := vizMemCalc_run_90_61_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_5 : PLift (cut 90 61 39 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_61_5 : cut 90 61 39 8 = true := vizMemCalc_run_90_61_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_61_6 : PLift (rest 90 61 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_61_6 : rest 90 61 47 = true := vizMemCalc_run_90_61_6.down
theorem row_90_61 : Rows 90 61 62 := single (bind run_90_61_0 (bind run_90_61_1 (bind run_90_61_2 (bind run_90_61_3 (bind run_90_61_4 (bind run_90_61_5 run_90_61_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_89_0 : PLift (cut 90 89 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_89_0 : cut 90 89 0 9 = true := vizMemCalc_run_90_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_89_1 : PLift (cut 90 89 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_89_1 : cut 90 89 9 10 = true := vizMemCalc_run_90_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_89_2 : PLift (cut 90 89 19 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_89_2 : cut 90 89 19 10 = true := vizMemCalc_run_90_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_89_3 : PLift (rest 90 89 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_89_3 : rest 90 89 29 = true := vizMemCalc_run_90_89_3.down
theorem row_90_89 : Rows 90 89 90 := single (bind run_90_89_0 (bind run_90_89_1 (bind run_90_89_2 run_90_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_95_4_0 : PLift (cut 95 4 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_95_4_0 : cut 95 4 0 2 = true := vizMemCalc_run_95_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_95_4_1 : PLift (rest 95 4 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_95_4_1 : rest 95 4 2 = true := vizMemCalc_run_95_4_1.down
theorem row_95_4 : Rows 95 4 5 := single (bind run_95_4_0 run_95_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_94 : PLift (many 97 94 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_94 : many 97 94 4 = true := vizMemCalc_run_97_94.down
theorem row_97_94 : Rows 97 94 98 := block run_97_94

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_0_0 : PLift (rest 98 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_0_0 : rest 98 0 0 = true := vizMemCalc_run_98_0_0.down
theorem row_98_0 : Rows 98 0 1 := single run_98_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_85_0 : PLift (cut 98 85 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_85_0 : cut 98 85 0 8 = true := vizMemCalc_run_98_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_85_1 : PLift (cut 98 85 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_85_1 : cut 98 85 8 2 = true := vizMemCalc_run_98_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_85_2 : PLift (cut 98 85 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_85_2 : cut 98 85 10 3 = true := vizMemCalc_run_98_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_85_3 : PLift (rest 98 85 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_85_3 : rest 98 85 13 = true := vizMemCalc_run_98_85_3.down
theorem row_98_85 : Rows 98 85 86 := single (bind run_98_85_0 (bind run_98_85_1 (bind run_98_85_2 run_98_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_3_0 : PLift (cut 100 3 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_3_0 : cut 100 3 0 3 = true := vizMemCalc_run_100_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_3_1 : PLift (rest 100 3 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_3_1 : rest 100 3 3 = true := vizMemCalc_run_100_3_1.down
theorem row_100_3 : Rows 100 3 4 := single (bind run_100_3_0 run_100_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_34_0 : PLift (cut 100 34 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_34_0 : cut 100 34 0 7 = true := vizMemCalc_run_100_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_34_1 : PLift (cut 100 34 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_34_1 : cut 100 34 7 2 = true := vizMemCalc_run_100_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_34_2 : PLift (rest 100 34 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_34_2 : rest 100 34 9 = true := vizMemCalc_run_100_34_2.down
theorem row_100_34 : Rows 100 34 35 := single (bind run_100_34_0 (bind run_100_34_1 run_100_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_16_0 : PLift (rest 101 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_16_0 : rest 101 16 0 = true := vizMemCalc_run_101_16_0.down
theorem row_101_16 : Rows 101 16 17 := single run_101_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_29_0 : PLift (cut 103 29 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_29_0 : cut 103 29 0 9 = true := vizMemCalc_run_103_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_29_1 : PLift (cut 103 29 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_29_1 : cut 103 29 9 10 = true := vizMemCalc_run_103_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_29_2 : PLift (rest 103 29 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_29_2 : rest 103 29 19 = true := vizMemCalc_run_103_29_2.down
theorem row_103_29 : Rows 103 29 30 := single (bind run_103_29_0 (bind run_103_29_1 run_103_29_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_39_0 : PLift (cut 103 39 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_39_0 : cut 103 39 0 8 = true := vizMemCalc_run_103_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_39_1 : PLift (cut 103 39 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_39_1 : cut 103 39 8 4 = true := vizMemCalc_run_103_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_39_2 : PLift (cut 103 39 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_39_2 : cut 103 39 12 10 = true := vizMemCalc_run_103_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_39_3 : PLift (rest 103 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_39_3 : rest 103 39 22 = true := vizMemCalc_run_103_39_3.down
theorem row_103_39 : Rows 103 39 40 := single (bind run_103_39_0 (bind run_103_39_1 (bind run_103_39_2 run_103_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_53_0 : PLift (cut 103 53 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_53_0 : cut 103 53 0 18 = true := vizMemCalc_run_103_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_53_1 : PLift (rest 103 53 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_53_1 : rest 103 53 18 = true := vizMemCalc_run_103_53_1.down
theorem row_103_53 : Rows 103 53 54 := single (bind run_103_53_0 run_103_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_73_0 : PLift (cut 103 73 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_73_0 : cut 103 73 0 10 = true := vizMemCalc_run_103_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_73_1 : PLift (rest 103 73 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_73_1 : rest 103 73 10 = true := vizMemCalc_run_103_73_1.down
theorem row_103_73 : Rows 103 73 74 := single (bind run_103_73_0 run_103_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_19 : PLift (many 104 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_19 : many 104 19 2 = true := vizMemCalc_run_104_19.down
theorem row_104_19 : Rows 104 19 21 := block run_104_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_17_0 : PLift (rest 113 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_17_0 : rest 113 17 0 = true := vizMemCalc_run_113_17_0.down
theorem row_113_17 : Rows 113 17 18 := single run_113_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_56_0 : PLift (cut 118 56 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_56_0 : cut 118 56 0 17 = true := vizMemCalc_run_118_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_56_1 : PLift (cut 118 56 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_56_1 : cut 118 56 17 6 = true := vizMemCalc_run_118_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_56_2 : PLift (rest 118 56 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_56_2 : rest 118 56 23 = true := vizMemCalc_run_118_56_2.down
theorem row_118_56 : Rows 118 56 57 := single (bind run_118_56_0 (bind run_118_56_1 run_118_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_10_0 : PLift (rest 119 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_10_0 : rest 119 10 0 = true := vizMemCalc_run_119_10_0.down
theorem row_119_10 : Rows 119 10 11 := single run_119_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_80_0 : PLift (cut 119 80 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_80_0 : cut 119 80 0 5 = true := vizMemCalc_run_119_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_80_1 : PLift (cut 119 80 5 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_80_1 : cut 119 80 5 7 = true := vizMemCalc_run_119_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_80_2 : PLift (cut 119 80 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_80_2 : cut 119 80 12 2 = true := vizMemCalc_run_119_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_80_3 : PLift (cut 119 80 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_80_3 : cut 119 80 14 4 = true := vizMemCalc_run_119_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_80_4 : PLift (rest 119 80 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_80_4 : rest 119 80 18 = true := vizMemCalc_run_119_80_4.down
theorem row_119_80 : Rows 119 80 81 := single (bind run_119_80_0 (bind run_119_80_1 (bind run_119_80_2 (bind run_119_80_3 run_119_80_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_107_0 : PLift (rest 119 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_107_0 : rest 119 107 0 = true := vizMemCalc_run_119_107_0.down
theorem row_119_107 : Rows 119 107 108 := single run_119_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_126_0 : PLift (cut 119 126 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_126_0 : cut 119 126 0 7 = true := vizMemCalc_run_119_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_126_1 : PLift (cut 119 126 7 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_126_1 : cut 119 126 7 3 = true := vizMemCalc_run_119_126_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_126_2 : PLift (rest 119 126 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_126_2 : rest 119 126 10 = true := vizMemCalc_run_119_126_2.down
theorem row_119_126 : Rows 119 126 127 := single (bind run_119_126_0 (bind run_119_126_1 run_119_126_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_11_0 : PLift (rest 122 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_11_0 : rest 122 11 0 = true := vizMemCalc_run_122_11_0.down
theorem row_122_11 : Rows 122 11 12 := single run_122_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_27_0 : PLift (cut 124 27 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_27_0 : cut 124 27 0 8 = true := vizMemCalc_run_124_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_27_1 : PLift (cut 124 27 8 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_27_1 : cut 124 27 8 13 = true := vizMemCalc_run_124_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_27_2 : PLift (rest 124 27 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_27_2 : rest 124 27 21 = true := vizMemCalc_run_124_27_2.down
theorem row_124_27 : Rows 124 27 28 := single (bind run_124_27_0 (bind run_124_27_1 run_124_27_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_43_0 : PLift (cut 125 43 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_43_0 : cut 125 43 0 9 = true := vizMemCalc_run_125_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_43_1 : PLift (cut 125 43 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_43_1 : cut 125 43 9 10 = true := vizMemCalc_run_125_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_43_2 : PLift (cut 125 43 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_43_2 : cut 125 43 19 8 = true := vizMemCalc_run_125_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_43_3 : PLift (cut 125 43 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_43_3 : cut 125 43 27 4 = true := vizMemCalc_run_125_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_43_4 : PLift (rest 125 43 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_43_4 : rest 125 43 31 = true := vizMemCalc_run_125_43_4.down
theorem row_125_43 : Rows 125 43 44 := single (bind run_125_43_0 (bind run_125_43_1 (bind run_125_43_2 (bind run_125_43_3 run_125_43_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_13_0 : PLift (rest 126 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_13_0 : rest 126 13 0 = true := vizMemCalc_run_126_13_0.down
theorem row_126_13 : Rows 126 13 14 := single run_126_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_36_0 : PLift (cut 127 36 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_36_0 : cut 127 36 0 17 = true := vizMemCalc_run_127_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_36_1 : PLift (rest 127 36 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_36_1 : rest 127 36 17 = true := vizMemCalc_run_127_36_1.down
theorem row_127_36 : Rows 127 36 37 := single (bind run_127_36_0 run_127_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_56_0 : PLift (rest 128 56 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_56_0 : rest 128 56 0 = true := vizMemCalc_run_128_56_0.down
theorem row_128_56 : Rows 128 56 57 := single run_128_56_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_108 : PLift (many 129 108 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_129_108 : many 129 108 2 = true := vizMemCalc_run_129_108.down
theorem row_129_108 : Rows 129 108 110 := block run_129_108

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_7_0 : PLift (cut 130 7 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_7_0 : cut 130 7 0 6 = true := vizMemCalc_run_130_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_7_1 : PLift (rest 130 7 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_7_1 : rest 130 7 6 = true := vizMemCalc_run_130_7_1.down
theorem row_130_7 : Rows 130 7 8 := single (bind run_130_7_0 run_130_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_15_0 : PLift (rest 130 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_15_0 : rest 130 15 0 = true := vizMemCalc_run_130_15_0.down
theorem row_130_15 : Rows 130 15 16 := single run_130_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_25 : PLift (many 130 25 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_25 : many 130 25 3 = true := vizMemCalc_run_130_25.down
theorem row_130_25 : Rows 130 25 28 := block run_130_25


end KTen.SupportBatch
