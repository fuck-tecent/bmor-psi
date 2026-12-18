import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_4_0 : PLift (many 4 0 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_4_0 : many 4 0 8 = true := vizMemCalc_run_4_0.down
theorem row_4_0 : Rows 4 0 8 := block run_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_45 : PLift (many 23 45 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_45 : many 23 45 5 = true := vizMemCalc_run_23_45.down
theorem row_23_45 : Rows 23 45 50 := block run_23_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_13_0 : PLift (rest 25 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_13_0 : rest 25 13 0 = true := vizMemCalc_run_25_13_0.down
theorem row_25_13 : Rows 25 13 14 := single run_25_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_11 : PLift (many 35 11 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_35_11 : many 35 11 6 = true := vizMemCalc_run_35_11.down
theorem row_35_11 : Rows 35 11 17 := block run_35_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_24_0 : PLift (cut 46 24 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_24_0 : cut 46 24 0 9 = true := vizMemCalc_run_46_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_24_1 : PLift (cut 46 24 9 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_24_1 : cut 46 24 9 1 = true := vizMemCalc_run_46_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_24_2 : PLift (cut 46 24 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_24_2 : cut 46 24 10 4 = true := vizMemCalc_run_46_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_24_3 : PLift (cut 46 24 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_24_3 : cut 46 24 14 10 = true := vizMemCalc_run_46_24_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_24_4 : PLift (rest 46 24 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_24_4 : rest 46 24 24 = true := vizMemCalc_run_46_24_4.down
theorem row_46_24 : Rows 46 24 25 := single (bind run_46_24_0 (bind run_46_24_1 (bind run_46_24_2 (bind run_46_24_3 run_46_24_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_28_0 : PLift (cut 46 28 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_28_0 : cut 46 28 0 17 = true := vizMemCalc_run_46_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_28_1 : PLift (rest 46 28 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_28_1 : rest 46 28 17 = true := vizMemCalc_run_46_28_1.down
theorem row_46_28 : Rows 46 28 29 := single (bind run_46_28_0 run_46_28_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_0 : PLift (cut 48 47 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_47_0 : cut 48 47 0 10 = true := vizMemCalc_run_48_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_1 : PLift (cut 48 47 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_47_1 : cut 48 47 10 4 = true := vizMemCalc_run_48_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_2 : PLift (cut 48 47 14 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_47_2 : cut 48 47 14 7 = true := vizMemCalc_run_48_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_3 : PLift (cut 48 47 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_47_3 : cut 48 47 21 1 = true := vizMemCalc_run_48_47_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_4 : PLift (cut 48 47 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_47_4 : cut 48 47 22 1 = true := vizMemCalc_run_48_47_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_47_5 : PLift (rest 48 47 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_47_5 : rest 48 47 23 = true := vizMemCalc_run_48_47_5.down
theorem row_48_47 : Rows 48 47 48 := single (bind run_48_47_0 (bind run_48_47_1 (bind run_48_47_2 (bind run_48_47_3 (bind run_48_47_4 run_48_47_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_60_0 : PLift (cut 49 60 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_60_0 : cut 49 60 0 15 = true := vizMemCalc_run_49_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_60_1 : PLift (cut 49 60 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_60_1 : cut 49 60 15 10 = true := vizMemCalc_run_49_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_60_2 : PLift (cut 49 60 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_60_2 : cut 49 60 25 13 = true := vizMemCalc_run_49_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_60_3 : PLift (rest 49 60 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_60_3 : rest 49 60 38 = true := vizMemCalc_run_49_60_3.down
theorem row_49_60 : Rows 49 60 61 := single (bind run_49_60_0 (bind run_49_60_1 (bind run_49_60_2 run_49_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_67_0 : PLift (rest 49 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_67_0 : rest 49 67 0 = true := vizMemCalc_run_49_67_0.down
theorem row_49_67 : Rows 49 67 68 := single run_49_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_111_0 : PLift (rest 49 111 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_111_0 : rest 49 111 0 = true := vizMemCalc_run_49_111_0.down
theorem row_49_111 : Rows 49 111 112 := single run_49_111_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_114_0 : PLift (rest 49 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_114_0 : rest 49 114 0 = true := vizMemCalc_run_49_114_0.down
theorem row_49_114 : Rows 49 114 115 := single run_49_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_72_0 : PLift (rest 51 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_72_0 : rest 51 72 0 = true := vizMemCalc_run_51_72_0.down
theorem row_51_72 : Rows 51 72 73 := single run_51_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_9_0 : PLift (rest 52 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_9_0 : rest 52 9 0 = true := vizMemCalc_run_52_9_0.down
theorem row_52_9 : Rows 52 9 10 := single run_52_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_60_0 : PLift (cut 52 60 0 42 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_60_0 : cut 52 60 0 42 = true := vizMemCalc_run_52_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_60_1 : PLift (rest 52 60 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_60_1 : rest 52 60 42 = true := vizMemCalc_run_52_60_1.down
theorem row_52_60 : Rows 52 60 61 := single (bind run_52_60_0 run_52_60_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_132_0 : PLift (cut 52 132 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_132_0 : cut 52 132 0 5 = true := vizMemCalc_run_52_132_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_132_1 : PLift (cut 52 132 5 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_132_1 : cut 52 132 5 6 = true := vizMemCalc_run_52_132_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_132_2 : PLift (rest 52 132 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_132_2 : rest 52 132 11 = true := vizMemCalc_run_52_132_2.down
theorem row_52_132 : Rows 52 132 133 := single (bind run_52_132_0 (bind run_52_132_1 run_52_132_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_78_0 : PLift (cut 54 78 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_78_0 : cut 54 78 0 15 = true := vizMemCalc_run_54_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_78_1 : PLift (cut 54 78 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_78_1 : cut 54 78 15 7 = true := vizMemCalc_run_54_78_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_78_2 : PLift (cut 54 78 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_78_2 : cut 54 78 22 4 = true := vizMemCalc_run_54_78_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_78_3 : PLift (rest 54 78 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_78_3 : rest 54 78 26 = true := vizMemCalc_run_54_78_3.down
theorem row_54_78 : Rows 54 78 79 := single (bind run_54_78_0 (bind run_54_78_1 (bind run_54_78_2 run_54_78_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_37_0 : PLift (rest 55 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_37_0 : rest 55 37 0 = true := vizMemCalc_run_55_37_0.down
theorem row_55_37 : Rows 55 37 38 := single run_55_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_12_0 : PLift (cut 59 12 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_12_0 : cut 59 12 0 8 = true := vizMemCalc_run_59_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_12_1 : PLift (cut 59 12 8 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_12_1 : cut 59 12 8 11 = true := vizMemCalc_run_59_12_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_12_2 : PLift (cut 59 12 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_12_2 : cut 59 12 19 8 = true := vizMemCalc_run_59_12_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_12_3 : PLift (cut 59 12 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_12_3 : cut 59 12 27 3 = true := vizMemCalc_run_59_12_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_12_4 : PLift (rest 59 12 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_12_4 : rest 59 12 30 = true := vizMemCalc_run_59_12_4.down
theorem row_59_12 : Rows 59 12 13 := single (bind run_59_12_0 (bind run_59_12_1 (bind run_59_12_2 (bind run_59_12_3 run_59_12_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_38_0 : PLift (cut 59 38 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_38_0 : cut 59 38 0 23 = true := vizMemCalc_run_59_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_38_1 : PLift (cut 59 38 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_38_1 : cut 59 38 23 9 = true := vizMemCalc_run_59_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_38_2 : PLift (rest 59 38 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_38_2 : rest 59 38 32 = true := vizMemCalc_run_59_38_2.down
theorem row_59_38 : Rows 59 38 39 := single (bind run_59_38_0 (bind run_59_38_1 run_59_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_46_0 : PLift (cut 59 46 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_46_0 : cut 59 46 0 9 = true := vizMemCalc_run_59_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_46_1 : PLift (cut 59 46 9 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_46_1 : cut 59 46 9 16 = true := vizMemCalc_run_59_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_46_2 : PLift (cut 59 46 25 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_46_2 : cut 59 46 25 15 = true := vizMemCalc_run_59_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_46_3 : PLift (rest 59 46 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_46_3 : rest 59 46 40 = true := vizMemCalc_run_59_46_3.down
theorem row_59_46 : Rows 59 46 47 := single (bind run_59_46_0 (bind run_59_46_1 (bind run_59_46_2 run_59_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_33_0 : PLift (rest 63 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_33_0 : rest 63 33 0 = true := vizMemCalc_run_63_33_0.down
theorem row_63_33 : Rows 63 33 34 := single run_63_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_33 : PLift (many 65 33 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_33 : many 65 33 8 = true := vizMemCalc_run_65_33.down
theorem row_65_33 : Rows 65 33 41 := block run_65_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_54 : PLift (many 67 54 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_54 : many 67 54 3 = true := vizMemCalc_run_67_54.down
theorem row_67_54 : Rows 67 54 57 := block run_67_54

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_19 : PLift (many 68 19 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_19 : many 68 19 3 = true := vizMemCalc_run_68_19.down
theorem row_68_19 : Rows 68 19 22 := block run_68_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_55_0 : PLift (rest 68 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_55_0 : rest 68 55 0 = true := vizMemCalc_run_68_55_0.down
theorem row_68_55 : Rows 68 55 56 := single run_68_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_27_0 : PLift (cut 69 27 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_27_0 : cut 69 27 0 25 = true := vizMemCalc_run_69_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_27_1 : PLift (rest 69 27 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_27_1 : rest 69 27 25 = true := vizMemCalc_run_69_27_1.down
theorem row_69_27 : Rows 69 27 28 := single (bind run_69_27_0 run_69_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_0_0 : PLift (rest 71 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_0_0 : rest 71 0 0 = true := vizMemCalc_run_71_0_0.down
theorem row_71_0 : Rows 71 0 1 := single run_71_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_4 : PLift (many 71 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_4 : many 71 4 3 = true := vizMemCalc_run_71_4.down
theorem row_71_4 : Rows 71 4 7 := block run_71_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_73_0 : PLift (cut 72 73 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_73_0 : cut 72 73 0 3 = true := vizMemCalc_run_72_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_73_1 : PLift (cut 72 73 3 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_73_1 : cut 72 73 3 4 = true := vizMemCalc_run_72_73_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_73_2 : PLift (rest 72 73 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_73_2 : rest 72 73 7 = true := vizMemCalc_run_72_73_2.down
theorem row_72_73 : Rows 72 73 74 := single (bind run_72_73_0 (bind run_72_73_1 run_72_73_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_0 : PLift (cut 73 44 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_44_0 : cut 73 44 0 10 = true := vizMemCalc_run_73_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_1 : PLift (cut 73 44 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_44_1 : cut 73 44 10 11 = true := vizMemCalc_run_73_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_2 : PLift (cut 73 44 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_44_2 : cut 73 44 21 4 = true := vizMemCalc_run_73_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_3 : PLift (cut 73 44 25 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_44_3 : cut 73 44 25 9 = true := vizMemCalc_run_73_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_4 : PLift (cut 73 44 34 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_44_4 : cut 73 44 34 2 = true := vizMemCalc_run_73_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_44_5 : PLift (rest 73 44 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_44_5 : rest 73 44 36 = true := vizMemCalc_run_73_44_5.down
theorem row_73_44 : Rows 73 44 45 := single (bind run_73_44_0 (bind run_73_44_1 (bind run_73_44_2 (bind run_73_44_3 (bind run_73_44_4 run_73_44_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_101_0 : PLift (rest 73 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_101_0 : rest 73 101 0 = true := vizMemCalc_run_73_101_0.down
theorem row_73_101 : Rows 73 101 102 := single run_73_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_0 : PLift (cut 74 57 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_57_0 : cut 74 57 0 11 = true := vizMemCalc_run_74_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_1 : PLift (cut 74 57 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_57_1 : cut 74 57 11 11 = true := vizMemCalc_run_74_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_2 : PLift (cut 74 57 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_57_2 : cut 74 57 22 4 = true := vizMemCalc_run_74_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_3 : PLift (cut 74 57 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_57_3 : cut 74 57 26 4 = true := vizMemCalc_run_74_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_4 : PLift (cut 74 57 30 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_57_4 : cut 74 57 30 10 = true := vizMemCalc_run_74_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_57_5 : PLift (rest 74 57 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_57_5 : rest 74 57 40 = true := vizMemCalc_run_74_57_5.down
theorem row_74_57 : Rows 74 57 58 := single (bind run_74_57_0 (bind run_74_57_1 (bind run_74_57_2 (bind run_74_57_3 (bind run_74_57_4 run_74_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_9_0 : PLift (cut 76 9 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_9_0 : cut 76 9 0 35 = true := vizMemCalc_run_76_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_9_1 : PLift (rest 76 9 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_9_1 : rest 76 9 35 = true := vizMemCalc_run_76_9_1.down
theorem row_76_9 : Rows 76 9 10 := single (bind run_76_9_0 run_76_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_34_0 : PLift (rest 78 34 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_34_0 : rest 78 34 0 = true := vizMemCalc_run_78_34_0.down
theorem row_78_34 : Rows 78 34 35 := single run_78_34_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_37_0 : PLift (rest 79 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_37_0 : rest 79 37 0 = true := vizMemCalc_run_79_37_0.down
theorem row_79_37 : Rows 79 37 38 := single run_79_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_3_0 : PLift (cut 80 3 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_3_0 : cut 80 3 0 18 = true := vizMemCalc_run_80_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_3_1 : PLift (rest 80 3 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_3_1 : rest 80 3 18 = true := vizMemCalc_run_80_3_1.down
theorem row_80_3 : Rows 80 3 4 := single (bind run_80_3_0 run_80_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_11_0 : PLift (cut 80 11 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_11_0 : cut 80 11 0 3 = true := vizMemCalc_run_80_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_11_1 : PLift (cut 80 11 3 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_11_1 : cut 80 11 3 9 = true := vizMemCalc_run_80_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_11_2 : PLift (cut 80 11 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_11_2 : cut 80 11 12 3 = true := vizMemCalc_run_80_11_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_11_3 : PLift (rest 80 11 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_11_3 : rest 80 11 15 = true := vizMemCalc_run_80_11_3.down
theorem row_80_11 : Rows 80 11 12 := single (bind run_80_11_0 (bind run_80_11_1 (bind run_80_11_2 run_80_11_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_92_0 : PLift (cut 80 92 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_92_0 : cut 80 92 0 6 = true := vizMemCalc_run_80_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_92_1 : PLift (rest 80 92 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_92_1 : rest 80 92 6 = true := vizMemCalc_run_80_92_1.down
theorem row_80_92 : Rows 80 92 93 := single (bind run_80_92_0 run_80_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_13_0 : PLift (rest 81 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_13_0 : rest 81 13 0 = true := vizMemCalc_run_81_13_0.down
theorem row_81_13 : Rows 81 13 14 := single run_81_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_114_0 : PLift (cut 82 114 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_114_0 : cut 82 114 0 10 = true := vizMemCalc_run_82_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_114_1 : PLift (rest 82 114 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_114_1 : rest 82 114 10 = true := vizMemCalc_run_82_114_1.down
theorem row_82_114 : Rows 82 114 115 := single (bind run_82_114_0 run_82_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_92_0 : PLift (rest 84 92 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_92_0 : rest 84 92 0 = true := vizMemCalc_run_84_92_0.down
theorem row_84_92 : Rows 84 92 93 := single run_84_92_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_36_0 : PLift (cut 86 36 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_36_0 : cut 86 36 0 19 = true := vizMemCalc_run_86_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_36_1 : PLift (cut 86 36 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_36_1 : cut 86 36 19 5 = true := vizMemCalc_run_86_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_36_2 : PLift (rest 86 36 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_36_2 : rest 86 36 24 = true := vizMemCalc_run_86_36_2.down
theorem row_86_36 : Rows 86 36 37 := single (bind run_86_36_0 (bind run_86_36_1 run_86_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_54_0 : PLift (cut 86 54 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_54_0 : cut 86 54 0 4 = true := vizMemCalc_run_86_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_54_1 : PLift (cut 86 54 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_54_1 : cut 86 54 4 7 = true := vizMemCalc_run_86_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_54_2 : PLift (rest 86 54 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_54_2 : rest 86 54 11 = true := vizMemCalc_run_86_54_2.down
theorem row_86_54 : Rows 86 54 55 := single (bind run_86_54_0 (bind run_86_54_1 run_86_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_26_0 : PLift (cut 87 26 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_26_0 : cut 87 26 0 24 = true := vizMemCalc_run_87_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_26_1 : PLift (rest 87 26 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_26_1 : rest 87 26 24 = true := vizMemCalc_run_87_26_1.down
theorem row_87_26 : Rows 87 26 27 := single (bind run_87_26_0 run_87_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_36_0 : PLift (cut 87 36 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_36_0 : cut 87 36 0 23 = true := vizMemCalc_run_87_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_36_1 : PLift (cut 87 36 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_36_1 : cut 87 36 23 3 = true := vizMemCalc_run_87_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_36_2 : PLift (rest 87 36 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_36_2 : rest 87 36 26 = true := vizMemCalc_run_87_36_2.down
theorem row_87_36 : Rows 87 36 37 := single (bind run_87_36_0 (bind run_87_36_1 run_87_36_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_54_0 : PLift (cut 87 54 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_54_0 : cut 87 54 0 27 = true := vizMemCalc_run_87_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_54_1 : PLift (rest 87 54 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_54_1 : rest 87 54 27 = true := vizMemCalc_run_87_54_1.down
theorem row_87_54 : Rows 87 54 55 := single (bind run_87_54_0 run_87_54_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_66_0 : PLift (cut 88 66 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_66_0 : cut 88 66 0 15 = true := vizMemCalc_run_88_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_66_1 : PLift (rest 88 66 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_66_1 : rest 88 66 15 = true := vizMemCalc_run_88_66_1.down
theorem row_88_66 : Rows 88 66 67 := single (bind run_88_66_0 run_88_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_56_0 : PLift (cut 90 56 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_56_0 : cut 90 56 0 39 = true := vizMemCalc_run_90_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_56_1 : PLift (rest 90 56 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_56_1 : rest 90 56 39 = true := vizMemCalc_run_90_56_1.down
theorem row_90_56 : Rows 90 56 57 := single (bind run_90_56_0 run_90_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_96_0 : PLift (rest 90 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_96_0 : rest 90 96 0 = true := vizMemCalc_run_90_96_0.down
theorem row_90_96 : Rows 90 96 97 := single run_90_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_59_0 : PLift (cut 97 59 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_59_0 : cut 97 59 0 25 = true := vizMemCalc_run_97_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_59_1 : PLift (rest 97 59 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_59_1 : rest 97 59 25 = true := vizMemCalc_run_97_59_1.down
theorem row_97_59 : Rows 97 59 60 := single (bind run_97_59_0 run_97_59_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_63_0 : PLift (rest 97 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_63_0 : rest 97 63 0 = true := vizMemCalc_run_97_63_0.down
theorem row_97_63 : Rows 97 63 64 := single run_97_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_13_0 : PLift (cut 100 13 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_13_0 : cut 100 13 0 1 = true := vizMemCalc_run_100_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_13_1 : PLift (cut 100 13 1 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_13_1 : cut 100 13 1 4 = true := vizMemCalc_run_100_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_13_2 : PLift (cut 100 13 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_13_2 : cut 100 13 5 5 = true := vizMemCalc_run_100_13_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_13_3 : PLift (rest 100 13 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_13_3 : rest 100 13 10 = true := vizMemCalc_run_100_13_3.down
theorem row_100_13 : Rows 100 13 14 := single (bind run_100_13_0 (bind run_100_13_1 (bind run_100_13_2 run_100_13_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_24_0 : PLift (cut 100 24 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_24_0 : cut 100 24 0 4 = true := vizMemCalc_run_100_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_24_1 : PLift (rest 100 24 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_24_1 : rest 100 24 4 = true := vizMemCalc_run_100_24_1.down
theorem row_100_24 : Rows 100 24 25 := single (bind run_100_24_0 run_100_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_18_0 : PLift (cut 101 18 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_18_0 : cut 101 18 0 8 = true := vizMemCalc_run_101_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_18_1 : PLift (cut 101 18 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_18_1 : cut 101 18 8 1 = true := vizMemCalc_run_101_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_18_2 : PLift (cut 101 18 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_18_2 : cut 101 18 9 4 = true := vizMemCalc_run_101_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_18_3 : PLift (rest 101 18 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_18_3 : rest 101 18 13 = true := vizMemCalc_run_101_18_3.down
theorem row_101_18 : Rows 101 18 19 := single (bind run_101_18_0 (bind run_101_18_1 (bind run_101_18_2 run_101_18_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_50_0 : PLift (cut 101 50 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_50_0 : cut 101 50 0 14 = true := vizMemCalc_run_101_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_50_1 : PLift (cut 101 50 14 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_50_1 : cut 101 50 14 17 = true := vizMemCalc_run_101_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_50_2 : PLift (rest 101 50 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_50_2 : rest 101 50 31 = true := vizMemCalc_run_101_50_2.down
theorem row_101_50 : Rows 101 50 51 := single (bind run_101_50_0 (bind run_101_50_1 run_101_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_21_0 : PLift (cut 102 21 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_21_0 : cut 102 21 0 8 = true := vizMemCalc_run_102_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_21_1 : PLift (rest 102 21 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_21_1 : rest 102 21 8 = true := vizMemCalc_run_102_21_1.down
theorem row_102_21 : Rows 102 21 22 := single (bind run_102_21_0 run_102_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_114_0 : PLift (cut 105 114 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_114_0 : cut 105 114 0 12 = true := vizMemCalc_run_105_114_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_114_1 : PLift (rest 105 114 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_114_1 : rest 105 114 12 = true := vizMemCalc_run_105_114_1.down
theorem row_105_114 : Rows 105 114 115 := single (bind run_105_114_0 run_105_114_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_16 : PLift (many 107 16 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_16 : many 107 16 4 = true := vizMemCalc_run_107_16.down
theorem row_107_16 : Rows 107 16 20 := block run_107_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_14_0 : PLift (rest 109 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_14_0 : rest 109 14 0 = true := vizMemCalc_run_109_14_0.down
theorem row_109_14 : Rows 109 14 15 := single run_109_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_112_25 : PLift (many 112 25 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_112_25 : many 112 25 3 = true := vizMemCalc_run_112_25.down
theorem row_112_25 : Rows 112 25 28 := block run_112_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_53_0 : PLift (cut 118 53 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_53_0 : cut 118 53 0 22 = true := vizMemCalc_run_118_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_53_1 : PLift (cut 118 53 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_53_1 : cut 118 53 22 8 = true := vizMemCalc_run_118_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_53_2 : PLift (rest 118 53 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_53_2 : rest 118 53 30 = true := vizMemCalc_run_118_53_2.down
theorem row_118_53 : Rows 118 53 54 := single (bind run_118_53_0 (bind run_118_53_1 run_118_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_34_0 : PLift (cut 119 34 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_34_0 : cut 119 34 0 26 = true := vizMemCalc_run_119_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_34_1 : PLift (rest 119 34 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_34_1 : rest 119 34 26 = true := vizMemCalc_run_119_34_1.down
theorem row_119_34 : Rows 119 34 35 := single (bind run_119_34_0 run_119_34_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_75_0 : PLift (cut 119 75 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_75_0 : cut 119 75 0 12 = true := vizMemCalc_run_119_75_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_75_1 : PLift (rest 119 75 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_75_1 : rest 119 75 12 = true := vizMemCalc_run_119_75_1.down
theorem row_119_75 : Rows 119 75 76 := single (bind run_119_75_0 run_119_75_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_10_0 : PLift (cut 121 10 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_121_10_0 : cut 121 10 0 4 = true := vizMemCalc_run_121_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_121_10_1 : PLift (rest 121 10 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_121_10_1 : rest 121 10 4 = true := vizMemCalc_run_121_10_1.down
theorem row_121_10 : Rows 121 10 11 := single (bind run_121_10_0 run_121_10_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_42_0 : PLift (cut 124 42 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_42_0 : cut 124 42 0 14 = true := vizMemCalc_run_124_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_42_1 : PLift (rest 124 42 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_42_1 : rest 124 42 14 = true := vizMemCalc_run_124_42_1.down
theorem row_124_42 : Rows 124 42 43 := single (bind run_124_42_0 run_124_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_5_0 : PLift (cut 125 5 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_5_0 : cut 125 5 0 22 = true := vizMemCalc_run_125_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_5_1 : PLift (rest 125 5 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_5_1 : rest 125 5 22 = true := vizMemCalc_run_125_5_1.down
theorem row_125_5 : Rows 125 5 6 := single (bind run_125_5_0 run_125_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_25_0 : PLift (cut 125 25 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_25_0 : cut 125 25 0 11 = true := vizMemCalc_run_125_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_25_1 : PLift (cut 125 25 11 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_25_1 : cut 125 25 11 27 = true := vizMemCalc_run_125_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_25_2 : PLift (rest 125 25 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_25_2 : rest 125 25 38 = true := vizMemCalc_run_125_25_2.down
theorem row_125_25 : Rows 125 25 26 := single (bind run_125_25_0 (bind run_125_25_1 run_125_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_47_0 : PLift (cut 125 47 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_47_0 : cut 125 47 0 12 = true := vizMemCalc_run_125_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_47_1 : PLift (cut 125 47 12 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_47_1 : cut 125 47 12 14 = true := vizMemCalc_run_125_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_47_2 : PLift (cut 125 47 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_47_2 : cut 125 47 26 6 = true := vizMemCalc_run_125_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_47_3 : PLift (rest 125 47 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_47_3 : rest 125 47 32 = true := vizMemCalc_run_125_47_3.down
theorem row_125_47 : Rows 125 47 48 := single (bind run_125_47_0 (bind run_125_47_1 (bind run_125_47_2 run_125_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_67_0 : PLift (rest 125 67 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_67_0 : rest 125 67 0 = true := vizMemCalc_run_125_67_0.down
theorem row_125_67 : Rows 125 67 68 := single run_125_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_10 : PLift (many 127 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_10 : many 127 10 2 = true := vizMemCalc_run_127_10.down
theorem row_127_10 : Rows 127 10 12 := block run_127_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_32_0 : PLift (cut 127 32 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_32_0 : cut 127 32 0 21 = true := vizMemCalc_run_127_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_32_1 : PLift (rest 127 32 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_32_1 : rest 127 32 21 = true := vizMemCalc_run_127_32_1.down
theorem row_127_32 : Rows 127 32 33 := single (bind run_127_32_0 run_127_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_79 : PLift (many 128 79 12 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_79 : many 128 79 12 = true := vizMemCalc_run_128_79.down
theorem row_128_79 : Rows 128 79 91 := block run_128_79

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_7_0 : PLift (rest 129 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_7_0 : rest 129 7 0 = true := vizMemCalc_run_129_7_0.down
theorem row_129_7 : Rows 129 7 8 := single run_129_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_0 : PLift (cut 129 49 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_0 : cut 129 49 0 6 = true := vizMemCalc_run_129_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_1 : PLift (cut 129 49 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_1 : cut 129 49 6 3 = true := vizMemCalc_run_129_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_2 : PLift (cut 129 49 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_2 : cut 129 49 9 7 = true := vizMemCalc_run_129_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_3 : PLift (cut 129 49 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_3 : cut 129 49 16 4 = true := vizMemCalc_run_129_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_4 : PLift (cut 129 49 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_4 : cut 129 49 20 2 = true := vizMemCalc_run_129_49_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_5 : PLift (cut 129 49 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_5 : cut 129 49 22 8 = true := vizMemCalc_run_129_49_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_6 : PLift (cut 129 49 30 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_6 : cut 129 49 30 3 = true := vizMemCalc_run_129_49_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_7 : PLift (cut 129 49 33 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_7 : cut 129 49 33 2 = true := vizMemCalc_run_129_49_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_8 : PLift (cut 129 49 35 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_49_8 : cut 129 49 35 5 = true := vizMemCalc_run_129_49_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_49_9 : PLift (rest 129 49 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_49_9 : rest 129 49 40 = true := vizMemCalc_run_129_49_9.down
theorem row_129_49 : Rows 129 49 50 := single (bind run_129_49_0 (bind run_129_49_1 (bind run_129_49_2 (bind run_129_49_3 (bind run_129_49_4 (bind run_129_49_5 (bind run_129_49_6 (bind run_129_49_7 (bind run_129_49_8 run_129_49_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_54_0 : PLift (cut 129 54 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_54_0 : cut 129 54 0 15 = true := vizMemCalc_run_129_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_54_1 : PLift (cut 129 54 15 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_54_1 : cut 129 54 15 18 = true := vizMemCalc_run_129_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_54_2 : PLift (rest 129 54 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_54_2 : rest 129 54 33 = true := vizMemCalc_run_129_54_2.down
theorem row_129_54 : Rows 129 54 55 := single (bind run_129_54_0 (bind run_129_54_1 run_129_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_68_0 : PLift (cut 129 68 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_68_0 : cut 129 68 0 9 = true := vizMemCalc_run_129_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_68_1 : PLift (rest 129 68 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_68_1 : rest 129 68 9 = true := vizMemCalc_run_129_68_1.down
theorem row_129_68 : Rows 129 68 69 := single (bind run_129_68_0 run_129_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_71_0 : PLift (cut 129 71 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_71_0 : cut 129 71 0 21 = true := vizMemCalc_run_129_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_71_1 : PLift (rest 129 71 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_71_1 : rest 129 71 21 = true := vizMemCalc_run_129_71_1.down
theorem row_129_71 : Rows 129 71 72 := single (bind run_129_71_0 run_129_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_115_0 : PLift (cut 129 115 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_115_0 : cut 129 115 0 7 = true := vizMemCalc_run_129_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_115_1 : PLift (cut 129 115 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_115_1 : cut 129 115 7 6 = true := vizMemCalc_run_129_115_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_115_2 : PLift (rest 129 115 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_115_2 : rest 129 115 13 = true := vizMemCalc_run_129_115_2.down
theorem row_129_115 : Rows 129 115 116 := single (bind run_129_115_0 (bind run_129_115_1 run_129_115_2))


end KTen.SupportBatch
