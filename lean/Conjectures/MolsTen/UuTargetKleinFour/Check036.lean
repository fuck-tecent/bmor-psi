import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_12_0 : PLift (rest 25 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_12_0 : rest 25 12 0 = true := vizMemCalc_run_25_12_0.down
theorem row_25_12 : Rows 25 12 13 := single run_25_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_41 : PLift (many 25 41 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_41 : many 25 41 4 = true := vizMemCalc_run_25_41.down
theorem row_25_41 : Rows 25 41 45 := block run_25_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_31_0 : PLift (cut 26 31 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_26_31_0 : cut 26 31 0 21 = true := vizMemCalc_run_26_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_31_1 : PLift (rest 26 31 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_31_1 : rest 26 31 21 = true := vizMemCalc_run_26_31_1.down
theorem row_26_31 : Rows 26 31 32 := single (bind run_26_31_0 run_26_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_18_0 : PLift (cut 37 18 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_18_0 : cut 37 18 0 17 = true := vizMemCalc_run_37_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_18_1 : PLift (cut 37 18 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_18_1 : cut 37 18 17 9 = true := vizMemCalc_run_37_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_18_2 : PLift (cut 37 18 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_18_2 : cut 37 18 26 10 = true := vizMemCalc_run_37_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_18_3 : PLift (rest 37 18 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_18_3 : rest 37 18 36 = true := vizMemCalc_run_37_18_3.down
theorem row_37_18 : Rows 37 18 19 := single (bind run_37_18_0 (bind run_37_18_1 (bind run_37_18_2 run_37_18_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_18 : PLift (many 40 18 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_18 : many 40 18 3 = true := vizMemCalc_run_40_18.down
theorem row_40_18 : Rows 40 18 21 := block run_40_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_53_0 : PLift (rest 45 53 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_53_0 : rest 45 53 0 = true := vizMemCalc_run_45_53_0.down
theorem row_45_53 : Rows 45 53 54 := single run_45_53_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_47_0 : PLift (cut 46 47 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_47_0 : cut 46 47 0 23 = true := vizMemCalc_run_46_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_47_1 : PLift (rest 46 47 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_47_1 : rest 46 47 23 = true := vizMemCalc_run_46_47_1.down
theorem row_46_47 : Rows 46 47 48 := single (bind run_46_47_0 run_46_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_106 : PLift (many 47 106 20 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_106 : many 47 106 20 = true := vizMemCalc_run_47_106.down
theorem row_47_106 : Rows 47 106 126 := block run_47_106

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_118_0 : PLift (rest 48 118 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_118_0 : rest 48 118 0 = true := vizMemCalc_run_48_118_0.down
theorem row_48_118 : Rows 48 118 119 := single run_48_118_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_83_0 : PLift (cut 49 83 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_83_0 : cut 49 83 0 8 = true := vizMemCalc_run_49_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_83_1 : PLift (cut 49 83 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_83_1 : cut 49 83 8 7 = true := vizMemCalc_run_49_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_83_2 : PLift (rest 49 83 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_83_2 : rest 49 83 15 = true := vizMemCalc_run_49_83_2.down
theorem row_49_83 : Rows 49 83 84 := single (bind run_49_83_0 (bind run_49_83_1 run_49_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_103_0 : PLift (rest 49 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_103_0 : rest 49 103 0 = true := vizMemCalc_run_49_103_0.down
theorem row_49_103 : Rows 49 103 104 := single run_49_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_92_0 : PLift (cut 52 92 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_92_0 : cut 52 92 0 4 = true := vizMemCalc_run_52_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_92_1 : PLift (cut 52 92 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_92_1 : cut 52 92 4 4 = true := vizMemCalc_run_52_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_92_2 : PLift (cut 52 92 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_92_2 : cut 52 92 8 5 = true := vizMemCalc_run_52_92_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_92_3 : PLift (cut 52 92 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_92_3 : cut 52 92 13 6 = true := vizMemCalc_run_52_92_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_92_4 : PLift (rest 52 92 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_92_4 : rest 52 92 19 = true := vizMemCalc_run_52_92_4.down
theorem row_52_92 : Rows 52 92 93 := single (bind run_52_92_0 (bind run_52_92_1 (bind run_52_92_2 (bind run_52_92_3 run_52_92_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_109_0 : PLift (rest 52 109 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_109_0 : rest 52 109 0 = true := vizMemCalc_run_52_109_0.down
theorem row_52_109 : Rows 52 109 110 := single run_52_109_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_79_0 : PLift (cut 55 79 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_79_0 : cut 55 79 0 19 = true := vizMemCalc_run_55_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_79_1 : PLift (cut 55 79 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_79_1 : cut 55 79 19 6 = true := vizMemCalc_run_55_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_79_2 : PLift (rest 55 79 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_79_2 : rest 55 79 25 = true := vizMemCalc_run_55_79_2.down
theorem row_55_79 : Rows 55 79 80 := single (bind run_55_79_0 (bind run_55_79_1 run_55_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_24_0 : PLift (rest 58 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_24_0 : rest 58 24 0 = true := vizMemCalc_run_58_24_0.down
theorem row_58_24 : Rows 58 24 25 := single run_58_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_35_0 : PLift (cut 58 35 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_35_0 : cut 58 35 0 22 = true := vizMemCalc_run_58_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_35_1 : PLift (cut 58 35 22 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_35_1 : cut 58 35 22 13 = true := vizMemCalc_run_58_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_35_2 : PLift (rest 58 35 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_35_2 : rest 58 35 35 = true := vizMemCalc_run_58_35_2.down
theorem row_58_35 : Rows 58 35 36 := single (bind run_58_35_0 (bind run_58_35_1 run_58_35_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_59_0 : PLift (cut 58 59 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_59_0 : cut 58 59 0 14 = true := vizMemCalc_run_58_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_59_1 : PLift (cut 58 59 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_59_1 : cut 58 59 14 6 = true := vizMemCalc_run_58_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_59_2 : PLift (cut 58 59 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_59_2 : cut 58 59 20 13 = true := vizMemCalc_run_58_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_59_3 : PLift (cut 58 59 33 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_59_3 : cut 58 59 33 8 = true := vizMemCalc_run_58_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_59_4 : PLift (rest 58 59 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_59_4 : rest 58 59 41 = true := vizMemCalc_run_58_59_4.down
theorem row_58_59 : Rows 58 59 60 := single (bind run_58_59_0 (bind run_58_59_1 (bind run_58_59_2 (bind run_58_59_3 run_58_59_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_108_0 : PLift (cut 59 108 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_108_0 : cut 59 108 0 8 = true := vizMemCalc_run_59_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_108_1 : PLift (rest 59 108 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_108_1 : rest 59 108 8 = true := vizMemCalc_run_59_108_1.down
theorem row_59_108 : Rows 59 108 109 := single (bind run_59_108_0 run_59_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_16 : PLift (many 61 16 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_16 : many 61 16 5 = true := vizMemCalc_run_61_16.down
theorem row_61_16 : Rows 61 16 21 := block run_61_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_30 : PLift (many 61 30 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_30 : many 61 30 4 = true := vizMemCalc_run_61_30.down
theorem row_61_30 : Rows 61 30 34 := block run_61_30

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_47_0 : PLift (rest 63 47 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_47_0 : rest 63 47 0 = true := vizMemCalc_run_63_47_0.down
theorem row_63_47 : Rows 63 47 48 := single run_63_47_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_51_0 : PLift (cut 63 51 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_51_0 : cut 63 51 0 6 = true := vizMemCalc_run_63_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_51_1 : PLift (rest 63 51 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_51_1 : rest 63 51 6 = true := vizMemCalc_run_63_51_1.down
theorem row_63_51 : Rows 63 51 52 := single (bind run_63_51_0 run_63_51_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_62_0 : PLift (cut 63 62 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_62_0 : cut 63 62 0 6 = true := vizMemCalc_run_63_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_62_1 : PLift (rest 63 62 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_62_1 : rest 63 62 6 = true := vizMemCalc_run_63_62_1.down
theorem row_63_62 : Rows 63 62 63 := single (bind run_63_62_0 run_63_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_53 : PLift (many 65 53 10 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_53 : many 65 53 10 = true := vizMemCalc_run_65_53.down
theorem row_65_53 : Rows 65 53 63 := block run_65_53

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_20_0 : PLift (rest 67 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_20_0 : rest 67 20 0 = true := vizMemCalc_run_67_20_0.down
theorem row_67_20 : Rows 67 20 21 := single run_67_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_32_0 : PLift (rest 67 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_32_0 : rest 67 32 0 = true := vizMemCalc_run_67_32_0.down
theorem row_67_32 : Rows 67 32 33 := single run_67_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_43_0 : PLift (rest 68 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_68_43_0 : rest 68 43 0 = true := vizMemCalc_run_68_43_0.down
theorem row_68_43 : Rows 68 43 44 := single run_68_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_104_0 : PLift (rest 69 104 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_104_0 : rest 69 104 0 = true := vizMemCalc_run_69_104_0.down
theorem row_69_104 : Rows 69 104 105 := single run_69_104_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_3_0 : PLift (cut 71 3 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_3_0 : cut 71 3 0 16 = true := vizMemCalc_run_71_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_3_1 : PLift (rest 71 3 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_3_1 : rest 71 3 16 = true := vizMemCalc_run_71_3_1.down
theorem row_71_3 : Rows 71 3 4 := single (bind run_71_3_0 run_71_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_38_0 : PLift (cut 71 38 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_38_0 : cut 71 38 0 19 = true := vizMemCalc_run_71_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_38_1 : PLift (cut 71 38 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_38_1 : cut 71 38 19 12 = true := vizMemCalc_run_71_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_38_2 : PLift (rest 71 38 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_38_2 : rest 71 38 31 = true := vizMemCalc_run_71_38_2.down
theorem row_71_38 : Rows 71 38 39 := single (bind run_71_38_0 (bind run_71_38_1 run_71_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_0 : PLift (cut 71 43 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_0 : cut 71 43 0 4 = true := vizMemCalc_run_71_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_1 : PLift (cut 71 43 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_1 : cut 71 43 4 4 = true := vizMemCalc_run_71_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_2 : PLift (cut 71 43 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_2 : cut 71 43 8 4 = true := vizMemCalc_run_71_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_3 : PLift (cut 71 43 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_3 : cut 71 43 12 5 = true := vizMemCalc_run_71_43_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_4 : PLift (cut 71 43 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_4 : cut 71 43 17 4 = true := vizMemCalc_run_71_43_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_5 : PLift (cut 71 43 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_5 : cut 71 43 21 6 = true := vizMemCalc_run_71_43_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_6 : PLift (cut 71 43 27 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_43_6 : cut 71 43 27 5 = true := vizMemCalc_run_71_43_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_43_7 : PLift (rest 71 43 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_43_7 : rest 71 43 32 = true := vizMemCalc_run_71_43_7.down
theorem row_71_43 : Rows 71 43 44 := single (bind run_71_43_0 (bind run_71_43_1 (bind run_71_43_2 (bind run_71_43_3 (bind run_71_43_4 (bind run_71_43_5 (bind run_71_43_6 run_71_43_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_79_0 : PLift (cut 71 79 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_79_0 : cut 71 79 0 9 = true := vizMemCalc_run_71_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_79_1 : PLift (cut 71 79 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_79_1 : cut 71 79 9 7 = true := vizMemCalc_run_71_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_79_2 : PLift (rest 71 79 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_79_2 : rest 71 79 16 = true := vizMemCalc_run_71_79_2.down
theorem row_71_79 : Rows 71 79 80 := single (bind run_71_79_0 (bind run_71_79_1 run_71_79_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_61_0 : PLift (cut 72 61 0 33 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_61_0 : cut 72 61 0 33 = true := vizMemCalc_run_72_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_61_1 : PLift (rest 72 61 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_61_1 : rest 72 61 33 = true := vizMemCalc_run_72_61_1.down
theorem row_72_61 : Rows 72 61 62 := single (bind run_72_61_0 run_72_61_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_97_0 : PLift (rest 73 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_97_0 : rest 73 97 0 = true := vizMemCalc_run_73_97_0.down
theorem row_73_97 : Rows 73 97 98 := single run_73_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_124_0 : PLift (cut 73 124 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_124_0 : cut 73 124 0 8 = true := vizMemCalc_run_73_124_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_124_1 : PLift (rest 73 124 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_124_1 : rest 73 124 8 = true := vizMemCalc_run_73_124_1.down
theorem row_73_124 : Rows 73 124 125 := single (bind run_73_124_0 run_73_124_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_52_0 : PLift (cut 74 52 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_52_0 : cut 74 52 0 12 = true := vizMemCalc_run_74_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_52_1 : PLift (cut 74 52 12 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_52_1 : cut 74 52 12 19 = true := vizMemCalc_run_74_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_52_2 : PLift (rest 74 52 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_52_2 : rest 74 52 31 = true := vizMemCalc_run_74_52_2.down
theorem row_74_52 : Rows 74 52 53 := single (bind run_74_52_0 (bind run_74_52_1 run_74_52_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_83_0 : PLift (cut 74 83 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_83_0 : cut 74 83 0 11 = true := vizMemCalc_run_74_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_83_1 : PLift (cut 74 83 11 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_83_1 : cut 74 83 11 13 = true := vizMemCalc_run_74_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_83_2 : PLift (rest 74 83 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_83_2 : rest 74 83 24 = true := vizMemCalc_run_74_83_2.down
theorem row_74_83 : Rows 74 83 84 := single (bind run_74_83_0 (bind run_74_83_1 run_74_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_84_0 : PLift (cut 74 84 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_84_0 : cut 74 84 0 13 = true := vizMemCalc_run_74_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_84_1 : PLift (cut 74 84 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_84_1 : cut 74 84 13 12 = true := vizMemCalc_run_74_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_84_2 : PLift (rest 74 84 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_84_2 : rest 74 84 25 = true := vizMemCalc_run_74_84_2.down
theorem row_74_84 : Rows 74 84 85 := single (bind run_74_84_0 (bind run_74_84_1 run_74_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_55_0 : PLift (cut 75 55 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_55_0 : cut 75 55 0 24 = true := vizMemCalc_run_75_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_55_1 : PLift (cut 75 55 24 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_55_1 : cut 75 55 24 8 = true := vizMemCalc_run_75_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_55_2 : PLift (rest 75 55 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_55_2 : rest 75 55 32 = true := vizMemCalc_run_75_55_2.down
theorem row_75_55 : Rows 75 55 56 := single (bind run_75_55_0 (bind run_75_55_1 run_75_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_117_0 : PLift (rest 75 117 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_117_0 : rest 75 117 0 = true := vizMemCalc_run_75_117_0.down
theorem row_75_117 : Rows 75 117 118 := single run_75_117_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_19_0 : PLift (rest 79 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_19_0 : rest 79 19 0 = true := vizMemCalc_run_79_19_0.down
theorem row_79_19 : Rows 79 19 20 := single run_79_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_70 : PLift (many 80 70 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_70 : many 80 70 3 = true := vizMemCalc_run_80_70.down
theorem row_80_70 : Rows 80 70 73 := block run_80_70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_102_0 : PLift (cut 80 102 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_102_0 : cut 80 102 0 9 = true := vizMemCalc_run_80_102_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_102_1 : PLift (rest 80 102 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_102_1 : rest 80 102 9 = true := vizMemCalc_run_80_102_1.down
theorem row_80_102 : Rows 80 102 103 := single (bind run_80_102_0 run_80_102_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_0 : PLift (cut 82 57 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_57_0 : cut 82 57 0 15 = true := vizMemCalc_run_82_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_1 : PLift (cut 82 57 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_57_1 : cut 82 57 15 10 = true := vizMemCalc_run_82_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_2 : PLift (cut 82 57 25 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_57_2 : cut 82 57 25 3 = true := vizMemCalc_run_82_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_3 : PLift (cut 82 57 28 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_57_3 : cut 82 57 28 8 = true := vizMemCalc_run_82_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_4 : PLift (cut 82 57 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_57_4 : cut 82 57 36 3 = true := vizMemCalc_run_82_57_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_57_5 : PLift (rest 82 57 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_57_5 : rest 82 57 39 = true := vizMemCalc_run_82_57_5.down
theorem row_82_57 : Rows 82 57 58 := single (bind run_82_57_0 (bind run_82_57_1 (bind run_82_57_2 (bind run_82_57_3 (bind run_82_57_4 run_82_57_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_55_0 : PLift (cut 87 55 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_55_0 : cut 87 55 0 23 = true := vizMemCalc_run_87_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_55_1 : PLift (cut 87 55 23 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_55_1 : cut 87 55 23 12 = true := vizMemCalc_run_87_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_55_2 : PLift (cut 87 55 35 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_55_2 : cut 87 55 35 6 = true := vizMemCalc_run_87_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_55_3 : PLift (rest 87 55 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_55_3 : rest 87 55 41 = true := vizMemCalc_run_87_55_3.down
theorem row_87_55 : Rows 87 55 56 := single (bind run_87_55_0 (bind run_87_55_1 (bind run_87_55_2 run_87_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_41_0 : PLift (cut 88 41 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_41_0 : cut 88 41 0 31 = true := vizMemCalc_run_88_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_41_1 : PLift (rest 88 41 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_41_1 : rest 88 41 31 = true := vizMemCalc_run_88_41_1.down
theorem row_88_41 : Rows 88 41 42 := single (bind run_88_41_0 run_88_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_117_0 : PLift (cut 88 117 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_117_0 : cut 88 117 0 10 = true := vizMemCalc_run_88_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_117_1 : PLift (rest 88 117 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_117_1 : rest 88 117 10 = true := vizMemCalc_run_88_117_1.down
theorem row_88_117 : Rows 88 117 118 := single (bind run_88_117_0 run_88_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_119_0 : PLift (cut 88 119 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_119_0 : cut 88 119 0 10 = true := vizMemCalc_run_88_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_119_1 : PLift (rest 88 119 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_119_1 : rest 88 119 10 = true := vizMemCalc_run_88_119_1.down
theorem row_88_119 : Rows 88 119 120 := single (bind run_88_119_0 run_88_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_67_0 : PLift (cut 89 67 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_67_0 : cut 89 67 0 3 = true := vizMemCalc_run_89_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_67_1 : PLift (cut 89 67 3 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_67_1 : cut 89 67 3 2 = true := vizMemCalc_run_89_67_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_67_2 : PLift (cut 89 67 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_67_2 : cut 89 67 5 5 = true := vizMemCalc_run_89_67_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_67_3 : PLift (cut 89 67 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_67_3 : cut 89 67 10 10 = true := vizMemCalc_run_89_67_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_67_4 : PLift (rest 89 67 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_67_4 : rest 89 67 20 = true := vizMemCalc_run_89_67_4.down
theorem row_89_67 : Rows 89 67 68 := single (bind run_89_67_0 (bind run_89_67_1 (bind run_89_67_2 (bind run_89_67_3 run_89_67_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_84_0 : PLift (cut 89 84 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_84_0 : cut 89 84 0 9 = true := vizMemCalc_run_89_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_84_1 : PLift (rest 89 84 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_84_1 : rest 89 84 9 = true := vizMemCalc_run_89_84_1.down
theorem row_89_84 : Rows 89 84 85 := single (bind run_89_84_0 run_89_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_83_0 : PLift (cut 90 83 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_83_0 : cut 90 83 0 22 = true := vizMemCalc_run_90_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_83_1 : PLift (rest 90 83 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_83_1 : rest 90 83 22 = true := vizMemCalc_run_90_83_1.down
theorem row_90_83 : Rows 90 83 84 := single (bind run_90_83_0 run_90_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_94_0 : PLift (cut 90 94 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_94_0 : cut 90 94 0 10 = true := vizMemCalc_run_90_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_94_1 : PLift (cut 90 94 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_94_1 : cut 90 94 10 4 = true := vizMemCalc_run_90_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_94_2 : PLift (cut 90 94 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_94_2 : cut 90 94 14 11 = true := vizMemCalc_run_90_94_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_94_3 : PLift (rest 90 94 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_94_3 : rest 90 94 25 = true := vizMemCalc_run_90_94_3.down
theorem row_90_94 : Rows 90 94 95 := single (bind run_90_94_0 (bind run_90_94_1 (bind run_90_94_2 run_90_94_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_97_0 : PLift (cut 90 97 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_97_0 : cut 90 97 0 7 = true := vizMemCalc_run_90_97_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_97_1 : PLift (rest 90 97 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_97_1 : rest 90 97 7 = true := vizMemCalc_run_90_97_1.down
theorem row_90_97 : Rows 90 97 98 := single (bind run_90_97_0 run_90_97_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_33_0 : PLift (cut 97 33 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_33_0 : cut 97 33 0 23 = true := vizMemCalc_run_97_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_33_1 : PLift (rest 97 33 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_33_1 : rest 97 33 23 = true := vizMemCalc_run_97_33_1.down
theorem row_97_33 : Rows 97 33 34 := single (bind run_97_33_0 run_97_33_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_70_0 : PLift (rest 97 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_70_0 : rest 97 70 0 = true := vizMemCalc_run_97_70_0.down
theorem row_97_70 : Rows 97 70 71 := single run_97_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_80_0 : PLift (cut 97 80 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_80_0 : cut 97 80 0 17 = true := vizMemCalc_run_97_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_80_1 : PLift (rest 97 80 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_80_1 : rest 97 80 17 = true := vizMemCalc_run_97_80_1.down
theorem row_97_80 : Rows 97 80 81 := single (bind run_97_80_0 run_97_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_113_0 : PLift (cut 98 113 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_113_0 : cut 98 113 0 7 = true := vizMemCalc_run_98_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_113_1 : PLift (rest 98 113 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_113_1 : rest 98 113 7 = true := vizMemCalc_run_98_113_1.down
theorem row_98_113 : Rows 98 113 114 := single (bind run_98_113_0 run_98_113_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_23_0 : PLift (rest 100 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_23_0 : rest 100 23 0 = true := vizMemCalc_run_100_23_0.down
theorem row_100_23 : Rows 100 23 24 := single run_100_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_86_0 : PLift (cut 101 86 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_86_0 : cut 101 86 0 16 = true := vizMemCalc_run_101_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_86_1 : PLift (rest 101 86 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_86_1 : rest 101 86 16 = true := vizMemCalc_run_101_86_1.down
theorem row_101_86 : Rows 101 86 87 := single (bind run_101_86_0 run_101_86_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_98 : PLift (many 102 98 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_98 : many 102 98 2 = true := vizMemCalc_run_102_98.down
theorem row_102_98 : Rows 102 98 100 := block run_102_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_103_0 : PLift (rest 102 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_103_0 : rest 102 103 0 = true := vizMemCalc_run_102_103_0.down
theorem row_102_103 : Rows 102 103 104 := single run_102_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_12_0 : PLift (cut 105 12 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_12_0 : cut 105 12 0 18 = true := vizMemCalc_run_105_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_12_1 : PLift (cut 105 12 18 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_12_1 : cut 105 12 18 7 = true := vizMemCalc_run_105_12_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_12_2 : PLift (rest 105 12 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_12_2 : rest 105 12 25 = true := vizMemCalc_run_105_12_2.down
theorem row_105_12 : Rows 105 12 13 := single (bind run_105_12_0 (bind run_105_12_1 run_105_12_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_16_0 : PLift (cut 105 16 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_16_0 : cut 105 16 0 29 = true := vizMemCalc_run_105_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_16_1 : PLift (rest 105 16 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_16_1 : rest 105 16 29 = true := vizMemCalc_run_105_16_1.down
theorem row_105_16 : Rows 105 16 17 := single (bind run_105_16_0 run_105_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_20_0 : PLift (cut 105 20 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_20_0 : cut 105 20 0 16 = true := vizMemCalc_run_105_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_20_1 : PLift (cut 105 20 16 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_20_1 : cut 105 20 16 12 = true := vizMemCalc_run_105_20_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_20_2 : PLift (rest 105 20 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_20_2 : rest 105 20 28 = true := vizMemCalc_run_105_20_2.down
theorem row_105_20 : Rows 105 20 21 := single (bind run_105_20_0 (bind run_105_20_1 run_105_20_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_62_0 : PLift (cut 105 62 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_62_0 : cut 105 62 0 9 = true := vizMemCalc_run_105_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_62_1 : PLift (cut 105 62 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_62_1 : cut 105 62 9 7 = true := vizMemCalc_run_105_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_62_2 : PLift (cut 105 62 16 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_62_2 : cut 105 62 16 23 = true := vizMemCalc_run_105_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_62_3 : PLift (rest 105 62 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_62_3 : rest 105 62 39 = true := vizMemCalc_run_105_62_3.down
theorem row_105_62 : Rows 105 62 63 := single (bind run_105_62_0 (bind run_105_62_1 (bind run_105_62_2 run_105_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_115_0 : PLift (cut 105 115 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_115_0 : cut 105 115 0 9 = true := vizMemCalc_run_105_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_115_1 : PLift (rest 105 115 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_115_1 : rest 105 115 9 = true := vizMemCalc_run_105_115_1.down
theorem row_105_115 : Rows 105 115 116 := single (bind run_105_115_0 run_105_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_13 : PLift (many 110 13 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_110_13 : many 110 13 2 = true := vizMemCalc_run_110_13.down
theorem row_110_13 : Rows 110 13 15 := block run_110_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_8 : PLift (many 115 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_8 : many 115 8 2 = true := vizMemCalc_run_115_8.down
theorem row_115_8 : Rows 115 8 10 := block run_115_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_114_0 : PLift (rest 118 114 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_114_0 : rest 118 114 0 = true := vizMemCalc_run_118_114_0.down
theorem row_118_114 : Rows 118 114 115 := single run_118_114_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_26_0 : PLift (cut 119 26 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_26_0 : cut 119 26 0 9 = true := vizMemCalc_run_119_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_26_1 : PLift (cut 119 26 9 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_26_1 : cut 119 26 9 15 = true := vizMemCalc_run_119_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_26_2 : PLift (cut 119 26 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_26_2 : cut 119 26 24 11 = true := vizMemCalc_run_119_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_26_3 : PLift (cut 119 26 35 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_26_3 : cut 119 26 35 3 = true := vizMemCalc_run_119_26_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_26_4 : PLift (rest 119 26 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_26_4 : rest 119 26 38 = true := vizMemCalc_run_119_26_4.down
theorem row_119_26 : Rows 119 26 27 := single (bind run_119_26_0 (bind run_119_26_1 (bind run_119_26_2 (bind run_119_26_3 run_119_26_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_40_0 : PLift (cut 122 40 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_40_0 : cut 122 40 0 6 = true := vizMemCalc_run_122_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_40_1 : PLift (cut 122 40 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_40_1 : cut 122 40 6 2 = true := vizMemCalc_run_122_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_40_2 : PLift (cut 122 40 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_40_2 : cut 122 40 8 2 = true := vizMemCalc_run_122_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_40_3 : PLift (rest 122 40 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_40_3 : rest 122 40 10 = true := vizMemCalc_run_122_40_3.down
theorem row_122_40 : Rows 122 40 41 := single (bind run_122_40_0 (bind run_122_40_1 (bind run_122_40_2 run_122_40_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_84_0 : PLift (cut 122 84 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_84_0 : cut 122 84 0 9 = true := vizMemCalc_run_122_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_84_1 : PLift (rest 122 84 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_84_1 : rest 122 84 9 = true := vizMemCalc_run_122_84_1.down
theorem row_122_84 : Rows 122 84 85 := single (bind run_122_84_0 run_122_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_38_0 : PLift (rest 124 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_38_0 : rest 124 38 0 = true := vizMemCalc_run_124_38_0.down
theorem row_124_38 : Rows 124 38 39 := single run_124_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_54_0 : PLift (rest 124 54 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_54_0 : rest 124 54 0 = true := vizMemCalc_run_124_54_0.down
theorem row_124_54 : Rows 124 54 55 := single run_124_54_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_88_0 : PLift (cut 125 88 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_88_0 : cut 125 88 0 8 = true := vizMemCalc_run_125_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_88_1 : PLift (cut 125 88 8 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_88_1 : cut 125 88 8 9 = true := vizMemCalc_run_125_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_88_2 : PLift (rest 125 88 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_88_2 : rest 125 88 17 = true := vizMemCalc_run_125_88_2.down
theorem row_125_88 : Rows 125 88 89 := single (bind run_125_88_0 (bind run_125_88_1 run_125_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_3 : PLift (many 127 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_3 : many 127 3 2 = true := vizMemCalc_run_127_3.down
theorem row_127_3 : Rows 127 3 5 := block run_127_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_0_0 : PLift (cut 128 0 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_0_0 : cut 128 0 0 8 = true := vizMemCalc_run_128_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_0_1 : PLift (rest 128 0 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_0_1 : rest 128 0 8 = true := vizMemCalc_run_128_0_1.down
theorem row_128_0 : Rows 128 0 1 := single (bind run_128_0_0 run_128_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_0 : PLift (cut 129 55 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_55_0 : cut 129 55 0 9 = true := vizMemCalc_run_129_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_1 : PLift (cut 129 55 9 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_55_1 : cut 129 55 9 12 = true := vizMemCalc_run_129_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_2 : PLift (cut 129 55 21 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_55_2 : cut 129 55 21 10 = true := vizMemCalc_run_129_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_3 : PLift (cut 129 55 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_55_3 : cut 129 55 31 4 = true := vizMemCalc_run_129_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_4 : PLift (cut 129 55 35 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_55_4 : cut 129 55 35 4 = true := vizMemCalc_run_129_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_55_5 : PLift (rest 129 55 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_55_5 : rest 129 55 39 = true := vizMemCalc_run_129_55_5.down
theorem row_129_55 : Rows 129 55 56 := single (bind run_129_55_0 (bind run_129_55_1 (bind run_129_55_2 (bind run_129_55_3 (bind run_129_55_4 run_129_55_5)))))


end KTen.SupportBatch
