import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_10 : PLift (many 6 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_6_10 : many 6 10 4 = true := vizMemCalc_run_6_10.down
theorem row_6_10 : Rows 6 10 14 := block run_6_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_34 : PLift (many 21 34 11 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_21_34 : many 21 34 11 = true := vizMemCalc_run_21_34.down
theorem row_21_34 : Rows 21 34 45 := block run_21_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_22_10 : PLift (many 22 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_22_10 : many 22 10 4 = true := vizMemCalc_run_22_10.down
theorem row_22_10 : Rows 22 10 14 := block run_22_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_6 : PLift (many 26 6 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_6 : many 26 6 5 = true := vizMemCalc_run_26_6.down
theorem row_26_6 : Rows 26 6 11 := block run_26_6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_52 : PLift (many 26 52 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_26_52 : many 26 52 23 = true := vizMemCalc_run_26_52.down
theorem row_26_52 : Rows 26 52 75 := block run_26_52

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_8 : PLift (many 31 8 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_31_8 : many 31 8 3 = true := vizMemCalc_run_31_8.down
theorem row_31_8 : Rows 31 8 11 := block run_31_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_9_0 : PLift (rest 36 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_9_0 : rest 36 9 0 = true := vizMemCalc_run_36_9_0.down
theorem row_36_9 : Rows 36 9 10 := single run_36_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_20_0 : PLift (cut 45 20 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_20_0 : cut 45 20 0 9 = true := vizMemCalc_run_45_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_20_1 : PLift (rest 45 20 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_20_1 : rest 45 20 9 = true := vizMemCalc_run_45_20_1.down
theorem row_45_20 : Rows 45 20 21 := single (bind run_45_20_0 run_45_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_51_0 : PLift (cut 45 51 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_51_0 : cut 45 51 0 8 = true := vizMemCalc_run_45_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_51_1 : PLift (cut 45 51 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_51_1 : cut 45 51 8 5 = true := vizMemCalc_run_45_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_51_2 : PLift (cut 45 51 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_51_2 : cut 45 51 13 10 = true := vizMemCalc_run_45_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_51_3 : PLift (cut 45 51 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_51_3 : cut 45 51 23 3 = true := vizMemCalc_run_45_51_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_51_4 : PLift (rest 45 51 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_51_4 : rest 45 51 26 = true := vizMemCalc_run_45_51_4.down
theorem row_45_51 : Rows 45 51 52 := single (bind run_45_51_0 (bind run_45_51_1 (bind run_45_51_2 (bind run_45_51_3 run_45_51_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_90 : PLift (many 45 90 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_90 : many 45 90 5 = true := vizMemCalc_run_45_90.down
theorem row_45_90 : Rows 45 90 95 := block run_45_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_27_0 : PLift (cut 48 27 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_27_0 : cut 48 27 0 37 = true := vizMemCalc_run_48_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_27_1 : PLift (rest 48 27 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_27_1 : rest 48 27 37 = true := vizMemCalc_run_48_27_1.down
theorem row_48_27 : Rows 48 27 28 := single (bind run_48_27_0 run_48_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_54_0 : PLift (cut 48 54 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_54_0 : cut 48 54 0 16 = true := vizMemCalc_run_48_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_54_1 : PLift (cut 48 54 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_54_1 : cut 48 54 16 4 = true := vizMemCalc_run_48_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_54_2 : PLift (cut 48 54 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_54_2 : cut 48 54 20 13 = true := vizMemCalc_run_48_54_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_54_3 : PLift (rest 48 54 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_54_3 : rest 48 54 33 = true := vizMemCalc_run_48_54_3.down
theorem row_48_54 : Rows 48 54 55 := single (bind run_48_54_0 (bind run_48_54_1 (bind run_48_54_2 run_48_54_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_105_0 : PLift (cut 49 105 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_105_0 : cut 49 105 0 4 = true := vizMemCalc_run_49_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_105_1 : PLift (rest 49 105 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_105_1 : rest 49 105 4 = true := vizMemCalc_run_49_105_1.down
theorem row_49_105 : Rows 49 105 106 := single (bind run_49_105_0 run_49_105_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_116_0 : PLift (cut 49 116 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_116_0 : cut 49 116 0 7 = true := vizMemCalc_run_49_116_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_116_1 : PLift (rest 49 116 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_116_1 : rest 49 116 7 = true := vizMemCalc_run_49_116_1.down
theorem row_49_116 : Rows 49 116 117 := single (bind run_49_116_0 run_49_116_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_17_0 : PLift (cut 50 17 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_17_0 : cut 50 17 0 22 = true := vizMemCalc_run_50_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_17_1 : PLift (rest 50 17 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_17_1 : rest 50 17 22 = true := vizMemCalc_run_50_17_1.down
theorem row_50_17 : Rows 50 17 18 := single (bind run_50_17_0 run_50_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_0 : PLift (cut 50 59 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_59_0 : cut 50 59 0 22 = true := vizMemCalc_run_50_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_1 : PLift (cut 50 59 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_59_1 : cut 50 59 22 6 = true := vizMemCalc_run_50_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_2 : PLift (cut 50 59 28 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_59_2 : cut 50 59 28 4 = true := vizMemCalc_run_50_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_3 : PLift (cut 50 59 32 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_59_3 : cut 50 59 32 9 = true := vizMemCalc_run_50_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_4 : PLift (cut 50 59 41 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_59_4 : cut 50 59 41 3 = true := vizMemCalc_run_50_59_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_59_5 : PLift (rest 50 59 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_59_5 : rest 50 59 44 = true := vizMemCalc_run_50_59_5.down
theorem row_50_59 : Rows 50 59 60 := single (bind run_50_59_0 (bind run_50_59_1 (bind run_50_59_2 (bind run_50_59_3 (bind run_50_59_4 run_50_59_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_112_0 : PLift (cut 50 112 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_112_0 : cut 50 112 0 8 = true := vizMemCalc_run_50_112_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_112_1 : PLift (rest 50 112 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_112_1 : rest 50 112 8 = true := vizMemCalc_run_50_112_1.down
theorem row_50_112 : Rows 50 112 113 := single (bind run_50_112_0 run_50_112_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_127_0 : PLift (cut 50 127 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_127_0 : cut 50 127 0 9 = true := vizMemCalc_run_50_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_127_1 : PLift (rest 50 127 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_127_1 : rest 50 127 9 = true := vizMemCalc_run_50_127_1.down
theorem row_50_127 : Rows 50 127 128 := single (bind run_50_127_0 run_50_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_100_0 : PLift (cut 51 100 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_100_0 : cut 51 100 0 10 = true := vizMemCalc_run_51_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_100_1 : PLift (rest 51 100 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_100_1 : rest 51 100 10 = true := vizMemCalc_run_51_100_1.down
theorem row_51_100 : Rows 51 100 101 := single (bind run_51_100_0 run_51_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_90_0 : PLift (cut 52 90 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_90_0 : cut 52 90 0 14 = true := vizMemCalc_run_52_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_90_1 : PLift (rest 52 90 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_90_1 : rest 52 90 14 = true := vizMemCalc_run_52_90_1.down
theorem row_52_90 : Rows 52 90 91 := single (bind run_52_90_0 run_52_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_66_0 : PLift (rest 54 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_66_0 : rest 54 66 0 = true := vizMemCalc_run_54_66_0.down
theorem row_54_66 : Rows 54 66 67 := single run_54_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_61_0 : PLift (rest 55 61 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_61_0 : rest 55 61 0 = true := vizMemCalc_run_55_61_0.down
theorem row_55_61 : Rows 55 61 62 := single run_55_61_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_68_0 : PLift (cut 58 68 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_68_0 : cut 58 68 0 4 = true := vizMemCalc_run_58_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_68_1 : PLift (cut 58 68 4 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_68_1 : cut 58 68 4 7 = true := vizMemCalc_run_58_68_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_68_2 : PLift (rest 58 68 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_68_2 : rest 58 68 11 = true := vizMemCalc_run_58_68_2.down
theorem row_58_68 : Rows 58 68 69 := single (bind run_58_68_0 (bind run_58_68_1 run_58_68_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_61_21 : PLift (many 61 21 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_61_21 : many 61 21 3 = true := vizMemCalc_run_61_21.down
theorem row_61_21 : Rows 61 21 24 := block run_61_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_31_0 : PLift (rest 63 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_31_0 : rest 63 31 0 = true := vizMemCalc_run_63_31_0.down
theorem row_63_31 : Rows 63 31 32 := single run_63_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_33 : PLift (many 66 33 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_33 : many 66 33 2 = true := vizMemCalc_run_66_33.down
theorem row_66_33 : Rows 66 33 35 := block run_66_33

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_37_0 : PLift (rest 67 37 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_37_0 : rest 67 37 0 = true := vizMemCalc_run_67_37_0.down
theorem row_67_37 : Rows 67 37 38 := single run_67_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_51_0 : PLift (rest 67 51 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_51_0 : rest 67 51 0 = true := vizMemCalc_run_67_51_0.down
theorem row_67_51 : Rows 67 51 52 := single run_67_51_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_63_0 : PLift (rest 67 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_63_0 : rest 67 63 0 = true := vizMemCalc_run_67_63_0.down
theorem row_67_63 : Rows 67 63 64 := single run_67_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_22 : PLift (many 68 22 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_22 : many 68 22 3 = true := vizMemCalc_run_68_22.down
theorem row_68_22 : Rows 68 22 25 := block run_68_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_75_0 : PLift (rest 69 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_75_0 : rest 69 75 0 = true := vizMemCalc_run_69_75_0.down
theorem row_69_75 : Rows 69 75 76 := single run_69_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_31_0 : PLift (rest 71 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_31_0 : rest 71 31 0 = true := vizMemCalc_run_71_31_0.down
theorem row_71_31 : Rows 71 31 32 := single run_71_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_110_0 : PLift (cut 71 110 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_110_0 : cut 71 110 0 13 = true := vizMemCalc_run_71_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_110_1 : PLift (rest 71 110 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_110_1 : rest 71 110 13 = true := vizMemCalc_run_71_110_1.down
theorem row_71_110 : Rows 71 110 111 := single (bind run_71_110_0 run_71_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_69_0 : PLift (rest 72 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_69_0 : rest 72 69 0 = true := vizMemCalc_run_72_69_0.down
theorem row_72_69 : Rows 72 69 70 := single run_72_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_82_0 : PLift (cut 73 82 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_82_0 : cut 73 82 0 20 = true := vizMemCalc_run_73_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_82_1 : PLift (rest 73 82 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_82_1 : rest 73 82 20 = true := vizMemCalc_run_73_82_1.down
theorem row_73_82 : Rows 73 82 83 := single (bind run_73_82_0 run_73_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_0_0 : PLift (cut 74 0 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_0_0 : cut 74 0 0 20 = true := vizMemCalc_run_74_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_0_1 : PLift (cut 74 0 20 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_0_1 : cut 74 0 20 15 = true := vizMemCalc_run_74_0_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_0_2 : PLift (rest 74 0 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_0_2 : rest 74 0 35 = true := vizMemCalc_run_74_0_2.down
theorem row_74_0 : Rows 74 0 1 := single (bind run_74_0_0 (bind run_74_0_1 run_74_0_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_16_0 : PLift (cut 74 16 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_16_0 : cut 74 16 0 25 = true := vizMemCalc_run_74_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_16_1 : PLift (cut 74 16 25 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_16_1 : cut 74 16 25 8 = true := vizMemCalc_run_74_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_16_2 : PLift (rest 74 16 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_16_2 : rest 74 16 33 = true := vizMemCalc_run_74_16_2.down
theorem row_74_16 : Rows 74 16 17 := single (bind run_74_16_0 (bind run_74_16_1 run_74_16_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_103_0 : PLift (rest 75 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_103_0 : rest 75 103 0 = true := vizMemCalc_run_75_103_0.down
theorem row_75_103 : Rows 75 103 104 := single run_75_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_0 : PLift (cut 76 59 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_0 : cut 76 59 0 9 = true := vizMemCalc_run_76_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_1 : PLift (cut 76 59 9 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_1 : cut 76 59 9 9 = true := vizMemCalc_run_76_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_2 : PLift (cut 76 59 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_2 : cut 76 59 18 2 = true := vizMemCalc_run_76_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_3 : PLift (cut 76 59 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_3 : cut 76 59 20 10 = true := vizMemCalc_run_76_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_4 : PLift (cut 76 59 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_4 : cut 76 59 30 6 = true := vizMemCalc_run_76_59_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_5 : PLift (cut 76 59 36 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_59_5 : cut 76 59 36 7 = true := vizMemCalc_run_76_59_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_59_6 : PLift (rest 76 59 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_59_6 : rest 76 59 43 = true := vizMemCalc_run_76_59_6.down
theorem row_76_59 : Rows 76 59 60 := single (bind run_76_59_0 (bind run_76_59_1 (bind run_76_59_2 (bind run_76_59_3 (bind run_76_59_4 (bind run_76_59_5 run_76_59_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_131_0 : PLift (cut 76 131 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_131_0 : cut 76 131 0 10 = true := vizMemCalc_run_76_131_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_131_1 : PLift (rest 76 131 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_131_1 : rest 76 131 10 = true := vizMemCalc_run_76_131_1.down
theorem row_76_131 : Rows 76 131 132 := single (bind run_76_131_0 run_76_131_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_35_0 : PLift (cut 79 35 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_35_0 : cut 79 35 0 23 = true := vizMemCalc_run_79_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_35_1 : PLift (rest 79 35 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_35_1 : rest 79 35 23 = true := vizMemCalc_run_79_35_1.down
theorem row_79_35 : Rows 79 35 36 := single (bind run_79_35_0 run_79_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_47 : PLift (many 81 47 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_47 : many 81 47 2 = true := vizMemCalc_run_81_47.down
theorem row_81_47 : Rows 81 47 49 := block run_81_47

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_0 : PLift (cut 82 30 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_0 : cut 82 30 0 10 = true := vizMemCalc_run_82_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_1 : PLift (cut 82 30 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_1 : cut 82 30 10 4 = true := vizMemCalc_run_82_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_2 : PLift (cut 82 30 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_2 : cut 82 30 14 6 = true := vizMemCalc_run_82_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_3 : PLift (cut 82 30 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_3 : cut 82 30 20 2 = true := vizMemCalc_run_82_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_4 : PLift (cut 82 30 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_4 : cut 82 30 22 4 = true := vizMemCalc_run_82_30_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_5 : PLift (cut 82 30 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_5 : cut 82 30 26 5 = true := vizMemCalc_run_82_30_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_6 : PLift (cut 82 30 31 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_30_6 : cut 82 30 31 5 = true := vizMemCalc_run_82_30_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_30_7 : PLift (rest 82 30 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_30_7 : rest 82 30 36 = true := vizMemCalc_run_82_30_7.down
theorem row_82_30 : Rows 82 30 31 := single (bind run_82_30_0 (bind run_82_30_1 (bind run_82_30_2 (bind run_82_30_3 (bind run_82_30_4 (bind run_82_30_5 (bind run_82_30_6 run_82_30_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_41_0 : PLift (cut 82 41 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_41_0 : cut 82 41 0 15 = true := vizMemCalc_run_82_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_41_1 : PLift (cut 82 41 15 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_41_1 : cut 82 41 15 13 = true := vizMemCalc_run_82_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_41_2 : PLift (rest 82 41 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_41_2 : rest 82 41 28 = true := vizMemCalc_run_82_41_2.down
theorem row_82_41 : Rows 82 41 42 := single (bind run_82_41_0 (bind run_82_41_1 run_82_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_5_0 : PLift (cut 84 5 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_5_0 : cut 84 5 0 8 = true := vizMemCalc_run_84_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_5_1 : PLift (cut 84 5 8 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_5_1 : cut 84 5 8 1 = true := vizMemCalc_run_84_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_5_2 : PLift (cut 84 5 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_5_2 : cut 84 5 9 5 = true := vizMemCalc_run_84_5_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_5_3 : PLift (rest 84 5 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_5_3 : rest 84 5 14 = true := vizMemCalc_run_84_5_3.down
theorem row_84_5 : Rows 84 5 6 := single (bind run_84_5_0 (bind run_84_5_1 (bind run_84_5_2 run_84_5_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_28_0 : PLift (cut 84 28 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_28_0 : cut 84 28 0 20 = true := vizMemCalc_run_84_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_28_1 : PLift (cut 84 28 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_28_1 : cut 84 28 20 12 = true := vizMemCalc_run_84_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_28_2 : PLift (rest 84 28 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_28_2 : rest 84 28 32 = true := vizMemCalc_run_84_28_2.down
theorem row_84_28 : Rows 84 28 29 := single (bind run_84_28_0 (bind run_84_28_1 run_84_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_61_0 : PLift (cut 84 61 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_61_0 : cut 84 61 0 16 = true := vizMemCalc_run_84_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_61_1 : PLift (cut 84 61 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_61_1 : cut 84 61 16 5 = true := vizMemCalc_run_84_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_61_2 : PLift (rest 84 61 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_61_2 : rest 84 61 21 = true := vizMemCalc_run_84_61_2.down
theorem row_84_61 : Rows 84 61 62 := single (bind run_84_61_0 (bind run_84_61_1 run_84_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_95_0 : PLift (rest 84 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_95_0 : rest 84 95 0 = true := vizMemCalc_run_84_95_0.down
theorem row_84_95 : Rows 84 95 96 := single run_84_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_8_0 : PLift (rest 86 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_8_0 : rest 86 8 0 = true := vizMemCalc_run_86_8_0.down
theorem row_86_8 : Rows 86 8 9 := single run_86_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_58_0 : PLift (cut 87 58 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_58_0 : cut 87 58 0 19 = true := vizMemCalc_run_87_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_58_1 : PLift (cut 87 58 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_58_1 : cut 87 58 19 8 = true := vizMemCalc_run_87_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_58_2 : PLift (rest 87 58 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_58_2 : rest 87 58 27 = true := vizMemCalc_run_87_58_2.down
theorem row_87_58 : Rows 87 58 59 := single (bind run_87_58_0 (bind run_87_58_1 run_87_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_39_0 : PLift (cut 88 39 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_39_0 : cut 88 39 0 15 = true := vizMemCalc_run_88_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_39_1 : PLift (cut 88 39 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_39_1 : cut 88 39 15 10 = true := vizMemCalc_run_88_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_39_2 : PLift (cut 88 39 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_39_2 : cut 88 39 25 18 = true := vizMemCalc_run_88_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_39_3 : PLift (rest 88 39 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_39_3 : rest 88 39 43 = true := vizMemCalc_run_88_39_3.down
theorem row_88_39 : Rows 88 39 40 := single (bind run_88_39_0 (bind run_88_39_1 (bind run_88_39_2 run_88_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_62_0 : PLift (cut 88 62 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_62_0 : cut 88 62 0 21 = true := vizMemCalc_run_88_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_62_1 : PLift (cut 88 62 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_62_1 : cut 88 62 21 4 = true := vizMemCalc_run_88_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_62_2 : PLift (cut 88 62 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_62_2 : cut 88 62 25 18 = true := vizMemCalc_run_88_62_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_62_3 : PLift (rest 88 62 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_62_3 : rest 88 62 43 = true := vizMemCalc_run_88_62_3.down
theorem row_88_62 : Rows 88 62 63 := single (bind run_88_62_0 (bind run_88_62_1 (bind run_88_62_2 run_88_62_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_7_0 : PLift (cut 89 7 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_7_0 : cut 89 7 0 4 = true := vizMemCalc_run_89_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_7_1 : PLift (cut 89 7 4 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_7_1 : cut 89 7 4 6 = true := vizMemCalc_run_89_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_7_2 : PLift (cut 89 7 10 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_7_2 : cut 89 7 10 1 = true := vizMemCalc_run_89_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_7_3 : PLift (cut 89 7 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_7_3 : cut 89 7 11 5 = true := vizMemCalc_run_89_7_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_7_4 : PLift (rest 89 7 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_7_4 : rest 89 7 16 = true := vizMemCalc_run_89_7_4.down
theorem row_89_7 : Rows 89 7 8 := single (bind run_89_7_0 (bind run_89_7_1 (bind run_89_7_2 (bind run_89_7_3 run_89_7_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_79_0 : PLift (cut 89 79 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_79_0 : cut 89 79 0 24 = true := vizMemCalc_run_89_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_79_1 : PLift (rest 89 79 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_79_1 : rest 89 79 24 = true := vizMemCalc_run_89_79_1.down
theorem row_89_79 : Rows 89 79 80 := single (bind run_89_79_0 run_89_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_7_0 : PLift (rest 93 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_7_0 : rest 93 7 0 = true := vizMemCalc_run_93_7_0.down
theorem row_93_7 : Rows 93 7 8 := single run_93_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_25_0 : PLift (cut 97 25 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_25_0 : cut 97 25 0 16 = true := vizMemCalc_run_97_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_25_1 : PLift (rest 97 25 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_25_1 : rest 97 25 16 = true := vizMemCalc_run_97_25_1.down
theorem row_97_25 : Rows 97 25 26 := single (bind run_97_25_0 run_97_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_28_0 : PLift (rest 97 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_28_0 : rest 97 28 0 = true := vizMemCalc_run_97_28_0.down
theorem row_97_28 : Rows 97 28 29 := single run_97_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_47_0 : PLift (cut 97 47 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_47_0 : cut 97 47 0 11 = true := vizMemCalc_run_97_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_47_1 : PLift (cut 97 47 11 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_47_1 : cut 97 47 11 24 = true := vizMemCalc_run_97_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_47_2 : PLift (rest 97 47 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_47_2 : rest 97 47 35 = true := vizMemCalc_run_97_47_2.down
theorem row_97_47 : Rows 97 47 48 := single (bind run_97_47_0 (bind run_97_47_1 run_97_47_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_73_0 : PLift (rest 97 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_73_0 : rest 97 73 0 = true := vizMemCalc_run_97_73_0.down
theorem row_97_73 : Rows 97 73 74 := single run_97_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_25_0 : PLift (cut 98 25 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_25_0 : cut 98 25 0 19 = true := vizMemCalc_run_98_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_25_1 : PLift (cut 98 25 19 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_25_1 : cut 98 25 19 13 = true := vizMemCalc_run_98_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_25_2 : PLift (rest 98 25 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_25_2 : rest 98 25 32 = true := vizMemCalc_run_98_25_2.down
theorem row_98_25 : Rows 98 25 26 := single (bind run_98_25_0 (bind run_98_25_1 run_98_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_43_0 : PLift (cut 98 43 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_43_0 : cut 98 43 0 23 = true := vizMemCalc_run_98_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_43_1 : PLift (cut 98 43 23 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_43_1 : cut 98 43 23 16 = true := vizMemCalc_run_98_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_43_2 : PLift (rest 98 43 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_43_2 : rest 98 43 39 = true := vizMemCalc_run_98_43_2.down
theorem row_98_43 : Rows 98 43 44 := single (bind run_98_43_0 (bind run_98_43_1 run_98_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_49_0 : PLift (cut 98 49 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_49_0 : cut 98 49 0 18 = true := vizMemCalc_run_98_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_49_1 : PLift (cut 98 49 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_49_1 : cut 98 49 18 5 = true := vizMemCalc_run_98_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_49_2 : PLift (cut 98 49 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_49_2 : cut 98 49 23 6 = true := vizMemCalc_run_98_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_49_3 : PLift (cut 98 49 29 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_49_3 : cut 98 49 29 5 = true := vizMemCalc_run_98_49_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_49_4 : PLift (rest 98 49 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_49_4 : rest 98 49 34 = true := vizMemCalc_run_98_49_4.down
theorem row_98_49 : Rows 98 49 50 := single (bind run_98_49_0 (bind run_98_49_1 (bind run_98_49_2 (bind run_98_49_3 run_98_49_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_121_0 : PLift (cut 102 121 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_121_0 : cut 102 121 0 7 = true := vizMemCalc_run_102_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_121_1 : PLift (rest 102 121 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_121_1 : rest 102 121 7 = true := vizMemCalc_run_102_121_1.down
theorem row_102_121 : Rows 102 121 122 := single (bind run_102_121_0 run_102_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_3_0 : PLift (cut 103 3 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_3_0 : cut 103 3 0 6 = true := vizMemCalc_run_103_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_3_1 : PLift (rest 103 3 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_3_1 : rest 103 3 6 = true := vizMemCalc_run_103_3_1.down
theorem row_103_3 : Rows 103 3 4 := single (bind run_103_3_0 run_103_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_71_0 : PLift (cut 103 71 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_71_0 : cut 103 71 0 11 = true := vizMemCalc_run_103_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_71_1 : PLift (rest 103 71 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_71_1 : rest 103 71 11 = true := vizMemCalc_run_103_71_1.down
theorem row_103_71 : Rows 103 71 72 := single (bind run_103_71_0 run_103_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_88_0 : PLift (cut 105 88 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_88_0 : cut 105 88 0 11 = true := vizMemCalc_run_105_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_88_1 : PLift (cut 105 88 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_88_1 : cut 105 88 11 5 = true := vizMemCalc_run_105_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_88_2 : PLift (cut 105 88 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_88_2 : cut 105 88 16 7 = true := vizMemCalc_run_105_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_88_3 : PLift (rest 105 88 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_88_3 : rest 105 88 23 = true := vizMemCalc_run_105_88_3.down
theorem row_105_88 : Rows 105 88 89 := single (bind run_105_88_0 (bind run_105_88_1 (bind run_105_88_2 run_105_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_90_0 : PLift (cut 105 90 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_90_0 : cut 105 90 0 11 = true := vizMemCalc_run_105_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_90_1 : PLift (cut 105 90 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_90_1 : cut 105 90 11 7 = true := vizMemCalc_run_105_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_90_2 : PLift (cut 105 90 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_90_2 : cut 105 90 18 2 = true := vizMemCalc_run_105_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_90_3 : PLift (cut 105 90 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_90_3 : cut 105 90 20 1 = true := vizMemCalc_run_105_90_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_90_4 : PLift (rest 105 90 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_90_4 : rest 105 90 21 = true := vizMemCalc_run_105_90_4.down
theorem row_105_90 : Rows 105 90 91 := single (bind run_105_90_0 (bind run_105_90_1 (bind run_105_90_2 (bind run_105_90_3 run_105_90_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_10 : PLift (many 111 10 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_10 : many 111 10 4 = true := vizMemCalc_run_111_10.down
theorem row_111_10 : Rows 111 10 14 := block run_111_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_115_25 : PLift (many 115 25 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_115_25 : many 115 25 8 = true := vizMemCalc_run_115_25.down
theorem row_115_25 : Rows 115 25 33 := block run_115_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_0_0 : PLift (cut 122 0 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_0_0 : cut 122 0 0 13 = true := vizMemCalc_run_122_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_0_1 : PLift (rest 122 0 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_0_1 : rest 122 0 13 = true := vizMemCalc_run_122_0_1.down
theorem row_122_0 : Rows 122 0 1 := single (bind run_122_0_0 run_122_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_1_0 : PLift (cut 122 1 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_1_0 : cut 122 1 0 9 = true := vizMemCalc_run_122_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_1_1 : PLift (rest 122 1 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_1_1 : rest 122 1 9 = true := vizMemCalc_run_122_1_1.down
theorem row_122_1 : Rows 122 1 2 := single (bind run_122_1_0 run_122_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_64 : PLift (many 122 64 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_64 : many 122 64 3 = true := vizMemCalc_run_122_64.down
theorem row_122_64 : Rows 122 64 67 := block run_122_64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_100_0 : PLift (cut 122 100 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_100_0 : cut 122 100 0 6 = true := vizMemCalc_run_122_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_100_1 : PLift (rest 122 100 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_100_1 : rest 122 100 6 = true := vizMemCalc_run_122_100_1.down
theorem row_122_100 : Rows 122 100 101 := single (bind run_122_100_0 run_122_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_46_0 : PLift (cut 124 46 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_46_0 : cut 124 46 0 9 = true := vizMemCalc_run_124_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_46_1 : PLift (cut 124 46 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_46_1 : cut 124 46 9 7 = true := vizMemCalc_run_124_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_46_2 : PLift (rest 124 46 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_46_2 : rest 124 46 16 = true := vizMemCalc_run_124_46_2.down
theorem row_124_46 : Rows 124 46 47 := single (bind run_124_46_0 (bind run_124_46_1 run_124_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_20_0 : PLift (rest 127 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_20_0 : rest 127 20 0 = true := vizMemCalc_run_127_20_0.down
theorem row_127_20 : Rows 127 20 21 := single run_127_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_45_0 : PLift (cut 129 45 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_45_0 : cut 129 45 0 12 = true := vizMemCalc_run_129_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_45_1 : PLift (cut 129 45 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_45_1 : cut 129 45 12 9 = true := vizMemCalc_run_129_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_45_2 : PLift (cut 129 45 21 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_45_2 : cut 129 45 21 14 = true := vizMemCalc_run_129_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_45_3 : PLift (rest 129 45 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_45_3 : rest 129 45 35 = true := vizMemCalc_run_129_45_3.down
theorem row_129_45 : Rows 129 45 46 := single (bind run_129_45_0 (bind run_129_45_1 (bind run_129_45_2 run_129_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_29_0 : PLift (cut 130 29 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_130_29_0 : cut 130 29 0 2 = true := vizMemCalc_run_130_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_29_1 : PLift (rest 130 29 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_130_29_1 : rest 130 29 2 = true := vizMemCalc_run_130_29_1.down
theorem row_130_29 : Rows 130 29 30 := single (bind run_130_29_0 run_130_29_1)


end KTen.SupportBatch
