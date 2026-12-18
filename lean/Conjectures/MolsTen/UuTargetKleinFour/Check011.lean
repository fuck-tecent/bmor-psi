import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_12_2_0 : PLift (cut 12 2 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_12_2_0 : cut 12 2 0 3 = true := vizMemCalc_run_12_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_12_2_1 : PLift (rest 12 2 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_12_2_1 : rest 12 2 3 = true := vizMemCalc_run_12_2_1.down
theorem row_12_2 : Rows 12 2 3 := single (bind run_12_2_0 run_12_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_16_7 : PLift (many 16 7 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_16_7 : many 16 7 3 = true := vizMemCalc_run_16_7.down
theorem row_16_7 : Rows 16 7 10 := block run_16_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_24_0 : PLift (rest 27 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_24_0 : rest 27 24 0 = true := vizMemCalc_run_27_24_0.down
theorem row_27_24 : Rows 27 24 25 := single run_27_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_61 : PLift (many 27 61 24 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_61 : many 27 61 24 = true := vizMemCalc_run_27_61.down
theorem row_27_61 : Rows 27 61 85 := block run_27_61

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_6_0 : PLift (cut 36 6 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_6_0 : cut 36 6 0 11 = true := vizMemCalc_run_36_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_6_1 : PLift (rest 36 6 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_6_1 : rest 36 6 11 = true := vizMemCalc_run_36_6_1.down
theorem row_36_6 : Rows 36 6 7 := single (bind run_36_6_0 run_36_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_0 : PLift (many 44 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_0 : many 44 0 4 = true := vizMemCalc_run_44_0.down
theorem row_44_0 : Rows 44 0 4 := block run_44_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_8 : PLift (many 44 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_8 : many 44 8 2 = true := vizMemCalc_run_44_8.down
theorem row_44_8 : Rows 44 8 10 := block run_44_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_18 : PLift (many 46 18 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_18 : many 46 18 2 = true := vizMemCalc_run_46_18.down
theorem row_46_18 : Rows 46 18 20 := block run_46_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_43_0 : PLift (rest 48 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_43_0 : rest 48 43 0 = true := vizMemCalc_run_48_43_0.down
theorem row_48_43 : Rows 48 43 44 := single run_48_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_91_0 : PLift (rest 49 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_91_0 : rest 49 91 0 = true := vizMemCalc_run_49_91_0.down
theorem row_49_91 : Rows 49 91 92 := single run_49_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_29_0 : PLift (cut 50 29 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_29_0 : cut 50 29 0 23 = true := vizMemCalc_run_50_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_29_1 : PLift (rest 50 29 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_29_1 : rest 50 29 23 = true := vizMemCalc_run_50_29_1.down
theorem row_50_29 : Rows 50 29 30 := single (bind run_50_29_0 run_50_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_41_0 : PLift (cut 50 41 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_41_0 : cut 50 41 0 18 = true := vizMemCalc_run_50_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_41_1 : PLift (cut 50 41 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_41_1 : cut 50 41 18 11 = true := vizMemCalc_run_50_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_41_2 : PLift (cut 50 41 29 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_41_2 : cut 50 41 29 14 = true := vizMemCalc_run_50_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_41_3 : PLift (rest 50 41 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_41_3 : rest 50 41 43 = true := vizMemCalc_run_50_41_3.down
theorem row_50_41 : Rows 50 41 42 := single (bind run_50_41_0 (bind run_50_41_1 (bind run_50_41_2 run_50_41_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_62_0 : PLift (cut 51 62 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_62_0 : cut 51 62 0 7 = true := vizMemCalc_run_51_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_62_1 : PLift (rest 51 62 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_62_1 : rest 51 62 7 = true := vizMemCalc_run_51_62_1.down
theorem row_51_62 : Rows 51 62 63 := single (bind run_51_62_0 run_51_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_6_0 : PLift (cut 52 6 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_6_0 : cut 52 6 0 14 = true := vizMemCalc_run_52_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_6_1 : PLift (cut 52 6 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_6_1 : cut 52 6 14 11 = true := vizMemCalc_run_52_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_6_2 : PLift (cut 52 6 25 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_6_2 : cut 52 6 25 10 = true := vizMemCalc_run_52_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_6_3 : PLift (rest 52 6 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_6_3 : rest 52 6 35 = true := vizMemCalc_run_52_6_3.down
theorem row_52_6 : Rows 52 6 7 := single (bind run_52_6_0 (bind run_52_6_1 (bind run_52_6_2 run_52_6_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_42_0 : PLift (cut 52 42 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_42_0 : cut 52 42 0 24 = true := vizMemCalc_run_52_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_42_1 : PLift (cut 52 42 24 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_42_1 : cut 52 42 24 15 = true := vizMemCalc_run_52_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_42_2 : PLift (cut 52 42 39 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_42_2 : cut 52 42 39 4 = true := vizMemCalc_run_52_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_42_3 : PLift (rest 52 42 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_42_3 : rest 52 42 43 = true := vizMemCalc_run_52_42_3.down
theorem row_52_42 : Rows 52 42 43 := single (bind run_52_42_0 (bind run_52_42_1 (bind run_52_42_2 run_52_42_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_81_0 : PLift (cut 52 81 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_81_0 : cut 52 81 0 12 = true := vizMemCalc_run_52_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_81_1 : PLift (cut 52 81 12 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_81_1 : cut 52 81 12 2 = true := vizMemCalc_run_52_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_81_2 : PLift (cut 52 81 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_81_2 : cut 52 81 14 11 = true := vizMemCalc_run_52_81_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_81_3 : PLift (cut 52 81 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_81_3 : cut 52 81 25 4 = true := vizMemCalc_run_52_81_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_81_4 : PLift (rest 52 81 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_81_4 : rest 52 81 29 = true := vizMemCalc_run_52_81_4.down
theorem row_52_81 : Rows 52 81 82 := single (bind run_52_81_0 (bind run_52_81_1 (bind run_52_81_2 (bind run_52_81_3 run_52_81_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_119_0 : PLift (cut 52 119 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_119_0 : cut 52 119 0 9 = true := vizMemCalc_run_52_119_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_119_1 : PLift (rest 52 119 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_119_1 : rest 52 119 9 = true := vizMemCalc_run_52_119_1.down
theorem row_52_119 : Rows 52 119 120 := single (bind run_52_119_0 run_52_119_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_81_0 : PLift (cut 55 81 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_81_0 : cut 55 81 0 10 = true := vizMemCalc_run_55_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_81_1 : PLift (cut 55 81 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_81_1 : cut 55 81 10 11 = true := vizMemCalc_run_55_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_81_2 : PLift (rest 55 81 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_81_2 : rest 55 81 21 = true := vizMemCalc_run_55_81_2.down
theorem row_55_81 : Rows 55 81 82 := single (bind run_55_81_0 (bind run_55_81_1 run_55_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_101_0 : PLift (rest 59 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_101_0 : rest 59 101 0 = true := vizMemCalc_run_59_101_0.down
theorem row_59_101 : Rows 59 101 102 := single run_59_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_15 : PLift (many 63 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_15 : many 63 15 2 = true := vizMemCalc_run_63_15.down
theorem row_63_15 : Rows 63 15 17 := block run_63_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_56 : PLift (many 63 56 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_56 : many 63 56 2 = true := vizMemCalc_run_63_56.down
theorem row_63_56 : Rows 63 56 58 := block run_63_56

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_24_0 : PLift (rest 66 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_24_0 : rest 66 24 0 = true := vizMemCalc_run_66_24_0.down
theorem row_66_24 : Rows 66 24 25 := single run_66_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_36_0 : PLift (rest 67 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_36_0 : rest 67 36 0 = true := vizMemCalc_run_67_36_0.down
theorem row_67_36 : Rows 67 36 37 := single run_67_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_32 : PLift (many 68 32 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_32 : many 68 32 2 = true := vizMemCalc_run_68_32.down
theorem row_68_32 : Rows 68 32 34 := block run_68_32

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_3 : PLift (many 69 3 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_3 : many 69 3 4 = true := vizMemCalc_run_69_3.down
theorem row_69_3 : Rows 69 3 7 := block run_69_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_52_0 : PLift (cut 69 52 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_52_0 : cut 69 52 0 28 = true := vizMemCalc_run_69_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_52_1 : PLift (rest 69 52 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_52_1 : rest 69 52 28 = true := vizMemCalc_run_69_52_1.down
theorem row_69_52 : Rows 69 52 53 := single (bind run_69_52_0 run_69_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_82_0 : PLift (cut 69 82 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_82_0 : cut 69 82 0 16 = true := vizMemCalc_run_69_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_82_1 : PLift (rest 69 82 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_82_1 : rest 69 82 16 = true := vizMemCalc_run_69_82_1.down
theorem row_69_82 : Rows 69 82 83 := single (bind run_69_82_0 run_69_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_79_0 : PLift (cut 70 79 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_79_0 : cut 70 79 0 11 = true := vizMemCalc_run_70_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_79_1 : PLift (rest 70 79 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_79_1 : rest 70 79 11 = true := vizMemCalc_run_70_79_1.down
theorem row_70_79 : Rows 70 79 80 := single (bind run_70_79_0 run_70_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_62_0 : PLift (cut 71 62 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_62_0 : cut 71 62 0 21 = true := vizMemCalc_run_71_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_62_1 : PLift (rest 71 62 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_62_1 : rest 71 62 21 = true := vizMemCalc_run_71_62_1.down
theorem row_71_62 : Rows 71 62 63 := single (bind run_71_62_0 run_71_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_100_0 : PLift (rest 71 100 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_100_0 : rest 71 100 0 = true := vizMemCalc_run_71_100_0.down
theorem row_71_100 : Rows 71 100 101 := single run_71_100_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_20_0 : PLift (rest 72 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_20_0 : rest 72 20 0 = true := vizMemCalc_run_72_20_0.down
theorem row_72_20 : Rows 72 20 21 := single run_72_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_74_0 : PLift (rest 72 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_74_0 : rest 72 74 0 = true := vizMemCalc_run_72_74_0.down
theorem row_72_74 : Rows 72 74 75 := single run_72_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_46_0 : PLift (cut 73 46 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_46_0 : cut 73 46 0 12 = true := vizMemCalc_run_73_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_46_1 : PLift (cut 73 46 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_46_1 : cut 73 46 12 9 = true := vizMemCalc_run_73_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_46_2 : PLift (cut 73 46 21 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_46_2 : cut 73 46 21 3 = true := vizMemCalc_run_73_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_46_3 : PLift (cut 73 46 24 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_46_3 : cut 73 46 24 13 = true := vizMemCalc_run_73_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_46_4 : PLift (rest 73 46 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_46_4 : rest 73 46 37 = true := vizMemCalc_run_73_46_4.down
theorem row_73_46 : Rows 73 46 47 := single (bind run_73_46_0 (bind run_73_46_1 (bind run_73_46_2 (bind run_73_46_3 run_73_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_54_0 : PLift (cut 74 54 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_54_0 : cut 74 54 0 19 = true := vizMemCalc_run_74_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_54_1 : PLift (cut 74 54 19 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_54_1 : cut 74 54 19 29 = true := vizMemCalc_run_74_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_54_2 : PLift (rest 74 54 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_54_2 : rest 74 54 48 = true := vizMemCalc_run_74_54_2.down
theorem row_74_54 : Rows 74 54 55 := single (bind run_74_54_0 (bind run_74_54_1 run_74_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_18_0 : PLift (cut 75 18 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_18_0 : cut 75 18 0 10 = true := vizMemCalc_run_75_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_18_1 : PLift (rest 75 18 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_18_1 : rest 75 18 10 = true := vizMemCalc_run_75_18_1.down
theorem row_75_18 : Rows 75 18 19 := single (bind run_75_18_0 run_75_18_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_45_0 : PLift (cut 75 45 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_45_0 : cut 75 45 0 37 = true := vizMemCalc_run_75_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_45_1 : PLift (rest 75 45 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_45_1 : rest 75 45 37 = true := vizMemCalc_run_75_45_1.down
theorem row_75_45 : Rows 75 45 46 := single (bind run_75_45_0 run_75_45_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_94_0 : PLift (cut 76 94 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_94_0 : cut 76 94 0 9 = true := vizMemCalc_run_76_94_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_94_1 : PLift (cut 76 94 9 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_94_1 : cut 76 94 9 15 = true := vizMemCalc_run_76_94_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_94_2 : PLift (rest 76 94 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_94_2 : rest 76 94 24 = true := vizMemCalc_run_76_94_2.down
theorem row_76_94 : Rows 76 94 95 := single (bind run_76_94_0 (bind run_76_94_1 run_76_94_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_35_0 : PLift (rest 78 35 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_35_0 : rest 78 35 0 = true := vizMemCalc_run_78_35_0.down
theorem row_78_35 : Rows 78 35 36 := single run_78_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_18 : PLift (many 80 18 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_18 : many 80 18 2 = true := vizMemCalc_run_80_18.down
theorem row_80_18 : Rows 80 18 20 := block run_80_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_21_0 : PLift (cut 80 21 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_21_0 : cut 80 21 0 16 = true := vizMemCalc_run_80_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_21_1 : PLift (rest 80 21 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_21_1 : rest 80 21 16 = true := vizMemCalc_run_80_21_1.down
theorem row_80_21 : Rows 80 21 22 := single (bind run_80_21_0 run_80_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_26_0 : PLift (cut 80 26 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_26_0 : cut 80 26 0 26 = true := vizMemCalc_run_80_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_26_1 : PLift (rest 80 26 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_26_1 : rest 80 26 26 = true := vizMemCalc_run_80_26_1.down
theorem row_80_26 : Rows 80 26 27 := single (bind run_80_26_0 run_80_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_27_0 : PLift (cut 82 27 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_27_0 : cut 82 27 0 23 = true := vizMemCalc_run_82_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_27_1 : PLift (rest 82 27 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_27_1 : rest 82 27 23 = true := vizMemCalc_run_82_27_1.down
theorem row_82_27 : Rows 82 27 28 := single (bind run_82_27_0 run_82_27_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_37_0 : PLift (cut 82 37 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_37_0 : cut 82 37 0 20 = true := vizMemCalc_run_82_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_37_1 : PLift (cut 82 37 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_37_1 : cut 82 37 20 9 = true := vizMemCalc_run_82_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_37_2 : PLift (rest 82 37 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_37_2 : rest 82 37 29 = true := vizMemCalc_run_82_37_2.down
theorem row_82_37 : Rows 82 37 38 := single (bind run_82_37_0 (bind run_82_37_1 run_82_37_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_52_0 : PLift (cut 86 52 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_52_0 : cut 86 52 0 28 = true := vizMemCalc_run_86_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_52_1 : PLift (rest 86 52 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_52_1 : rest 86 52 28 = true := vizMemCalc_run_86_52_1.down
theorem row_86_52 : Rows 86 52 53 := single (bind run_86_52_0 run_86_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_38_0 : PLift (rest 87 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_38_0 : rest 87 38 0 = true := vizMemCalc_run_87_38_0.down
theorem row_87_38 : Rows 87 38 39 := single run_87_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_41_0 : PLift (cut 87 41 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_41_0 : cut 87 41 0 20 = true := vizMemCalc_run_87_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_41_1 : PLift (cut 87 41 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_41_1 : cut 87 41 20 14 = true := vizMemCalc_run_87_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_41_2 : PLift (rest 87 41 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_41_2 : rest 87 41 34 = true := vizMemCalc_run_87_41_2.down
theorem row_87_41 : Rows 87 41 42 := single (bind run_87_41_0 (bind run_87_41_1 run_87_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_0 : PLift (cut 87 77 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_0 : cut 87 77 0 5 = true := vizMemCalc_run_87_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_1 : PLift (cut 87 77 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_1 : cut 87 77 5 1 = true := vizMemCalc_run_87_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_2 : PLift (cut 87 77 6 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_2 : cut 87 77 6 2 = true := vizMemCalc_run_87_77_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_3 : PLift (cut 87 77 8 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_3 : cut 87 77 8 4 = true := vizMemCalc_run_87_77_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_4 : PLift (cut 87 77 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_4 : cut 87 77 12 3 = true := vizMemCalc_run_87_77_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_5 : PLift (cut 87 77 15 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_5 : cut 87 77 15 7 = true := vizMemCalc_run_87_77_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_6 : PLift (cut 87 77 22 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_6 : cut 87 77 22 3 = true := vizMemCalc_run_87_77_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_7 : PLift (cut 87 77 25 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_7 : cut 87 77 25 3 = true := vizMemCalc_run_87_77_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_8 : PLift (cut 87 77 28 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_8 : cut 87 77 28 2 = true := vizMemCalc_run_87_77_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_9 : PLift (cut 87 77 30 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_77_9 : cut 87 77 30 1 = true := vizMemCalc_run_87_77_9.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_77_10 : PLift (rest 87 77 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_77_10 : rest 87 77 31 = true := vizMemCalc_run_87_77_10.down
theorem row_87_77 : Rows 87 77 78 := single (bind run_87_77_0 (bind run_87_77_1 (bind run_87_77_2 (bind run_87_77_3 (bind run_87_77_4 (bind run_87_77_5 (bind run_87_77_6 (bind run_87_77_7 (bind run_87_77_8 (bind run_87_77_9 run_87_77_10))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_8_0 : PLift (cut 88 8 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_8_0 : cut 88 8 0 16 = true := vizMemCalc_run_88_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_8_1 : PLift (cut 88 8 16 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_8_1 : cut 88 8 16 14 = true := vizMemCalc_run_88_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_8_2 : PLift (rest 88 8 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_8_2 : rest 88 8 30 = true := vizMemCalc_run_88_8_2.down
theorem row_88_8 : Rows 88 8 9 := single (bind run_88_8_0 (bind run_88_8_1 run_88_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_10_0 : PLift (cut 88 10 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_10_0 : cut 88 10 0 9 = true := vizMemCalc_run_88_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_10_1 : PLift (cut 88 10 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_10_1 : cut 88 10 9 5 = true := vizMemCalc_run_88_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_10_2 : PLift (cut 88 10 14 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_10_2 : cut 88 10 14 15 = true := vizMemCalc_run_88_10_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_10_3 : PLift (rest 88 10 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_10_3 : rest 88 10 29 = true := vizMemCalc_run_88_10_3.down
theorem row_88_10 : Rows 88 10 11 := single (bind run_88_10_0 (bind run_88_10_1 (bind run_88_10_2 run_88_10_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_113_0 : PLift (cut 88 113 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_113_0 : cut 88 113 0 7 = true := vizMemCalc_run_88_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_113_1 : PLift (rest 88 113 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_113_1 : rest 88 113 7 = true := vizMemCalc_run_88_113_1.down
theorem row_88_113 : Rows 88 113 114 := single (bind run_88_113_0 run_88_113_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_0_0 : PLift (cut 89 0 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_0_0 : cut 89 0 0 15 = true := vizMemCalc_run_89_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_0_1 : PLift (rest 89 0 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_0_1 : rest 89 0 15 = true := vizMemCalc_run_89_0_1.down
theorem row_89_0 : Rows 89 0 1 := single (bind run_89_0_0 run_89_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_15_0 : PLift (rest 89 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_15_0 : rest 89 15 0 = true := vizMemCalc_run_89_15_0.down
theorem row_89_15 : Rows 89 15 16 := single run_89_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_54_0 : PLift (cut 90 54 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_54_0 : cut 90 54 0 25 = true := vizMemCalc_run_90_54_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_54_1 : PLift (cut 90 54 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_54_1 : cut 90 54 25 4 = true := vizMemCalc_run_90_54_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_54_2 : PLift (rest 90 54 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_54_2 : rest 90 54 29 = true := vizMemCalc_run_90_54_2.down
theorem row_90_54 : Rows 90 54 55 := single (bind run_90_54_0 (bind run_90_54_1 run_90_54_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_132_0 : PLift (cut 90 132 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_132_0 : cut 90 132 0 7 = true := vizMemCalc_run_90_132_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_132_1 : PLift (cut 90 132 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_132_1 : cut 90 132 7 5 = true := vizMemCalc_run_90_132_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_132_2 : PLift (rest 90 132 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_132_2 : rest 90 132 12 = true := vizMemCalc_run_90_132_2.down
theorem row_90_132 : Rows 90 132 133 := single (bind run_90_132_0 (bind run_90_132_1 run_90_132_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_111 : PLift (many 97 111 21 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_97_111 : many 97 111 21 = true := vizMemCalc_run_97_111.down
theorem row_97_111 : Rows 97 111 132 := block run_97_111

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_84_0 : PLift (cut 98 84 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_84_0 : cut 98 84 0 16 = true := vizMemCalc_run_98_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_84_1 : PLift (cut 98 84 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_84_1 : cut 98 84 16 4 = true := vizMemCalc_run_98_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_84_2 : PLift (rest 98 84 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_84_2 : rest 98 84 20 = true := vizMemCalc_run_98_84_2.down
theorem row_98_84 : Rows 98 84 85 := single (bind run_98_84_0 (bind run_98_84_1 run_98_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_26_0 : PLift (cut 100 26 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_100_26_0 : cut 100 26 0 14 = true := vizMemCalc_run_100_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_26_1 : PLift (rest 100 26 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_26_1 : rest 100 26 14 = true := vizMemCalc_run_100_26_1.down
theorem row_100_26 : Rows 100 26 27 := single (bind run_100_26_0 run_100_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_46_0 : PLift (cut 101 46 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_46_0 : cut 101 46 0 7 = true := vizMemCalc_run_101_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_46_1 : PLift (cut 101 46 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_46_1 : cut 101 46 7 10 = true := vizMemCalc_run_101_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_46_2 : PLift (cut 101 46 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_46_2 : cut 101 46 17 7 = true := vizMemCalc_run_101_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_46_3 : PLift (cut 101 46 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_46_3 : cut 101 46 24 4 = true := vizMemCalc_run_101_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_46_4 : PLift (rest 101 46 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_46_4 : rest 101 46 28 = true := vizMemCalc_run_101_46_4.down
theorem row_101_46 : Rows 101 46 47 := single (bind run_101_46_0 (bind run_101_46_1 (bind run_101_46_2 (bind run_101_46_3 run_101_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_65_0 : PLift (cut 102 65 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_65_0 : cut 102 65 0 13 = true := vizMemCalc_run_102_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_65_1 : PLift (rest 102 65 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_65_1 : rest 102 65 13 = true := vizMemCalc_run_102_65_1.down
theorem row_102_65 : Rows 102 65 66 := single (bind run_102_65_0 run_102_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_84_0 : PLift (cut 102 84 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_84_0 : cut 102 84 0 10 = true := vizMemCalc_run_102_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_84_1 : PLift (rest 102 84 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_84_1 : rest 102 84 10 = true := vizMemCalc_run_102_84_1.down
theorem row_102_84 : Rows 102 84 85 := single (bind run_102_84_0 run_102_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_93_0 : PLift (cut 102 93 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_93_0 : cut 102 93 0 12 = true := vizMemCalc_run_102_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_93_1 : PLift (cut 102 93 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_93_1 : cut 102 93 12 7 = true := vizMemCalc_run_102_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_93_2 : PLift (rest 102 93 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_93_2 : rest 102 93 19 = true := vizMemCalc_run_102_93_2.down
theorem row_102_93 : Rows 102 93 94 := single (bind run_102_93_0 (bind run_102_93_1 run_102_93_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_16_0 : PLift (rest 103 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_16_0 : rest 103 16 0 = true := vizMemCalc_run_103_16_0.down
theorem row_103_16 : Rows 103 16 17 := single run_103_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_98_0 : PLift (rest 105 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_98_0 : rest 105 98 0 = true := vizMemCalc_run_105_98_0.down
theorem row_105_98 : Rows 105 98 99 := single run_105_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_5 : PLift (many 107 5 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_5 : many 107 5 4 = true := vizMemCalc_run_107_5.down
theorem row_107_5 : Rows 107 5 9 := block run_107_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_42 : PLift (many 109 42 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_109_42 : many 109 42 2 = true := vizMemCalc_run_109_42.down
theorem row_109_42 : Rows 109 42 44 := block run_109_42

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_32_0 : PLift (rest 113 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_32_0 : rest 113 32 0 = true := vizMemCalc_run_113_32_0.down
theorem row_113_32 : Rows 113 32 33 := single run_113_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_14_0 : PLift (cut 119 14 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_14_0 : cut 119 14 0 28 = true := vizMemCalc_run_119_14_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_14_1 : PLift (rest 119 14 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_14_1 : rest 119 14 28 = true := vizMemCalc_run_119_14_1.down
theorem row_119_14 : Rows 119 14 15 := single (bind run_119_14_0 run_119_14_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_0 : PLift (cut 119 21 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_21_0 : cut 119 21 0 3 = true := vizMemCalc_run_119_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_1 : PLift (cut 119 21 3 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_21_1 : cut 119 21 3 8 = true := vizMemCalc_run_119_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_2 : PLift (cut 119 21 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_21_2 : cut 119 21 11 4 = true := vizMemCalc_run_119_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_3 : PLift (cut 119 21 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_21_3 : cut 119 21 15 4 = true := vizMemCalc_run_119_21_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_4 : PLift (cut 119 21 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_21_4 : cut 119 21 19 5 = true := vizMemCalc_run_119_21_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_21_5 : PLift (rest 119 21 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_21_5 : rest 119 21 24 = true := vizMemCalc_run_119_21_5.down
theorem row_119_21 : Rows 119 21 22 := single (bind run_119_21_0 (bind run_119_21_1 (bind run_119_21_2 (bind run_119_21_3 (bind run_119_21_4 run_119_21_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_15_0 : PLift (cut 122 15 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_15_0 : cut 122 15 0 4 = true := vizMemCalc_run_122_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_15_1 : PLift (cut 122 15 4 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_15_1 : cut 122 15 4 5 = true := vizMemCalc_run_122_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_15_2 : PLift (cut 122 15 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_15_2 : cut 122 15 9 4 = true := vizMemCalc_run_122_15_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_15_3 : PLift (rest 122 15 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_15_3 : rest 122 15 13 = true := vizMemCalc_run_122_15_3.down
theorem row_122_15 : Rows 122 15 16 := single (bind run_122_15_0 (bind run_122_15_1 (bind run_122_15_2 run_122_15_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_46_0 : PLift (cut 125 46 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_46_0 : cut 125 46 0 13 = true := vizMemCalc_run_125_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_46_1 : PLift (cut 125 46 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_46_1 : cut 125 46 13 12 = true := vizMemCalc_run_125_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_46_2 : PLift (cut 125 46 25 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_46_2 : cut 125 46 25 5 = true := vizMemCalc_run_125_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_46_3 : PLift (rest 125 46 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_46_3 : rest 125 46 30 = true := vizMemCalc_run_125_46_3.down
theorem row_125_46 : Rows 125 46 47 := single (bind run_125_46_0 (bind run_125_46_1 (bind run_125_46_2 run_125_46_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_77_0 : PLift (cut 125 77 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_77_0 : cut 125 77 0 15 = true := vizMemCalc_run_125_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_77_1 : PLift (rest 125 77 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_77_1 : rest 125 77 15 = true := vizMemCalc_run_125_77_1.down
theorem row_125_77 : Rows 125 77 78 := single (bind run_125_77_0 run_125_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_108_0 : PLift (cut 125 108 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_108_0 : cut 125 108 0 8 = true := vizMemCalc_run_125_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_108_1 : PLift (rest 125 108 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_108_1 : rest 125 108 8 = true := vizMemCalc_run_125_108_1.down
theorem row_125_108 : Rows 125 108 109 := single (bind run_125_108_0 run_125_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_0_0 : PLift (rest 127 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_0_0 : rest 127 0 0 = true := vizMemCalc_run_127_0_0.down
theorem row_127_0 : Rows 127 0 1 := single run_127_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_35_0 : PLift (cut 127 35 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_35_0 : cut 127 35 0 22 = true := vizMemCalc_run_127_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_35_1 : PLift (rest 127 35 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_35_1 : rest 127 35 22 = true := vizMemCalc_run_127_35_1.down
theorem row_127_35 : Rows 127 35 36 := single (bind run_127_35_0 run_127_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_42_0 : PLift (rest 128 42 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_42_0 : rest 128 42 0 = true := vizMemCalc_run_128_42_0.down
theorem row_128_42 : Rows 128 42 43 := single run_128_42_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_65_0 : PLift (cut 128 65 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_65_0 : cut 128 65 0 5 = true := vizMemCalc_run_128_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_65_1 : PLift (cut 128 65 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_65_1 : cut 128 65 5 3 = true := vizMemCalc_run_128_65_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_65_2 : PLift (rest 128 65 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_65_2 : rest 128 65 8 = true := vizMemCalc_run_128_65_2.down
theorem row_128_65 : Rows 128 65 66 := single (bind run_128_65_0 (bind run_128_65_1 run_128_65_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_0 : PLift (cut 129 15 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_0 : cut 129 15 0 13 = true := vizMemCalc_run_129_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_1 : PLift (cut 129 15 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_1 : cut 129 15 13 2 = true := vizMemCalc_run_129_15_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_2 : PLift (cut 129 15 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_2 : cut 129 15 15 5 = true := vizMemCalc_run_129_15_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_3 : PLift (cut 129 15 20 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_3 : cut 129 15 20 4 = true := vizMemCalc_run_129_15_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_4 : PLift (cut 129 15 24 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_4 : cut 129 15 24 1 = true := vizMemCalc_run_129_15_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_5 : PLift (cut 129 15 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_15_5 : cut 129 15 25 1 = true := vizMemCalc_run_129_15_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_15_6 : PLift (rest 129 15 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_15_6 : rest 129 15 26 = true := vizMemCalc_run_129_15_6.down
theorem row_129_15 : Rows 129 15 16 := single (bind run_129_15_0 (bind run_129_15_1 (bind run_129_15_2 (bind run_129_15_3 (bind run_129_15_4 (bind run_129_15_5 run_129_15_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_20_0 : PLift (rest 129 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_20_0 : rest 129 20 0 = true := vizMemCalc_run_129_20_0.down
theorem row_129_20 : Rows 129 20 21 := single run_129_20_0


end KTen.SupportBatch
