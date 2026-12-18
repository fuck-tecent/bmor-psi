import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_5_12 : PLift (many 5 12 8 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_5_12 : many 5 12 8 = true := vizMemCalc_run_5_12.down
theorem row_5_12 : Rows 5 12 20 := block run_5_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_16 : PLift (many 11 16 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_11_16 : many 11 16 4 = true := vizMemCalc_run_11_16.down
theorem row_11_16 : Rows 11 16 20 := block run_11_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_41 : PLift (many 20 41 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_41 : many 20 41 2 = true := vizMemCalc_run_20_41.down
theorem row_20_41 : Rows 20 41 43 := block run_20_41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_23_0 : PLift (cut 21 23 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_21_23_0 : cut 21 23 0 12 = true := vizMemCalc_run_21_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_23_1 : PLift (rest 21 23 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_23_1 : rest 21 23 12 = true := vizMemCalc_run_21_23_1.down
theorem row_21_23 : Rows 21 23 24 := single (bind run_21_23_0 run_21_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_35_0 : PLift (many 35 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_35_0 : many 35 0 2 = true := vizMemCalc_run_35_0.down
theorem row_35_0 : Rows 35 0 2 := block run_35_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_5_0 : PLift (rest 36 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_5_0 : rest 36 5 0 = true := vizMemCalc_run_36_5_0.down
theorem row_36_5 : Rows 36 5 6 := single run_36_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_47_0 : PLift (cut 36 47 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_47_0 : cut 36 47 0 6 = true := vizMemCalc_run_36_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_47_1 : PLift (rest 36 47 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_47_1 : rest 36 47 6 = true := vizMemCalc_run_36_47_1.down
theorem row_36_47 : Rows 36 47 48 := single (bind run_36_47_0 run_36_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_13 : PLift (many 38 13 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_38_13 : many 38 13 5 = true := vizMemCalc_run_38_13.down
theorem row_38_13 : Rows 38 13 18 := block run_38_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_12_0 : PLift (rest 46 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_12_0 : rest 46 12 0 = true := vizMemCalc_run_46_12_0.down
theorem row_46_12 : Rows 46 12 13 := single run_46_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_0 : PLift (cut 47 37 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_0 : cut 47 37 0 5 = true := vizMemCalc_run_47_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_1 : PLift (cut 47 37 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_1 : cut 47 37 5 1 = true := vizMemCalc_run_47_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_2 : PLift (cut 47 37 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_2 : cut 47 37 6 5 = true := vizMemCalc_run_47_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_3 : PLift (cut 47 37 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_3 : cut 47 37 11 4 = true := vizMemCalc_run_47_37_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_4 : PLift (cut 47 37 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_4 : cut 47 37 15 5 = true := vizMemCalc_run_47_37_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_5 : PLift (cut 47 37 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_5 : cut 47 37 20 1 = true := vizMemCalc_run_47_37_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_6 : PLift (cut 47 37 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_37_6 : cut 47 37 21 1 = true := vizMemCalc_run_47_37_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_37_7 : PLift (rest 47 37 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_37_7 : rest 47 37 22 = true := vizMemCalc_run_47_37_7.down
theorem row_47_37 : Rows 47 37 38 := single (bind run_47_37_0 (bind run_47_37_1 (bind run_47_37_2 (bind run_47_37_3 (bind run_47_37_4 (bind run_47_37_5 (bind run_47_37_6 run_47_37_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_83_0 : PLift (cut 47 83 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_83_0 : cut 47 83 0 7 = true := vizMemCalc_run_47_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_83_1 : PLift (cut 47 83 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_83_1 : cut 47 83 7 11 = true := vizMemCalc_run_47_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_83_2 : PLift (rest 47 83 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_83_2 : rest 47 83 18 = true := vizMemCalc_run_47_83_2.down
theorem row_47_83 : Rows 47 83 84 := single (bind run_47_83_0 (bind run_47_83_1 run_47_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_18_0 : PLift (rest 48 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_18_0 : rest 48 18 0 = true := vizMemCalc_run_48_18_0.down
theorem row_48_18 : Rows 48 18 19 := single run_48_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_46_0 : PLift (cut 48 46 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_46_0 : cut 48 46 0 11 = true := vizMemCalc_run_48_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_46_1 : PLift (cut 48 46 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_46_1 : cut 48 46 11 5 = true := vizMemCalc_run_48_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_46_2 : PLift (cut 48 46 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_46_2 : cut 48 46 16 6 = true := vizMemCalc_run_48_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_46_3 : PLift (cut 48 46 22 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_46_3 : cut 48 46 22 8 = true := vizMemCalc_run_48_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_46_4 : PLift (rest 48 46 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_46_4 : rest 48 46 30 = true := vizMemCalc_run_48_46_4.down
theorem row_48_46 : Rows 48 46 47 := single (bind run_48_46_0 (bind run_48_46_1 (bind run_48_46_2 (bind run_48_46_3 run_48_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_51_0 : PLift (cut 49 51 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_51_0 : cut 49 51 0 11 = true := vizMemCalc_run_49_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_51_1 : PLift (cut 49 51 11 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_51_1 : cut 49 51 11 7 = true := vizMemCalc_run_49_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_51_2 : PLift (cut 49 51 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_51_2 : cut 49 51 18 11 = true := vizMemCalc_run_49_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_51_3 : PLift (rest 49 51 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_51_3 : rest 49 51 29 = true := vizMemCalc_run_49_51_3.down
theorem row_49_51 : Rows 49 51 52 := single (bind run_49_51_0 (bind run_49_51_1 (bind run_49_51_2 run_49_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_112_0 : PLift (rest 49 112 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_112_0 : rest 49 112 0 = true := vizMemCalc_run_49_112_0.down
theorem row_49_112 : Rows 49 112 113 := single run_49_112_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_8 : PLift (many 51 8 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_8 : many 51 8 3 = true := vizMemCalc_run_51_8.down
theorem row_51_8 : Rows 51 8 11 := block run_51_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_20_0 : PLift (cut 51 20 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_20_0 : cut 51 20 0 17 = true := vizMemCalc_run_51_20_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_20_1 : PLift (rest 51 20 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_20_1 : rest 51 20 17 = true := vizMemCalc_run_51_20_1.down
theorem row_51_20 : Rows 51 20 21 := single (bind run_51_20_0 run_51_20_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_32_0 : PLift (cut 51 32 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_32_0 : cut 51 32 0 22 = true := vizMemCalc_run_51_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_32_1 : PLift (rest 51 32 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_32_1 : rest 51 32 22 = true := vizMemCalc_run_51_32_1.down
theorem row_51_32 : Rows 51 32 33 := single (bind run_51_32_0 run_51_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_97 : PLift (many 52 97 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_52_97 : many 52 97 2 = true := vizMemCalc_run_52_97.down
theorem row_52_97 : Rows 52 97 99 := block run_52_97

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_105 : PLift (many 52 105 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_52_105 : many 52 105 2 = true := vizMemCalc_run_52_105.down
theorem row_52_105 : Rows 52 105 107 := block run_52_105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_67_0 : PLift (cut 55 67 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_67_0 : cut 55 67 0 12 = true := vizMemCalc_run_55_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_67_1 : PLift (rest 55 67 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_67_1 : rest 55 67 12 = true := vizMemCalc_run_55_67_1.down
theorem row_55_67 : Rows 55 67 68 := single (bind run_55_67_0 run_55_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_65_0 : PLift (cut 58 65 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_65_0 : cut 58 65 0 7 = true := vizMemCalc_run_58_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_65_1 : PLift (cut 58 65 7 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_65_1 : cut 58 65 7 11 = true := vizMemCalc_run_58_65_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_65_2 : PLift (rest 58 65 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_65_2 : rest 58 65 18 = true := vizMemCalc_run_58_65_2.down
theorem row_58_65 : Rows 58 65 66 := single (bind run_58_65_0 (bind run_58_65_1 run_58_65_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_111_0 : PLift (cut 58 111 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_111_0 : cut 58 111 0 9 = true := vizMemCalc_run_58_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_111_1 : PLift (cut 58 111 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_111_1 : cut 58 111 9 2 = true := vizMemCalc_run_58_111_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_111_2 : PLift (rest 58 111 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_111_2 : rest 58 111 11 = true := vizMemCalc_run_58_111_2.down
theorem row_58_111 : Rows 58 111 112 := single (bind run_58_111_0 (bind run_58_111_1 run_58_111_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_34 : PLift (many 62 34 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_62_34 : many 62 34 3 = true := vizMemCalc_run_62_34.down
theorem row_62_34 : Rows 62 34 37 := block run_62_34

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_29 : PLift (many 65 29 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_29 : many 65 29 4 = true := vizMemCalc_run_65_29.down
theorem row_65_29 : Rows 65 29 33 := block run_65_29

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_22 : PLift (many 67 22 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_22 : many 67 22 3 = true := vizMemCalc_run_67_22.down
theorem row_67_22 : Rows 67 22 25 := block run_67_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_43_0 : PLift (cut 70 43 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_43_0 : cut 70 43 0 26 = true := vizMemCalc_run_70_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_43_1 : PLift (rest 70 43 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_43_1 : rest 70 43 26 = true := vizMemCalc_run_70_43_1.down
theorem row_70_43 : Rows 70 43 44 := single (bind run_70_43_0 run_70_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_50_0 : PLift (rest 71 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_50_0 : rest 71 50 0 = true := vizMemCalc_run_71_50_0.down
theorem row_71_50 : Rows 71 50 51 := single run_71_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_90_0 : PLift (rest 71 90 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_90_0 : rest 71 90 0 = true := vizMemCalc_run_71_90_0.down
theorem row_71_90 : Rows 71 90 91 := single run_71_90_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_11 : PLift (many 72 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_11 : many 72 11 2 = true := vizMemCalc_run_72_11.down
theorem row_72_11 : Rows 72 11 13 := block run_72_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_84_0 : PLift (cut 73 84 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_84_0 : cut 73 84 0 11 = true := vizMemCalc_run_73_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_84_1 : PLift (cut 73 84 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_84_1 : cut 73 84 11 11 = true := vizMemCalc_run_73_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_84_2 : PLift (rest 73 84 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_84_2 : rest 73 84 22 = true := vizMemCalc_run_73_84_2.down
theorem row_73_84 : Rows 73 84 85 := single (bind run_73_84_0 (bind run_73_84_1 run_73_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_0 : PLift (cut 74 42 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_42_0 : cut 74 42 0 14 = true := vizMemCalc_run_74_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_1 : PLift (cut 74 42 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_42_1 : cut 74 42 14 6 = true := vizMemCalc_run_74_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_2 : PLift (cut 74 42 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_42_2 : cut 74 42 20 10 = true := vizMemCalc_run_74_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_3 : PLift (cut 74 42 30 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_42_3 : cut 74 42 30 6 = true := vizMemCalc_run_74_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_4 : PLift (cut 74 42 36 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_42_4 : cut 74 42 36 5 = true := vizMemCalc_run_74_42_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_42_5 : PLift (rest 74 42 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_42_5 : rest 74 42 41 = true := vizMemCalc_run_74_42_5.down
theorem row_74_42 : Rows 74 42 43 := single (bind run_74_42_0 (bind run_74_42_1 (bind run_74_42_2 (bind run_74_42_3 (bind run_74_42_4 run_74_42_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_32_0 : PLift (cut 75 32 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_32_0 : cut 75 32 0 14 = true := vizMemCalc_run_75_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_32_1 : PLift (cut 75 32 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_32_1 : cut 75 32 14 8 = true := vizMemCalc_run_75_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_32_2 : PLift (rest 75 32 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_32_2 : rest 75 32 22 = true := vizMemCalc_run_75_32_2.down
theorem row_75_32 : Rows 75 32 33 := single (bind run_75_32_0 (bind run_75_32_1 run_75_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_81_0 : PLift (cut 75 81 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_81_0 : cut 75 81 0 8 = true := vizMemCalc_run_75_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_81_1 : PLift (rest 75 81 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_81_1 : rest 75 81 8 = true := vizMemCalc_run_75_81_1.down
theorem row_75_81 : Rows 75 81 82 := single (bind run_75_81_0 run_75_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_39_0 : PLift (cut 76 39 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_39_0 : cut 76 39 0 15 = true := vizMemCalc_run_76_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_39_1 : PLift (cut 76 39 15 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_39_1 : cut 76 39 15 16 = true := vizMemCalc_run_76_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_39_2 : PLift (cut 76 39 31 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_39_2 : cut 76 39 31 4 = true := vizMemCalc_run_76_39_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_39_3 : PLift (rest 76 39 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_39_3 : rest 76 39 35 = true := vizMemCalc_run_76_39_3.down
theorem row_76_39 : Rows 76 39 40 := single (bind run_76_39_0 (bind run_76_39_1 (bind run_76_39_2 run_76_39_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_92_0 : PLift (cut 76 92 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_92_0 : cut 76 92 0 10 = true := vizMemCalc_run_76_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_92_1 : PLift (cut 76 92 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_92_1 : cut 76 92 10 5 = true := vizMemCalc_run_76_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_92_2 : PLift (cut 76 92 15 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_92_2 : cut 76 92 15 11 = true := vizMemCalc_run_76_92_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_92_3 : PLift (rest 76 92 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_92_3 : rest 76 92 26 = true := vizMemCalc_run_76_92_3.down
theorem row_76_92 : Rows 76 92 93 := single (bind run_76_92_0 (bind run_76_92_1 (bind run_76_92_2 run_76_92_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_14_0 : PLift (rest 77 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_14_0 : rest 77 14 0 = true := vizMemCalc_run_77_14_0.down
theorem row_77_14 : Rows 77 14 15 := single run_77_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_23_0 : PLift (cut 77 23 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_23_0 : cut 77 23 0 6 = true := vizMemCalc_run_77_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_23_1 : PLift (rest 77 23 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_23_1 : rest 77 23 6 = true := vizMemCalc_run_77_23_1.down
theorem row_77_23 : Rows 77 23 24 := single (bind run_77_23_0 run_77_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_37 : PLift (many 78 37 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_78_37 : many 78 37 2 = true := vizMemCalc_run_78_37.down
theorem row_78_37 : Rows 78 37 39 := block run_78_37

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_0 : PLift (cut 80 6 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_6_0 : cut 80 6 0 1 = true := vizMemCalc_run_80_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_1 : PLift (cut 80 6 1 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_6_1 : cut 80 6 1 3 = true := vizMemCalc_run_80_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_2 : PLift (cut 80 6 4 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_6_2 : cut 80 6 4 6 = true := vizMemCalc_run_80_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_3 : PLift (cut 80 6 10 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_6_3 : cut 80 6 10 6 = true := vizMemCalc_run_80_6_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_4 : PLift (cut 80 6 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_6_4 : cut 80 6 16 1 = true := vizMemCalc_run_80_6_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_6_5 : PLift (rest 80 6 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_6_5 : rest 80 6 17 = true := vizMemCalc_run_80_6_5.down
theorem row_80_6 : Rows 80 6 7 := single (bind run_80_6_0 (bind run_80_6_1 (bind run_80_6_2 (bind run_80_6_3 (bind run_80_6_4 run_80_6_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_17_0 : PLift (rest 80 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_17_0 : rest 80 17 0 = true := vizMemCalc_run_80_17_0.down
theorem row_80_17 : Rows 80 17 18 := single run_80_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_65_0 : PLift (cut 81 65 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_65_0 : cut 81 65 0 2 = true := vizMemCalc_run_81_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_65_1 : PLift (cut 81 65 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_65_1 : cut 81 65 2 2 = true := vizMemCalc_run_81_65_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_65_2 : PLift (rest 81 65 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_65_2 : rest 81 65 4 = true := vizMemCalc_run_81_65_2.down
theorem row_81_65 : Rows 81 65 66 := single (bind run_81_65_0 (bind run_81_65_1 run_81_65_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_68_0 : PLift (cut 81 68 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_68_0 : cut 81 68 0 6 = true := vizMemCalc_run_81_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_68_1 : PLift (rest 81 68 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_68_1 : rest 81 68 6 = true := vizMemCalc_run_81_68_1.down
theorem row_81_68 : Rows 81 68 69 := single (bind run_81_68_0 run_81_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_21_0 : PLift (cut 82 21 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_21_0 : cut 82 21 0 14 = true := vizMemCalc_run_82_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_21_1 : PLift (rest 82 21 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_21_1 : rest 82 21 14 = true := vizMemCalc_run_82_21_1.down
theorem row_82_21 : Rows 82 21 22 := single (bind run_82_21_0 run_82_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_49_0 : PLift (cut 82 49 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_49_0 : cut 82 49 0 20 = true := vizMemCalc_run_82_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_49_1 : PLift (cut 82 49 20 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_49_1 : cut 82 49 20 7 = true := vizMemCalc_run_82_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_49_2 : PLift (cut 82 49 27 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_49_2 : cut 82 49 27 6 = true := vizMemCalc_run_82_49_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_49_3 : PLift (rest 82 49 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_49_3 : rest 82 49 33 = true := vizMemCalc_run_82_49_3.down
theorem row_82_49 : Rows 82 49 50 := single (bind run_82_49_0 (bind run_82_49_1 (bind run_82_49_2 run_82_49_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_56_0 : PLift (cut 84 56 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_56_0 : cut 84 56 0 29 = true := vizMemCalc_run_84_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_56_1 : PLift (rest 84 56 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_56_1 : rest 84 56 29 = true := vizMemCalc_run_84_56_1.down
theorem row_84_56 : Rows 84 56 57 := single (bind run_84_56_0 run_84_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_73_0 : PLift (cut 84 73 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_73_0 : cut 84 73 0 4 = true := vizMemCalc_run_84_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_73_1 : PLift (rest 84 73 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_73_1 : rest 84 73 4 = true := vizMemCalc_run_84_73_1.down
theorem row_84_73 : Rows 84 73 74 := single (bind run_84_73_0 run_84_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_25_0 : PLift (cut 85 25 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_25_0 : cut 85 25 0 8 = true := vizMemCalc_run_85_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_25_1 : PLift (rest 85 25 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_25_1 : rest 85 25 8 = true := vizMemCalc_run_85_25_1.down
theorem row_85_25 : Rows 85 25 26 := single (bind run_85_25_0 run_85_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_30_0 : PLift (rest 85 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_30_0 : rest 85 30 0 = true := vizMemCalc_run_85_30_0.down
theorem row_85_30 : Rows 85 30 31 := single run_85_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_7_0 : PLift (cut 87 7 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_7_0 : cut 87 7 0 3 = true := vizMemCalc_run_87_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_7_1 : PLift (cut 87 7 3 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_7_1 : cut 87 7 3 9 = true := vizMemCalc_run_87_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_7_2 : PLift (rest 87 7 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_7_2 : rest 87 7 12 = true := vizMemCalc_run_87_7_2.down
theorem row_87_7 : Rows 87 7 8 := single (bind run_87_7_0 (bind run_87_7_1 run_87_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_40_0 : PLift (rest 87 40 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_40_0 : rest 87 40 0 = true := vizMemCalc_run_87_40_0.down
theorem row_87_40 : Rows 87 40 41 := single run_87_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_72_0 : PLift (cut 87 72 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_72_0 : cut 87 72 0 8 = true := vizMemCalc_run_87_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_72_1 : PLift (rest 87 72 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_72_1 : rest 87 72 8 = true := vizMemCalc_run_87_72_1.down
theorem row_87_72 : Rows 87 72 73 := single (bind run_87_72_0 run_87_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_96_0 : PLift (rest 89 96 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_96_0 : rest 89 96 0 = true := vizMemCalc_run_89_96_0.down
theorem row_89_96 : Rows 89 96 97 := single run_89_96_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_3_0 : PLift (rest 90 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_3_0 : rest 90 3 0 = true := vizMemCalc_run_90_3_0.down
theorem row_90_3 : Rows 90 3 4 := single run_90_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_12_0 : PLift (cut 90 12 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_12_0 : cut 90 12 0 30 = true := vizMemCalc_run_90_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_12_1 : PLift (rest 90 12 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_12_1 : rest 90 12 30 = true := vizMemCalc_run_90_12_1.down
theorem row_90_12 : Rows 90 12 13 := single (bind run_90_12_0 run_90_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_7_0 : PLift (cut 98 7 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_7_0 : cut 98 7 0 25 = true := vizMemCalc_run_98_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_7_1 : PLift (rest 98 7 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_7_1 : rest 98 7 25 = true := vizMemCalc_run_98_7_1.down
theorem row_98_7 : Rows 98 7 8 := single (bind run_98_7_0 run_98_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_0 : PLift (cut 98 56 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_0 : cut 98 56 0 7 = true := vizMemCalc_run_98_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_1 : PLift (cut 98 56 7 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_1 : cut 98 56 7 10 = true := vizMemCalc_run_98_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_2 : PLift (cut 98 56 17 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_2 : cut 98 56 17 7 = true := vizMemCalc_run_98_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_3 : PLift (cut 98 56 24 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_3 : cut 98 56 24 6 = true := vizMemCalc_run_98_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_4 : PLift (cut 98 56 30 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_4 : cut 98 56 30 5 = true := vizMemCalc_run_98_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_5 : PLift (cut 98 56 35 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_56_5 : cut 98 56 35 2 = true := vizMemCalc_run_98_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_56_6 : PLift (rest 98 56 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_56_6 : rest 98 56 37 = true := vizMemCalc_run_98_56_6.down
theorem row_98_56 : Rows 98 56 57 := single (bind run_98_56_0 (bind run_98_56_1 (bind run_98_56_2 (bind run_98_56_3 (bind run_98_56_4 (bind run_98_56_5 run_98_56_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_83_0 : PLift (cut 101 83 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_83_0 : cut 101 83 0 13 = true := vizMemCalc_run_101_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_83_1 : PLift (rest 101 83 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_83_1 : rest 101 83 13 = true := vizMemCalc_run_101_83_1.down
theorem row_101_83 : Rows 101 83 84 := single (bind run_101_83_0 run_101_83_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_12_0 : PLift (rest 102 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_12_0 : rest 102 12 0 = true := vizMemCalc_run_102_12_0.down
theorem row_102_12 : Rows 102 12 13 := single run_102_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_82_0 : PLift (cut 102 82 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_82_0 : cut 102 82 0 16 = true := vizMemCalc_run_102_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_82_1 : PLift (rest 102 82 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_82_1 : rest 102 82 16 = true := vizMemCalc_run_102_82_1.down
theorem row_102_82 : Rows 102 82 83 := single (bind run_102_82_0 run_102_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_89_0 : PLift (cut 102 89 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_89_0 : cut 102 89 0 10 = true := vizMemCalc_run_102_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_89_1 : PLift (cut 102 89 10 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_89_1 : cut 102 89 10 7 = true := vizMemCalc_run_102_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_89_2 : PLift (cut 102 89 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_89_2 : cut 102 89 17 4 = true := vizMemCalc_run_102_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_89_3 : PLift (rest 102 89 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_89_3 : rest 102 89 21 = true := vizMemCalc_run_102_89_3.down
theorem row_102_89 : Rows 102 89 90 := single (bind run_102_89_0 (bind run_102_89_1 (bind run_102_89_2 run_102_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_27_0 : PLift (cut 103 27 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_27_0 : cut 103 27 0 9 = true := vizMemCalc_run_103_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_27_1 : PLift (cut 103 27 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_27_1 : cut 103 27 9 3 = true := vizMemCalc_run_103_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_27_2 : PLift (cut 103 27 12 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_27_2 : cut 103 27 12 7 = true := vizMemCalc_run_103_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_27_3 : PLift (cut 103 27 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_27_3 : cut 103 27 19 9 = true := vizMemCalc_run_103_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_27_4 : PLift (rest 103 27 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_27_4 : rest 103 27 28 = true := vizMemCalc_run_103_27_4.down
theorem row_103_27 : Rows 103 27 28 := single (bind run_103_27_0 (bind run_103_27_1 (bind run_103_27_2 (bind run_103_27_3 run_103_27_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_41_0 : PLift (cut 105 41 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_41_0 : cut 105 41 0 25 = true := vizMemCalc_run_105_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_41_1 : PLift (rest 105 41 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_41_1 : rest 105 41 25 = true := vizMemCalc_run_105_41_1.down
theorem row_105_41 : Rows 105 41 42 := single (bind run_105_41_0 run_105_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_42_0 : PLift (cut 105 42 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_42_0 : cut 105 42 0 13 = true := vizMemCalc_run_105_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_42_1 : PLift (cut 105 42 13 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_42_1 : cut 105 42 13 16 = true := vizMemCalc_run_105_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_42_2 : PLift (rest 105 42 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_42_2 : rest 105 42 29 = true := vizMemCalc_run_105_42_2.down
theorem row_105_42 : Rows 105 42 43 := single (bind run_105_42_0 (bind run_105_42_1 run_105_42_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_44_0 : PLift (cut 105 44 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_44_0 : cut 105 44 0 10 = true := vizMemCalc_run_105_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_44_1 : PLift (cut 105 44 10 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_44_1 : cut 105 44 10 13 = true := vizMemCalc_run_105_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_44_2 : PLift (rest 105 44 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_44_2 : rest 105 44 23 = true := vizMemCalc_run_105_44_2.down
theorem row_105_44 : Rows 105 44 45 := single (bind run_105_44_0 (bind run_105_44_1 run_105_44_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_9_0 : PLift (rest 107 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_107_9_0 : rest 107 9 0 = true := vizMemCalc_run_107_9_0.down
theorem row_107_9 : Rows 107 9 10 := single run_107_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_32_0 : PLift (cut 118 32 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_32_0 : cut 118 32 0 19 = true := vizMemCalc_run_118_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_32_1 : PLift (cut 118 32 19 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_32_1 : cut 118 32 19 19 = true := vizMemCalc_run_118_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_32_2 : PLift (rest 118 32 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_32_2 : rest 118 32 38 = true := vizMemCalc_run_118_32_2.down
theorem row_118_32 : Rows 118 32 33 := single (bind run_118_32_0 (bind run_118_32_1 run_118_32_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_70_0 : PLift (cut 118 70 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_70_0 : cut 118 70 0 13 = true := vizMemCalc_run_118_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_70_1 : PLift (rest 118 70 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_70_1 : rest 118 70 13 = true := vizMemCalc_run_118_70_1.down
theorem row_118_70 : Rows 118 70 71 := single (bind run_118_70_0 run_118_70_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_78_0 : PLift (cut 118 78 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_78_0 : cut 118 78 0 18 = true := vizMemCalc_run_118_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_78_1 : PLift (rest 118 78 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_78_1 : rest 118 78 18 = true := vizMemCalc_run_118_78_1.down
theorem row_118_78 : Rows 118 78 79 := single (bind run_118_78_0 run_118_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_12 : PLift (many 122 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_12 : many 122 12 2 = true := vizMemCalc_run_122_12.down
theorem row_122_12 : Rows 122 12 14 := block run_122_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_55_0 : PLift (cut 122 55 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_55_0 : cut 122 55 0 12 = true := vizMemCalc_run_122_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_55_1 : PLift (cut 122 55 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_55_1 : cut 122 55 12 5 = true := vizMemCalc_run_122_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_55_2 : PLift (cut 122 55 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_55_2 : cut 122 55 17 9 = true := vizMemCalc_run_122_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_55_3 : PLift (rest 122 55 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_55_3 : rest 122 55 26 = true := vizMemCalc_run_122_55_3.down
theorem row_122_55 : Rows 122 55 56 := single (bind run_122_55_0 (bind run_122_55_1 (bind run_122_55_2 run_122_55_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_12_0 : PLift (cut 123 12 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_12_0 : cut 123 12 0 3 = true := vizMemCalc_run_123_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_12_1 : PLift (rest 123 12 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_12_1 : rest 123 12 3 = true := vizMemCalc_run_123_12_1.down
theorem row_123_12 : Rows 123 12 13 := single (bind run_123_12_0 run_123_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_0 : PLift (cut 125 60 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_60_0 : cut 125 60 0 3 = true := vizMemCalc_run_125_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_1 : PLift (cut 125 60 3 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_60_1 : cut 125 60 3 8 = true := vizMemCalc_run_125_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_2 : PLift (cut 125 60 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_60_2 : cut 125 60 11 4 = true := vizMemCalc_run_125_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_3 : PLift (cut 125 60 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_60_3 : cut 125 60 15 6 = true := vizMemCalc_run_125_60_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_4 : PLift (cut 125 60 21 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_60_4 : cut 125 60 21 12 = true := vizMemCalc_run_125_60_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_60_5 : PLift (rest 125 60 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_60_5 : rest 125 60 33 = true := vizMemCalc_run_125_60_5.down
theorem row_125_60 : Rows 125 60 61 := single (bind run_125_60_0 (bind run_125_60_1 (bind run_125_60_2 (bind run_125_60_3 (bind run_125_60_4 run_125_60_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_6_0 : PLift (rest 126 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_6_0 : rest 126 6 0 = true := vizMemCalc_run_126_6_0.down
theorem row_126_6 : Rows 126 6 7 := single run_126_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_14_0 : PLift (rest 126 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_14_0 : rest 126 14 0 = true := vizMemCalc_run_126_14_0.down
theorem row_126_14 : Rows 126 14 15 := single run_126_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_22_0 : PLift (cut 127 22 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_22_0 : cut 127 22 0 11 = true := vizMemCalc_run_127_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_22_1 : PLift (cut 127 22 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_22_1 : cut 127 22 11 11 = true := vizMemCalc_run_127_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_22_2 : PLift (rest 127 22 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_22_2 : rest 127 22 22 = true := vizMemCalc_run_127_22_2.down
theorem row_127_22 : Rows 127 22 23 := single (bind run_127_22_0 (bind run_127_22_1 run_127_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_16 : PLift (many 128 16 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_16 : many 128 16 2 = true := vizMemCalc_run_128_16.down
theorem row_128_16 : Rows 128 16 18 := block run_128_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_117_0 : PLift (cut 129 117 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_117_0 : cut 129 117 0 10 = true := vizMemCalc_run_129_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_117_1 : PLift (rest 129 117 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_117_1 : rest 129 117 10 = true := vizMemCalc_run_129_117_1.down
theorem row_129_117 : Rows 129 117 118 := single (bind run_129_117_0 run_129_117_1)


end KTen.SupportBatch
