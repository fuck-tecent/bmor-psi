import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_3_0 : PLift (rest 11 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_11_3_0 : rest 11 3 0 = true := vizMemCalc_run_11_3_0.down
theorem row_11_3 : Rows 11 3 4 := single run_11_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_5 : PLift (many 11 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_11_5 : many 11 5 2 = true := vizMemCalc_run_11_5.down
theorem row_11_5 : Rows 11 5 7 := block run_11_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_12_3 : PLift (many 12 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_12_3 : many 12 3 2 = true := vizMemCalc_run_12_3.down
theorem row_12_3 : Rows 12 3 5 := block run_12_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_18_0 : PLift (cut 17 18 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_17_18_0 : cut 17 18 0 5 = true := vizMemCalc_run_17_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_18_1 : PLift (cut 17 18 5 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_17_18_1 : cut 17 18 5 5 = true := vizMemCalc_run_17_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_17_18_2 : PLift (rest 17 18 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_17_18_2 : rest 17 18 10 = true := vizMemCalc_run_17_18_2.down
theorem row_17_18 : Rows 17 18 19 := single (bind run_17_18_0 (bind run_17_18_1 run_17_18_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_15 : PLift (many 19 15 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_15 : many 19 15 5 = true := vizMemCalc_run_19_15.down
theorem row_19_15 : Rows 19 15 20 := block run_19_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_20_19 : PLift (many 20 19 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_20_19 : many 20 19 3 = true := vizMemCalc_run_20_19.down
theorem row_20_19 : Rows 20 19 22 := block run_20_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_2_0 : PLift (rest 25 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_2_0 : rest 25 2 0 = true := vizMemCalc_run_25_2_0.down
theorem row_25_2 : Rows 25 2 3 := single run_25_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_22 : PLift (many 25 22 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_22 : many 25 22 4 = true := vizMemCalc_run_25_22.down
theorem row_25_22 : Rows 25 22 26 := block run_25_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_41_0 : PLift (many 41 0 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_41_0 : many 41 0 6 = true := vizMemCalc_run_41_0.down
theorem row_41_0 : Rows 41 0 6 := block run_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_0_0 : PLift (rest 43 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_43_0_0 : rest 43 0 0 = true := vizMemCalc_run_43_0_0.down
theorem row_43_0 : Rows 43 0 1 := single run_43_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_1 : PLift (many 43 1 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_43_1 : many 43 1 7 = true := vizMemCalc_run_43_1.down
theorem row_43_1 : Rows 43 1 8 := block run_43_1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_15_0 : PLift (rest 48 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_15_0 : rest 48 15 0 = true := vizMemCalc_run_48_15_0.down
theorem row_48_15 : Rows 48 15 16 := single run_48_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_0 : PLift (cut 51 80 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_0 : cut 51 80 0 4 = true := vizMemCalc_run_51_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_1 : PLift (cut 51 80 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_1 : cut 51 80 4 4 = true := vizMemCalc_run_51_80_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_2 : PLift (cut 51 80 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_2 : cut 51 80 8 2 = true := vizMemCalc_run_51_80_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_3 : PLift (cut 51 80 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_3 : cut 51 80 10 3 = true := vizMemCalc_run_51_80_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_4 : PLift (cut 51 80 13 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_4 : cut 51 80 13 2 = true := vizMemCalc_run_51_80_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_5 : PLift (cut 51 80 15 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_80_5 : cut 51 80 15 3 = true := vizMemCalc_run_51_80_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_80_6 : PLift (rest 51 80 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_80_6 : rest 51 80 18 = true := vizMemCalc_run_51_80_6.down
theorem row_51_80 : Rows 51 80 81 := single (bind run_51_80_0 (bind run_51_80_1 (bind run_51_80_2 (bind run_51_80_3 (bind run_51_80_4 (bind run_51_80_5 run_51_80_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_71 : PLift (many 54 71 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_71 : many 54 71 2 = true := vizMemCalc_run_54_71.down
theorem row_54_71 : Rows 54 71 73 := block run_54_71

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_70_0 : PLift (rest 55 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_70_0 : rest 55 70 0 = true := vizMemCalc_run_55_70_0.down
theorem row_55_70 : Rows 55 70 71 := single run_55_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_57_0 : PLift (many 57 0 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_57_0 : many 57 0 4 = true := vizMemCalc_run_57_0.down
theorem row_57_0 : Rows 57 0 4 := block run_57_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_24_0 : PLift (cut 59 24 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_24_0 : cut 59 24 0 17 = true := vizMemCalc_run_59_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_24_1 : PLift (cut 59 24 17 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_24_1 : cut 59 24 17 16 = true := vizMemCalc_run_59_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_24_2 : PLift (rest 59 24 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_24_2 : rest 59 24 33 = true := vizMemCalc_run_59_24_2.down
theorem row_59_24 : Rows 59 24 25 := single (bind run_59_24_0 (bind run_59_24_1 run_59_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_56_0 : PLift (cut 59 56 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_56_0 : cut 59 56 0 26 = true := vizMemCalc_run_59_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_56_1 : PLift (cut 59 56 26 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_56_1 : cut 59 56 26 12 = true := vizMemCalc_run_59_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_56_2 : PLift (rest 59 56 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_56_2 : rest 59 56 38 = true := vizMemCalc_run_59_56_2.down
theorem row_59_56 : Rows 59 56 57 := single (bind run_59_56_0 (bind run_59_56_1 run_59_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_21_0 : PLift (rest 67 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_21_0 : rest 67 21 0 = true := vizMemCalc_run_67_21_0.down
theorem row_67_21 : Rows 67 21 22 := single run_67_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_24_0 : PLift (rest 69 24 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_24_0 : rest 69 24 0 = true := vizMemCalc_run_69_24_0.down
theorem row_69_24 : Rows 69 24 25 := single run_69_24_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_50_0 : PLift (cut 69 50 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_50_0 : cut 69 50 0 15 = true := vizMemCalc_run_69_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_50_1 : PLift (cut 69 50 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_50_1 : cut 69 50 15 9 = true := vizMemCalc_run_69_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_50_2 : PLift (rest 69 50 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_50_2 : rest 69 50 24 = true := vizMemCalc_run_69_50_2.down
theorem row_69_50 : Rows 69 50 51 := single (bind run_69_50_0 (bind run_69_50_1 run_69_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_19_0 : PLift (rest 70 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_19_0 : rest 70 19 0 = true := vizMemCalc_run_70_19_0.down
theorem row_70_19 : Rows 70 19 20 := single run_70_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_23_0 : PLift (cut 71 23 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_23_0 : cut 71 23 0 19 = true := vizMemCalc_run_71_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_23_1 : PLift (cut 71 23 19 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_23_1 : cut 71 23 19 3 = true := vizMemCalc_run_71_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_23_2 : PLift (cut 71 23 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_23_2 : cut 71 23 22 5 = true := vizMemCalc_run_71_23_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_23_3 : PLift (rest 71 23 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_23_3 : rest 71 23 27 = true := vizMemCalc_run_71_23_3.down
theorem row_71_23 : Rows 71 23 24 := single (bind run_71_23_0 (bind run_71_23_1 (bind run_71_23_2 run_71_23_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_0 : PLift (cut 71 44 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_0 : cut 71 44 0 3 = true := vizMemCalc_run_71_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_1 : PLift (cut 71 44 3 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_1 : cut 71 44 3 6 = true := vizMemCalc_run_71_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_2 : PLift (cut 71 44 9 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_2 : cut 71 44 9 6 = true := vizMemCalc_run_71_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_3 : PLift (cut 71 44 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_3 : cut 71 44 15 2 = true := vizMemCalc_run_71_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_4 : PLift (cut 71 44 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_4 : cut 71 44 17 6 = true := vizMemCalc_run_71_44_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_5 : PLift (cut 71 44 23 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_44_5 : cut 71 44 23 6 = true := vizMemCalc_run_71_44_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_44_6 : PLift (rest 71 44 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_44_6 : rest 71 44 29 = true := vizMemCalc_run_71_44_6.down
theorem row_71_44 : Rows 71 44 45 := single (bind run_71_44_0 (bind run_71_44_1 (bind run_71_44_2 (bind run_71_44_3 (bind run_71_44_4 (bind run_71_44_5 run_71_44_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_25_0 : PLift (cut 73 25 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_25_0 : cut 73 25 0 18 = true := vizMemCalc_run_73_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_25_1 : PLift (cut 73 25 18 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_25_1 : cut 73 25 18 7 = true := vizMemCalc_run_73_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_25_2 : PLift (rest 73 25 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_25_2 : rest 73 25 25 = true := vizMemCalc_run_73_25_2.down
theorem row_73_25 : Rows 73 25 26 := single (bind run_73_25_0 (bind run_73_25_1 run_73_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_0 : PLift (cut 73 90 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_90_0 : cut 73 90 0 10 = true := vizMemCalc_run_73_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_1 : PLift (cut 73 90 10 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_90_1 : cut 73 90 10 2 = true := vizMemCalc_run_73_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_2 : PLift (cut 73 90 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_90_2 : cut 73 90 12 5 = true := vizMemCalc_run_73_90_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_3 : PLift (cut 73 90 17 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_90_3 : cut 73 90 17 6 = true := vizMemCalc_run_73_90_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_4 : PLift (cut 73 90 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_90_4 : cut 73 90 23 4 = true := vizMemCalc_run_73_90_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_90_5 : PLift (rest 73 90 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_90_5 : rest 73 90 27 = true := vizMemCalc_run_73_90_5.down
theorem row_73_90 : Rows 73 90 91 := single (bind run_73_90_0 (bind run_73_90_1 (bind run_73_90_2 (bind run_73_90_3 (bind run_73_90_4 run_73_90_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_47_0 : PLift (cut 74 47 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_47_0 : cut 74 47 0 14 = true := vizMemCalc_run_74_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_47_1 : PLift (cut 74 47 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_47_1 : cut 74 47 14 11 = true := vizMemCalc_run_74_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_47_2 : PLift (cut 74 47 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_47_2 : cut 74 47 25 18 = true := vizMemCalc_run_74_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_47_3 : PLift (rest 74 47 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_47_3 : rest 74 47 43 = true := vizMemCalc_run_74_47_3.down
theorem row_74_47 : Rows 74 47 48 := single (bind run_74_47_0 (bind run_74_47_1 (bind run_74_47_2 run_74_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_93_0 : PLift (cut 74 93 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_93_0 : cut 74 93 0 12 = true := vizMemCalc_run_74_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_93_1 : PLift (cut 74 93 12 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_93_1 : cut 74 93 12 16 = true := vizMemCalc_run_74_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_93_2 : PLift (rest 74 93 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_93_2 : rest 74 93 28 = true := vizMemCalc_run_74_93_2.down
theorem row_74_93 : Rows 74 93 94 := single (bind run_74_93_0 (bind run_74_93_1 run_74_93_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_20_0 : PLift (rest 76 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_20_0 : rest 76 20 0 = true := vizMemCalc_run_76_20_0.down
theorem row_76_20 : Rows 76 20 21 := single run_76_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_21_0 : PLift (cut 76 21 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_21_0 : cut 76 21 0 16 = true := vizMemCalc_run_76_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_21_1 : PLift (cut 76 21 16 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_21_1 : cut 76 21 16 16 = true := vizMemCalc_run_76_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_21_2 : PLift (cut 76 21 32 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_21_2 : cut 76 21 32 3 = true := vizMemCalc_run_76_21_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_21_3 : PLift (rest 76 21 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_21_3 : rest 76 21 35 = true := vizMemCalc_run_76_21_3.down
theorem row_76_21 : Rows 76 21 22 := single (bind run_76_21_0 (bind run_76_21_1 (bind run_76_21_2 run_76_21_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_55_0 : PLift (cut 76 55 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_55_0 : cut 76 55 0 19 = true := vizMemCalc_run_76_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_55_1 : PLift (cut 76 55 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_55_1 : cut 76 55 19 7 = true := vizMemCalc_run_76_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_55_2 : PLift (cut 76 55 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_55_2 : cut 76 55 26 10 = true := vizMemCalc_run_76_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_55_3 : PLift (cut 76 55 36 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_55_3 : cut 76 55 36 14 = true := vizMemCalc_run_76_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_55_4 : PLift (rest 76 55 50 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_55_4 : rest 76 55 50 = true := vizMemCalc_run_76_55_4.down
theorem row_76_55 : Rows 76 55 56 := single (bind run_76_55_0 (bind run_76_55_1 (bind run_76_55_2 (bind run_76_55_3 run_76_55_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_76_0 : PLift (cut 76 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_76_0 : cut 76 76 0 9 = true := vizMemCalc_run_76_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_76_1 : PLift (cut 76 76 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_76_1 : cut 76 76 9 8 = true := vizMemCalc_run_76_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_76_2 : PLift (cut 76 76 17 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_76_2 : cut 76 76 17 10 = true := vizMemCalc_run_76_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_76_3 : PLift (rest 76 76 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_76_3 : rest 76 76 27 = true := vizMemCalc_run_76_76_3.down
theorem row_76_76 : Rows 76 76 77 := single (bind run_76_76_0 (bind run_76_76_1 (bind run_76_76_2 run_76_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_126_0 : PLift (cut 76 126 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_126_0 : cut 76 126 0 12 = true := vizMemCalc_run_76_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_126_1 : PLift (rest 76 126 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_126_1 : rest 76 126 12 = true := vizMemCalc_run_76_126_1.down
theorem row_76_126 : Rows 76 126 127 := single (bind run_76_126_0 run_76_126_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_7_0 : PLift (cut 79 7 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_7_0 : cut 79 7 0 6 = true := vizMemCalc_run_79_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_7_1 : PLift (cut 79 7 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_7_1 : cut 79 7 6 1 = true := vizMemCalc_run_79_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_7_2 : PLift (cut 79 7 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_7_2 : cut 79 7 7 1 = true := vizMemCalc_run_79_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_7_3 : PLift (rest 79 7 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_7_3 : rest 79 7 8 = true := vizMemCalc_run_79_7_3.down
theorem row_79_7 : Rows 79 7 8 := single (bind run_79_7_0 (bind run_79_7_1 (bind run_79_7_2 run_79_7_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_30_0 : PLift (rest 79 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_30_0 : rest 79 30 0 = true := vizMemCalc_run_79_30_0.down
theorem row_79_30 : Rows 79 30 31 := single run_79_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_41_0 : PLift (cut 79 41 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_41_0 : cut 79 41 0 22 = true := vizMemCalc_run_79_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_41_1 : PLift (rest 79 41 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_41_1 : rest 79 41 22 = true := vizMemCalc_run_79_41_1.down
theorem row_79_41 : Rows 79 41 42 := single (bind run_79_41_0 run_79_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_43_0 : PLift (cut 79 43 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_79_43_0 : cut 79 43 0 20 = true := vizMemCalc_run_79_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_43_1 : PLift (rest 79 43 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_79_43_1 : rest 79 43 20 = true := vizMemCalc_run_79_43_1.down
theorem row_79_43 : Rows 79 43 44 := single (bind run_79_43_0 run_79_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_62_0 : PLift (cut 81 62 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_62_0 : cut 81 62 0 6 = true := vizMemCalc_run_81_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_62_1 : PLift (rest 81 62 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_62_1 : rest 81 62 6 = true := vizMemCalc_run_81_62_1.down
theorem row_81_62 : Rows 81 62 63 := single (bind run_81_62_0 run_81_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_26_0 : PLift (cut 84 26 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_26_0 : cut 84 26 0 22 = true := vizMemCalc_run_84_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_26_1 : PLift (rest 84 26 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_26_1 : rest 84 26 22 = true := vizMemCalc_run_84_26_1.down
theorem row_84_26 : Rows 84 26 27 := single (bind run_84_26_0 run_84_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_53_0 : PLift (cut 84 53 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_53_0 : cut 84 53 0 32 = true := vizMemCalc_run_84_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_53_1 : PLift (rest 84 53 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_53_1 : rest 84 53 32 = true := vizMemCalc_run_84_53_1.down
theorem row_84_53 : Rows 84 53 54 := single (bind run_84_53_0 run_84_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_1_0 : PLift (cut 85 1 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_1_0 : cut 85 1 0 5 = true := vizMemCalc_run_85_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_1_1 : PLift (cut 85 1 5 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_1_1 : cut 85 1 5 1 = true := vizMemCalc_run_85_1_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_1_2 : PLift (rest 85 1 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_1_2 : rest 85 1 6 = true := vizMemCalc_run_85_1_2.down
theorem row_85_1 : Rows 85 1 2 := single (bind run_85_1_0 (bind run_85_1_1 run_85_1_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_41_0 : PLift (cut 85 41 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_85_41_0 : cut 85 41 0 5 = true := vizMemCalc_run_85_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_41_1 : PLift (rest 85 41 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_41_1 : rest 85 41 5 = true := vizMemCalc_run_85_41_1.down
theorem row_85_41 : Rows 85 41 42 := single (bind run_85_41_0 run_85_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_55_0 : PLift (cut 86 55 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_55_0 : cut 86 55 0 10 = true := vizMemCalc_run_86_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_55_1 : PLift (rest 86 55 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_55_1 : rest 86 55 10 = true := vizMemCalc_run_86_55_1.down
theorem row_86_55 : Rows 86 55 56 := single (bind run_86_55_0 run_86_55_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_85_0 : PLift (rest 87 85 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_85_0 : rest 87 85 0 = true := vizMemCalc_run_87_85_0.down
theorem row_87_85 : Rows 87 85 86 := single run_87_85_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_16_0 : PLift (cut 88 16 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_16_0 : cut 88 16 0 9 = true := vizMemCalc_run_88_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_16_1 : PLift (cut 88 16 9 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_16_1 : cut 88 16 9 7 = true := vizMemCalc_run_88_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_16_2 : PLift (cut 88 16 16 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_16_2 : cut 88 16 16 18 = true := vizMemCalc_run_88_16_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_16_3 : PLift (rest 88 16 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_16_3 : rest 88 16 34 = true := vizMemCalc_run_88_16_3.down
theorem row_88_16 : Rows 88 16 17 := single (bind run_88_16_0 (bind run_88_16_1 (bind run_88_16_2 run_88_16_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_84_0 : PLift (cut 88 84 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_84_0 : cut 88 84 0 10 = true := vizMemCalc_run_88_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_84_1 : PLift (cut 88 84 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_84_1 : cut 88 84 10 10 = true := vizMemCalc_run_88_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_84_2 : PLift (rest 88 84 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_84_2 : rest 88 84 20 = true := vizMemCalc_run_88_84_2.down
theorem row_88_84 : Rows 88 84 85 := single (bind run_88_84_0 (bind run_88_84_1 run_88_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_91_0 : PLift (cut 88 91 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_91_0 : cut 88 91 0 10 = true := vizMemCalc_run_88_91_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_91_1 : PLift (cut 88 91 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_91_1 : cut 88 91 10 10 = true := vizMemCalc_run_88_91_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_91_2 : PLift (rest 88 91 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_91_2 : rest 88 91 20 = true := vizMemCalc_run_88_91_2.down
theorem row_88_91 : Rows 88 91 92 := single (bind run_88_91_0 (bind run_88_91_1 run_88_91_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_23_0 : PLift (cut 89 23 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_23_0 : cut 89 23 0 12 = true := vizMemCalc_run_89_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_23_1 : PLift (cut 89 23 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_23_1 : cut 89 23 12 10 = true := vizMemCalc_run_89_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_23_2 : PLift (rest 89 23 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_23_2 : rest 89 23 22 = true := vizMemCalc_run_89_23_2.down
theorem row_89_23 : Rows 89 23 24 := single (bind run_89_23_0 (bind run_89_23_1 run_89_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_1_0 : PLift (cut 90 1 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_1_0 : cut 90 1 0 23 = true := vizMemCalc_run_90_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_1_1 : PLift (rest 90 1 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_1_1 : rest 90 1 23 = true := vizMemCalc_run_90_1_1.down
theorem row_90_1 : Rows 90 1 2 := single (bind run_90_1_0 run_90_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_31_0 : PLift (cut 90 31 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_31_0 : cut 90 31 0 27 = true := vizMemCalc_run_90_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_31_1 : PLift (rest 90 31 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_31_1 : rest 90 31 27 = true := vizMemCalc_run_90_31_1.down
theorem row_90_31 : Rows 90 31 32 := single (bind run_90_31_0 run_90_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_42_0 : PLift (cut 90 42 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_42_0 : cut 90 42 0 21 = true := vizMemCalc_run_90_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_42_1 : PLift (cut 90 42 21 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_42_1 : cut 90 42 21 8 = true := vizMemCalc_run_90_42_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_42_2 : PLift (cut 90 42 29 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_42_2 : cut 90 42 29 7 = true := vizMemCalc_run_90_42_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_42_3 : PLift (cut 90 42 36 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_42_3 : cut 90 42 36 1 = true := vizMemCalc_run_90_42_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_42_4 : PLift (rest 90 42 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_42_4 : rest 90 42 37 = true := vizMemCalc_run_90_42_4.down
theorem row_90_42 : Rows 90 42 43 := single (bind run_90_42_0 (bind run_90_42_1 (bind run_90_42_2 (bind run_90_42_3 run_90_42_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_127_0 : PLift (cut 90 127 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_127_0 : cut 90 127 0 8 = true := vizMemCalc_run_90_127_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_127_1 : PLift (rest 90 127 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_127_1 : rest 90 127 8 = true := vizMemCalc_run_90_127_1.down
theorem row_90_127 : Rows 90 127 128 := single (bind run_90_127_0 run_90_127_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_2_0 : PLift (cut 93 2 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_93_2_0 : cut 93 2 0 4 = true := vizMemCalc_run_93_2_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_93_2_1 : PLift (rest 93 2 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_93_2_1 : rest 93 2 4 = true := vizMemCalc_run_93_2_1.down
theorem row_93_2 : Rows 93 2 3 := single (bind run_93_2_0 run_93_2_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_66_0 : PLift (cut 98 66 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_66_0 : cut 98 66 0 11 = true := vizMemCalc_run_98_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_66_1 : PLift (rest 98 66 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_66_1 : rest 98 66 11 = true := vizMemCalc_run_98_66_1.down
theorem row_98_66 : Rows 98 66 67 := single (bind run_98_66_0 run_98_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_79_0 : PLift (cut 98 79 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_79_0 : cut 98 79 0 17 = true := vizMemCalc_run_98_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_79_1 : PLift (rest 98 79 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_79_1 : rest 98 79 17 = true := vizMemCalc_run_98_79_1.down
theorem row_98_79 : Rows 98 79 80 := single (bind run_98_79_0 run_98_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_92_0 : PLift (cut 98 92 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_92_0 : cut 98 92 0 15 = true := vizMemCalc_run_98_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_92_1 : PLift (cut 98 92 15 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_92_1 : cut 98 92 15 5 = true := vizMemCalc_run_98_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_92_2 : PLift (rest 98 92 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_92_2 : rest 98 92 20 = true := vizMemCalc_run_98_92_2.down
theorem row_98_92 : Rows 98 92 93 := single (bind run_98_92_0 (bind run_98_92_1 run_98_92_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_52_0 : PLift (cut 101 52 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_52_0 : cut 101 52 0 31 = true := vizMemCalc_run_101_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_52_1 : PLift (rest 101 52 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_52_1 : rest 101 52 31 = true := vizMemCalc_run_101_52_1.down
theorem row_101_52 : Rows 101 52 53 := single (bind run_101_52_0 run_101_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_13_0 : PLift (rest 102 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_13_0 : rest 102 13 0 = true := vizMemCalc_run_102_13_0.down
theorem row_102_13 : Rows 102 13 14 := single run_102_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_17_0 : PLift (cut 103 17 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_17_0 : cut 103 17 0 4 = true := vizMemCalc_run_103_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_17_1 : PLift (cut 103 17 4 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_17_1 : cut 103 17 4 9 = true := vizMemCalc_run_103_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_17_2 : PLift (rest 103 17 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_17_2 : rest 103 17 13 = true := vizMemCalc_run_103_17_2.down
theorem row_103_17 : Rows 103 17 18 := single (bind run_103_17_0 (bind run_103_17_1 run_103_17_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_50_0 : PLift (cut 103 50 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_50_0 : cut 103 50 0 9 = true := vizMemCalc_run_103_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_50_1 : PLift (cut 103 50 9 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_50_1 : cut 103 50 9 3 = true := vizMemCalc_run_103_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_50_2 : PLift (cut 103 50 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_50_2 : cut 103 50 12 9 = true := vizMemCalc_run_103_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_50_3 : PLift (rest 103 50 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_50_3 : rest 103 50 21 = true := vizMemCalc_run_103_50_3.down
theorem row_103_50 : Rows 103 50 51 := single (bind run_103_50_0 (bind run_103_50_1 (bind run_103_50_2 run_103_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_86 : PLift (many 103 86 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_86 : many 103 86 7 = true := vizMemCalc_run_103_86.down
theorem row_103_86 : Rows 103 86 93 := block run_103_86

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_15_0 : PLift (rest 104 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_15_0 : rest 104 15 0 = true := vizMemCalc_run_104_15_0.down
theorem row_104_15 : Rows 104 15 16 := single run_104_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_0 : PLift (cut 105 25 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_25_0 : cut 105 25 0 9 = true := vizMemCalc_run_105_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_1 : PLift (cut 105 25 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_25_1 : cut 105 25 9 5 = true := vizMemCalc_run_105_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_2 : PLift (cut 105 25 14 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_25_2 : cut 105 25 14 13 = true := vizMemCalc_run_105_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_3 : PLift (cut 105 25 27 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_25_3 : cut 105 25 27 8 = true := vizMemCalc_run_105_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_4 : PLift (cut 105 25 35 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_25_4 : cut 105 25 35 6 = true := vizMemCalc_run_105_25_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_25_5 : PLift (rest 105 25 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_25_5 : rest 105 25 41 = true := vizMemCalc_run_105_25_5.down
theorem row_105_25 : Rows 105 25 26 := single (bind run_105_25_0 (bind run_105_25_1 (bind run_105_25_2 (bind run_105_25_3 (bind run_105_25_4 run_105_25_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_48_0 : PLift (cut 105 48 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_48_0 : cut 105 48 0 22 = true := vizMemCalc_run_105_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_48_1 : PLift (rest 105 48 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_48_1 : rest 105 48 22 = true := vizMemCalc_run_105_48_1.down
theorem row_105_48 : Rows 105 48 49 := single (bind run_105_48_0 run_105_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_100_0 : PLift (cut 105 100 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_100_0 : cut 105 100 0 7 = true := vizMemCalc_run_105_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_100_1 : PLift (rest 105 100 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_100_1 : rest 105 100 7 = true := vizMemCalc_run_105_100_1.down
theorem row_105_100 : Rows 105 100 101 := single (bind run_105_100_0 run_105_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_107_49 : PLift (many 107 49 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_107_49 : many 107 49 5 = true := vizMemCalc_run_107_49.down
theorem row_107_49 : Rows 107 49 54 := block run_107_49

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_103_0 : PLift (rest 118 103 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_103_0 : rest 118 103 0 = true := vizMemCalc_run_118_103_0.down
theorem row_118_103 : Rows 118 103 104 := single run_118_103_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_8_0 : PLift (rest 120 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_120_8_0 : rest 120 8 0 = true := vizMemCalc_run_120_8_0.down
theorem row_120_8 : Rows 120 8 9 := single run_120_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_3_0 : PLift (rest 122 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_3_0 : rest 122 3 0 = true := vizMemCalc_run_122_3_0.down
theorem row_122_3 : Rows 122 3 4 := single run_122_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_76_0 : PLift (cut 122 76 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_76_0 : cut 122 76 0 10 = true := vizMemCalc_run_122_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_76_1 : PLift (rest 122 76 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_76_1 : rest 122 76 10 = true := vizMemCalc_run_122_76_1.down
theorem row_122_76 : Rows 122 76 77 := single (bind run_122_76_0 run_122_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_86_0 : PLift (rest 122 86 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_86_0 : rest 122 86 0 = true := vizMemCalc_run_122_86_0.down
theorem row_122_86 : Rows 122 86 87 := single run_122_86_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_2_0 : PLift (rest 123 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_2_0 : rest 123 2 0 = true := vizMemCalc_run_123_2_0.down
theorem row_123_2 : Rows 123 2 3 := single run_123_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_40_0 : PLift (cut 123 40 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_40_0 : cut 123 40 0 6 = true := vizMemCalc_run_123_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_40_1 : PLift (rest 123 40 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_40_1 : rest 123 40 6 = true := vizMemCalc_run_123_40_1.down
theorem row_123_40 : Rows 123 40 41 := single (bind run_123_40_0 run_123_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_3_0 : PLift (rest 125 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_3_0 : rest 125 3 0 = true := vizMemCalc_run_125_3_0.down
theorem row_125_3 : Rows 125 3 4 := single run_125_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_62 : PLift (many 126 62 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_62 : many 126 62 5 = true := vizMemCalc_run_126_62.down
theorem row_126_62 : Rows 126 62 67 := block run_126_62

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_81_0 : PLift (cut 127 81 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_81_0 : cut 127 81 0 16 = true := vizMemCalc_run_127_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_81_1 : PLift (rest 127 81 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_81_1 : rest 127 81 16 = true := vizMemCalc_run_127_81_1.down
theorem row_127_81 : Rows 127 81 82 := single (bind run_127_81_0 run_127_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_21_0 : PLift (cut 129 21 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_21_0 : cut 129 21 0 38 = true := vizMemCalc_run_129_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_21_1 : PLift (rest 129 21 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_21_1 : rest 129 21 38 = true := vizMemCalc_run_129_21_1.down
theorem row_129_21 : Rows 129 21 22 := single (bind run_129_21_0 run_129_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_123_0 : PLift (cut 129 123 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_123_0 : cut 129 123 0 11 = true := vizMemCalc_run_129_123_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_123_1 : PLift (rest 129 123 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_123_1 : rest 129 123 11 = true := vizMemCalc_run_129_123_1.down
theorem row_129_123 : Rows 129 123 124 := single (bind run_129_123_0 run_129_123_1)


end KTen.SupportBatch
