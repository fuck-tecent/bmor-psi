import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_31_0 : PLift (cut 23 31 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_23_31_0 : cut 23 31 0 9 = true := vizMemCalc_run_23_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_31_1 : PLift (rest 23 31 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_23_31_1 : rest 23 31 9 = true := vizMemCalc_run_23_31_1.down
theorem row_23_31 : Rows 23 31 32 := single (bind run_23_31_0 run_23_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_3 : PLift (many 25 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_3 : many 25 3 2 = true := vizMemCalc_run_25_3.down
theorem row_25_3 : Rows 25 3 5 := block run_25_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_4 : PLift (many 27 4 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_4 : many 27 4 3 = true := vizMemCalc_run_27_4.down
theorem row_27_4 : Rows 27 4 7 := block run_27_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_14_0 : PLift (rest 40 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_40_14_0 : rest 40 14 0 = true := vizMemCalc_run_40_14_0.down
theorem row_40_14 : Rows 40 14 15 := single run_40_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_46_0 : PLift (cut 45 46 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_46_0 : cut 45 46 0 14 = true := vizMemCalc_run_45_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_46_1 : PLift (cut 45 46 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_46_1 : cut 45 46 14 10 = true := vizMemCalc_run_45_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_46_2 : PLift (rest 45 46 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_46_2 : rest 45 46 24 = true := vizMemCalc_run_45_46_2.down
theorem row_45_46 : Rows 45 46 47 := single (bind run_45_46_0 (bind run_45_46_1 run_45_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_83_0 : PLift (cut 46 83 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_83_0 : cut 46 83 0 7 = true := vizMemCalc_run_46_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_83_1 : PLift (cut 46 83 7 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_83_1 : cut 46 83 7 12 = true := vizMemCalc_run_46_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_83_2 : PLift (cut 46 83 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_83_2 : cut 46 83 19 4 = true := vizMemCalc_run_46_83_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_83_3 : PLift (rest 46 83 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_83_3 : rest 46 83 23 = true := vizMemCalc_run_46_83_3.down
theorem row_46_83 : Rows 46 83 84 := single (bind run_46_83_0 (bind run_46_83_1 (bind run_46_83_2 run_46_83_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_52_0 : PLift (cut 47 52 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_52_0 : cut 47 52 0 18 = true := vizMemCalc_run_47_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_52_1 : PLift (rest 47 52 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_52_1 : rest 47 52 18 = true := vizMemCalc_run_47_52_1.down
theorem row_47_52 : Rows 47 52 53 := single (bind run_47_52_0 run_47_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_19_0 : PLift (rest 48 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_19_0 : rest 48 19 0 = true := vizMemCalc_run_48_19_0.down
theorem row_48_19 : Rows 48 19 20 := single run_48_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_44_0 : PLift (cut 50 44 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_44_0 : cut 50 44 0 19 = true := vizMemCalc_run_50_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_44_1 : PLift (cut 50 44 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_44_1 : cut 50 44 19 9 = true := vizMemCalc_run_50_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_44_2 : PLift (cut 50 44 28 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_44_2 : cut 50 44 28 11 = true := vizMemCalc_run_50_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_44_3 : PLift (rest 50 44 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_44_3 : rest 50 44 39 = true := vizMemCalc_run_50_44_3.down
theorem row_50_44 : Rows 50 44 45 := single (bind run_50_44_0 (bind run_50_44_1 (bind run_50_44_2 run_50_44_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_85_0 : PLift (cut 50 85 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_85_0 : cut 50 85 0 9 = true := vizMemCalc_run_50_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_85_1 : PLift (cut 50 85 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_85_1 : cut 50 85 9 4 = true := vizMemCalc_run_50_85_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_85_2 : PLift (cut 50 85 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_85_2 : cut 50 85 13 9 = true := vizMemCalc_run_50_85_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_85_3 : PLift (rest 50 85 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_85_3 : rest 50 85 22 = true := vizMemCalc_run_50_85_3.down
theorem row_50_85 : Rows 50 85 86 := single (bind run_50_85_0 (bind run_50_85_1 (bind run_50_85_2 run_50_85_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_44_0 : PLift (cut 51 44 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_44_0 : cut 51 44 0 27 = true := vizMemCalc_run_51_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_44_1 : PLift (rest 51 44 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_44_1 : rest 51 44 27 = true := vizMemCalc_run_51_44_1.down
theorem row_51_44 : Rows 51 44 45 := single (bind run_51_44_0 run_51_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_79_0 : PLift (cut 51 79 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_79_0 : cut 51 79 0 6 = true := vizMemCalc_run_51_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_79_1 : PLift (cut 51 79 6 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_79_1 : cut 51 79 6 6 = true := vizMemCalc_run_51_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_79_2 : PLift (cut 51 79 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_79_2 : cut 51 79 12 6 = true := vizMemCalc_run_51_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_79_3 : PLift (rest 51 79 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_79_3 : rest 51 79 18 = true := vizMemCalc_run_51_79_3.down
theorem row_51_79 : Rows 51 79 80 := single (bind run_51_79_0 (bind run_51_79_1 (bind run_51_79_2 run_51_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_107_0 : PLift (cut 51 107 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_107_0 : cut 51 107 0 4 = true := vizMemCalc_run_51_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_107_1 : PLift (cut 51 107 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_107_1 : cut 51 107 4 4 = true := vizMemCalc_run_51_107_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_107_2 : PLift (rest 51 107 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_107_2 : rest 51 107 8 = true := vizMemCalc_run_51_107_2.down
theorem row_51_107 : Rows 51 107 108 := single (bind run_51_107_0 (bind run_51_107_1 run_51_107_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_8_0 : PLift (rest 52 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_8_0 : rest 52 8 0 = true := vizMemCalc_run_52_8_0.down
theorem row_52_8 : Rows 52 8 9 := single run_52_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_0 : PLift (cut 52 58 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_58_0 : cut 52 58 0 7 = true := vizMemCalc_run_52_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_1 : PLift (cut 52 58 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_58_1 : cut 52 58 7 8 = true := vizMemCalc_run_52_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_2 : PLift (cut 52 58 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_58_2 : cut 52 58 15 10 = true := vizMemCalc_run_52_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_3 : PLift (cut 52 58 25 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_58_3 : cut 52 58 25 13 = true := vizMemCalc_run_52_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_4 : PLift (cut 52 58 38 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_58_4 : cut 52 58 38 2 = true := vizMemCalc_run_52_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_58_5 : PLift (rest 52 58 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_58_5 : rest 52 58 40 = true := vizMemCalc_run_52_58_5.down
theorem row_52_58 : Rows 52 58 59 := single (bind run_52_58_0 (bind run_52_58_1 (bind run_52_58_2 (bind run_52_58_3 (bind run_52_58_4 run_52_58_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_19 : PLift (many 54 19 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_19 : many 54 19 2 = true := vizMemCalc_run_54_19.down
theorem row_54_19 : Rows 54 19 21 := block run_54_19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_31_0 : PLift (cut 54 31 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_31_0 : cut 54 31 0 28 = true := vizMemCalc_run_54_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_31_1 : PLift (rest 54 31 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_31_1 : rest 54 31 28 = true := vizMemCalc_run_54_31_1.down
theorem row_54_31 : Rows 54 31 32 := single (bind run_54_31_0 run_54_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_0 : PLift (cut 54 40 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_40_0 : cut 54 40 0 12 = true := vizMemCalc_run_54_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_1 : PLift (cut 54 40 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_40_1 : cut 54 40 12 5 = true := vizMemCalc_run_54_40_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_2 : PLift (cut 54 40 17 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_40_2 : cut 54 40 17 3 = true := vizMemCalc_run_54_40_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_3 : PLift (cut 54 40 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_40_3 : cut 54 40 20 1 = true := vizMemCalc_run_54_40_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_4 : PLift (cut 54 40 21 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_40_4 : cut 54 40 21 9 = true := vizMemCalc_run_54_40_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_40_5 : PLift (rest 54 40 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_40_5 : rest 54 40 30 = true := vizMemCalc_run_54_40_5.down
theorem row_54_40 : Rows 54 40 41 := single (bind run_54_40_0 (bind run_54_40_1 (bind run_54_40_2 (bind run_54_40_3 (bind run_54_40_4 run_54_40_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_11_0 : PLift (cut 55 11 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_11_0 : cut 55 11 0 12 = true := vizMemCalc_run_55_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_11_1 : PLift (rest 55 11 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_11_1 : rest 55 11 12 = true := vizMemCalc_run_55_11_1.down
theorem row_55_11 : Rows 55 11 12 := single (bind run_55_11_0 run_55_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_117 : PLift (many 58 117 33 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_58_117 : many 58 117 33 = true := vizMemCalc_run_58_117.down
theorem row_58_117 : Rows 58 117 150 := block run_58_117

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_6_0 : PLift (cut 59 6 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_6_0 : cut 59 6 0 13 = true := vizMemCalc_run_59_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_6_1 : PLift (rest 59 6 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_6_1 : rest 59 6 13 = true := vizMemCalc_run_59_6_1.down
theorem row_59_6 : Rows 59 6 7 := single (bind run_59_6_0 run_59_6_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_0 : PLift (cut 59 58 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_0 : cut 59 58 0 6 = true := vizMemCalc_run_59_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_1 : PLift (cut 59 58 6 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_1 : cut 59 58 6 8 = true := vizMemCalc_run_59_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_2 : PLift (cut 59 58 14 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_2 : cut 59 58 14 4 = true := vizMemCalc_run_59_58_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_3 : PLift (cut 59 58 18 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_3 : cut 59 58 18 15 = true := vizMemCalc_run_59_58_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_4 : PLift (cut 59 58 33 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_4 : cut 59 58 33 3 = true := vizMemCalc_run_59_58_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_5 : PLift (cut 59 58 36 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_5 : cut 59 58 36 4 = true := vizMemCalc_run_59_58_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_6 : PLift (cut 59 58 40 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_6 : cut 59 58 40 2 = true := vizMemCalc_run_59_58_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_7 : PLift (cut 59 58 42 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_58_7 : cut 59 58 42 5 = true := vizMemCalc_run_59_58_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_58_8 : PLift (rest 59 58 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_58_8 : rest 59 58 47 = true := vizMemCalc_run_59_58_8.down
theorem row_59_58 : Rows 59 58 59 := single (bind run_59_58_0 (bind run_59_58_1 (bind run_59_58_2 (bind run_59_58_3 (bind run_59_58_4 (bind run_59_58_5 (bind run_59_58_6 (bind run_59_58_7 run_59_58_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_92_0 : PLift (cut 59 92 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_92_0 : cut 59 92 0 12 = true := vizMemCalc_run_59_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_92_1 : PLift (cut 59 92 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_92_1 : cut 59 92 12 12 = true := vizMemCalc_run_59_92_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_92_2 : PLift (rest 59 92 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_92_2 : rest 59 92 24 = true := vizMemCalc_run_59_92_2.down
theorem row_59_92 : Rows 59 92 93 := single (bind run_59_92_0 (bind run_59_92_1 run_59_92_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_17_0 : PLift (cut 63 17 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_63_17_0 : cut 63 17 0 14 = true := vizMemCalc_run_63_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_17_1 : PLift (rest 63 17 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_17_1 : rest 63 17 14 = true := vizMemCalc_run_63_17_1.down
theorem row_63_17 : Rows 63 17 18 := single (bind run_63_17_0 run_63_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_9 : PLift (many 65 9 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_9 : many 65 9 4 = true := vizMemCalc_run_65_9.down
theorem row_65_9 : Rows 65 9 13 := block run_65_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_65_50 : PLift (many 65 50 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_65_50 : many 65 50 2 = true := vizMemCalc_run_65_50.down
theorem row_65_50 : Rows 65 50 52 := block run_65_50

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_28_0 : PLift (rest 67 28 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_28_0 : rest 67 28 0 = true := vizMemCalc_run_67_28_0.down
theorem row_67_28 : Rows 67 28 29 := single run_67_28_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_44_0 : PLift (rest 67 44 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_44_0 : rest 67 44 0 = true := vizMemCalc_run_67_44_0.down
theorem row_67_44 : Rows 67 44 45 := single run_67_44_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_47 : PLift (many 68 47 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_47 : many 68 47 3 = true := vizMemCalc_run_68_47.down
theorem row_68_47 : Rows 68 47 50 := block run_68_47

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_65_0 : PLift (rest 71 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_65_0 : rest 71 65 0 = true := vizMemCalc_run_71_65_0.down
theorem row_71_65 : Rows 71 65 66 := single run_71_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_109_0 : PLift (cut 71 109 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_109_0 : cut 71 109 0 9 = true := vizMemCalc_run_71_109_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_109_1 : PLift (rest 71 109 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_109_1 : rest 71 109 9 = true := vizMemCalc_run_71_109_1.down
theorem row_71_109 : Rows 71 109 110 := single (bind run_71_109_0 run_71_109_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_24_0 : PLift (cut 72 24 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_24_0 : cut 72 24 0 23 = true := vizMemCalc_run_72_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_24_1 : PLift (rest 72 24 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_24_1 : rest 72 24 23 = true := vizMemCalc_run_72_24_1.down
theorem row_72_24 : Rows 72 24 25 := single (bind run_72_24_0 run_72_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_56_0 : PLift (cut 73 56 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_56_0 : cut 73 56 0 12 = true := vizMemCalc_run_73_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_56_1 : PLift (cut 73 56 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_56_1 : cut 73 56 12 9 = true := vizMemCalc_run_73_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_56_2 : PLift (cut 73 56 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_56_2 : cut 73 56 21 7 = true := vizMemCalc_run_73_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_56_3 : PLift (cut 73 56 28 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_56_3 : cut 73 56 28 14 = true := vizMemCalc_run_73_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_56_4 : PLift (rest 73 56 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_56_4 : rest 73 56 42 = true := vizMemCalc_run_73_56_4.down
theorem row_73_56 : Rows 73 56 57 := single (bind run_73_56_0 (bind run_73_56_1 (bind run_73_56_2 (bind run_73_56_3 run_73_56_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_74_0 : PLift (rest 74 74 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_74_0 : rest 74 74 0 = true := vizMemCalc_run_74_74_0.down
theorem row_74_74 : Rows 74 74 75 := single run_74_74_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_82_0 : PLift (cut 74 82 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_82_0 : cut 74 82 0 11 = true := vizMemCalc_run_74_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_82_1 : PLift (cut 74 82 11 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_82_1 : cut 74 82 11 4 = true := vizMemCalc_run_74_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_82_2 : PLift (cut 74 82 15 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_82_2 : cut 74 82 15 9 = true := vizMemCalc_run_74_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_82_3 : PLift (cut 74 82 24 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_82_3 : cut 74 82 24 4 = true := vizMemCalc_run_74_82_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_82_4 : PLift (rest 74 82 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_82_4 : rest 74 82 28 = true := vizMemCalc_run_74_82_4.down
theorem row_74_82 : Rows 74 82 83 := single (bind run_74_82_0 (bind run_74_82_1 (bind run_74_82_2 (bind run_74_82_3 run_74_82_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_5_0 : PLift (cut 77 5 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_77_5_0 : cut 77 5 0 3 = true := vizMemCalc_run_77_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_5_1 : PLift (rest 77 5 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_77_5_1 : rest 77 5 3 = true := vizMemCalc_run_77_5_1.down
theorem row_77_5 : Rows 77 5 6 := single (bind run_77_5_0 run_77_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_23_0 : PLift (rest 81 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_23_0 : rest 81 23 0 = true := vizMemCalc_run_81_23_0.down
theorem row_81_23 : Rows 81 23 24 := single run_81_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_30_0 : PLift (cut 81 30 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_30_0 : cut 81 30 0 12 = true := vizMemCalc_run_81_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_30_1 : PLift (cut 81 30 12 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_30_1 : cut 81 30 12 8 = true := vizMemCalc_run_81_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_30_2 : PLift (rest 81 30 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_30_2 : rest 81 30 20 = true := vizMemCalc_run_81_30_2.down
theorem row_81_30 : Rows 81 30 31 := single (bind run_81_30_0 (bind run_81_30_1 run_81_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_79_0 : PLift (rest 81 79 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_79_0 : rest 81 79 0 = true := vizMemCalc_run_81_79_0.down
theorem row_81_79 : Rows 81 79 80 := single run_81_79_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_7_0 : PLift (cut 82 7 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_7_0 : cut 82 7 0 12 = true := vizMemCalc_run_82_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_7_1 : PLift (cut 82 7 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_7_1 : cut 82 7 12 6 = true := vizMemCalc_run_82_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_7_2 : PLift (cut 82 7 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_7_2 : cut 82 7 18 4 = true := vizMemCalc_run_82_7_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_7_3 : PLift (rest 82 7 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_7_3 : rest 82 7 22 = true := vizMemCalc_run_82_7_3.down
theorem row_82_7 : Rows 82 7 8 := single (bind run_82_7_0 (bind run_82_7_1 (bind run_82_7_2 run_82_7_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_66_0 : PLift (rest 82 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_66_0 : rest 82 66 0 = true := vizMemCalc_run_82_66_0.down
theorem row_82_66 : Rows 82 66 67 := single run_82_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_98_0 : PLift (cut 82 98 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_98_0 : cut 82 98 0 5 = true := vizMemCalc_run_82_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_98_1 : PLift (rest 82 98 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_98_1 : rest 82 98 5 = true := vizMemCalc_run_82_98_1.down
theorem row_82_98 : Rows 82 98 99 := single (bind run_82_98_0 run_82_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_21_0 : PLift (rest 84 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_21_0 : rest 84 21 0 = true := vizMemCalc_run_84_21_0.down
theorem row_84_21 : Rows 84 21 22 := single run_84_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_51_0 : PLift (cut 84 51 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_51_0 : cut 84 51 0 16 = true := vizMemCalc_run_84_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_51_1 : PLift (cut 84 51 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_51_1 : cut 84 51 16 4 = true := vizMemCalc_run_84_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_51_2 : PLift (cut 84 51 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_51_2 : cut 84 51 20 13 = true := vizMemCalc_run_84_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_51_3 : PLift (rest 84 51 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_51_3 : rest 84 51 33 = true := vizMemCalc_run_84_51_3.down
theorem row_84_51 : Rows 84 51 52 := single (bind run_84_51_0 (bind run_84_51_1 (bind run_84_51_2 run_84_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_55_0 : PLift (rest 84 55 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_55_0 : rest 84 55 0 = true := vizMemCalc_run_84_55_0.down
theorem row_84_55 : Rows 84 55 56 := single run_84_55_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_37_0 : PLift (cut 87 37 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_37_0 : cut 87 37 0 18 = true := vizMemCalc_run_87_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_37_1 : PLift (rest 87 37 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_37_1 : rest 87 37 18 = true := vizMemCalc_run_87_37_1.down
theorem row_87_37 : Rows 87 37 38 := single (bind run_87_37_0 run_87_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_43_0 : PLift (rest 87 43 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_43_0 : rest 87 43 0 = true := vizMemCalc_run_87_43_0.down
theorem row_87_43 : Rows 87 43 44 := single run_87_43_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_25_0 : PLift (cut 88 25 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_25_0 : cut 88 25 0 29 = true := vizMemCalc_run_88_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_25_1 : PLift (cut 88 25 29 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_25_1 : cut 88 25 29 8 = true := vizMemCalc_run_88_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_25_2 : PLift (cut 88 25 37 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_25_2 : cut 88 25 37 1 = true := vizMemCalc_run_88_25_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_25_3 : PLift (cut 88 25 38 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_25_3 : cut 88 25 38 5 = true := vizMemCalc_run_88_25_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_25_4 : PLift (rest 88 25 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_25_4 : rest 88 25 43 = true := vizMemCalc_run_88_25_4.down
theorem row_88_25 : Rows 88 25 26 := single (bind run_88_25_0 (bind run_88_25_1 (bind run_88_25_2 (bind run_88_25_3 run_88_25_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_53_0 : PLift (cut 88 53 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_53_0 : cut 88 53 0 13 = true := vizMemCalc_run_88_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_53_1 : PLift (cut 88 53 13 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_53_1 : cut 88 53 13 3 = true := vizMemCalc_run_88_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_53_2 : PLift (cut 88 53 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_53_2 : cut 88 53 16 4 = true := vizMemCalc_run_88_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_53_3 : PLift (cut 88 53 20 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_53_3 : cut 88 53 20 14 = true := vizMemCalc_run_88_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_53_4 : PLift (rest 88 53 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_53_4 : rest 88 53 34 = true := vizMemCalc_run_88_53_4.down
theorem row_88_53 : Rows 88 53 54 := single (bind run_88_53_0 (bind run_88_53_1 (bind run_88_53_2 (bind run_88_53_3 run_88_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_122_0 : PLift (cut 88 122 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_122_0 : cut 88 122 0 15 = true := vizMemCalc_run_88_122_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_122_1 : PLift (rest 88 122 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_122_1 : rest 88 122 15 = true := vizMemCalc_run_88_122_1.down
theorem row_88_122 : Rows 88 122 123 := single (bind run_88_122_0 run_88_122_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_30_0 : PLift (cut 89 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_30_0 : cut 89 30 0 19 = true := vizMemCalc_run_89_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_30_1 : PLift (rest 89 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_30_1 : rest 89 30 19 = true := vizMemCalc_run_89_30_1.down
theorem row_89_30 : Rows 89 30 31 := single (bind run_89_30_0 run_89_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_75 : PLift (many 89 75 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_89_75 : many 89 75 2 = true := vizMemCalc_run_89_75.down
theorem row_89_75 : Rows 89 75 77 := block run_89_75

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_13_0 : PLift (cut 90 13 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_13_0 : cut 90 13 0 29 = true := vizMemCalc_run_90_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_13_1 : PLift (cut 90 13 29 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_13_1 : cut 90 13 29 12 = true := vizMemCalc_run_90_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_13_2 : PLift (rest 90 13 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_13_2 : rest 90 13 41 = true := vizMemCalc_run_90_13_2.down
theorem row_90_13 : Rows 90 13 14 := single (bind run_90_13_0 (bind run_90_13_1 run_90_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_26_0 : PLift (cut 90 26 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_26_0 : cut 90 26 0 26 = true := vizMemCalc_run_90_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_26_1 : PLift (cut 90 26 26 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_26_1 : cut 90 26 26 17 = true := vizMemCalc_run_90_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_26_2 : PLift (rest 90 26 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_26_2 : rest 90 26 43 = true := vizMemCalc_run_90_26_2.down
theorem row_90_26 : Rows 90 26 27 := single (bind run_90_26_0 (bind run_90_26_1 run_90_26_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_12 : PLift (many 98 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_98_12 : many 98 12 2 = true := vizMemCalc_run_98_12.down
theorem row_98_12 : Rows 98 12 14 := block run_98_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_90_0 : PLift (cut 98 90 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_90_0 : cut 98 90 0 17 = true := vizMemCalc_run_98_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_90_1 : PLift (rest 98 90 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_90_1 : rest 98 90 17 = true := vizMemCalc_run_98_90_1.down
theorem row_98_90 : Rows 98 90 91 := single (bind run_98_90_0 run_98_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_15_0 : PLift (rest 101 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_15_0 : rest 101 15 0 = true := vizMemCalc_run_101_15_0.down
theorem row_101_15 : Rows 101 15 16 := single run_101_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_82_0 : PLift (cut 101 82 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_82_0 : cut 101 82 0 14 = true := vizMemCalc_run_101_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_82_1 : PLift (rest 101 82 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_82_1 : rest 101 82 14 = true := vizMemCalc_run_101_82_1.down
theorem row_101_82 : Rows 101 82 83 := single (bind run_101_82_0 run_101_82_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_17_0 : PLift (cut 102 17 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_17_0 : cut 102 17 0 17 = true := vizMemCalc_run_102_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_17_1 : PLift (rest 102 17 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_17_1 : rest 102 17 17 = true := vizMemCalc_run_102_17_1.down
theorem row_102_17 : Rows 102 17 18 := single (bind run_102_17_0 run_102_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_38_0 : PLift (cut 102 38 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_38_0 : cut 102 38 0 18 = true := vizMemCalc_run_102_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_38_1 : PLift (cut 102 38 18 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_38_1 : cut 102 38 18 16 = true := vizMemCalc_run_102_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_38_2 : PLift (rest 102 38 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_38_2 : rest 102 38 34 = true := vizMemCalc_run_102_38_2.down
theorem row_102_38 : Rows 102 38 39 := single (bind run_102_38_0 (bind run_102_38_1 run_102_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_122 : PLift (many 102 122 26 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_102_122 : many 102 122 26 = true := vizMemCalc_run_102_122.down
theorem row_102_122 : Rows 102 122 148 := block run_102_122

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_4 : PLift (many 103 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_103_4 : many 103 4 2 = true := vizMemCalc_run_103_4.down
theorem row_103_4 : Rows 103 4 6 := block run_103_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_38_0 : PLift (cut 105 38 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_38_0 : cut 105 38 0 18 = true := vizMemCalc_run_105_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_38_1 : PLift (cut 105 38 18 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_38_1 : cut 105 38 18 14 = true := vizMemCalc_run_105_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_38_2 : PLift (rest 105 38 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_38_2 : rest 105 38 32 = true := vizMemCalc_run_105_38_2.down
theorem row_105_38 : Rows 105 38 39 := single (bind run_105_38_0 (bind run_105_38_1 run_105_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_52_0 : PLift (rest 118 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_52_0 : rest 118 52 0 = true := vizMemCalc_run_118_52_0.down
theorem row_118_52 : Rows 118 52 53 := single run_118_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_81_0 : PLift (cut 119 81 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_81_0 : cut 119 81 0 16 = true := vizMemCalc_run_119_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_81_1 : PLift (cut 119 81 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_81_1 : cut 119 81 16 4 = true := vizMemCalc_run_119_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_81_2 : PLift (rest 119 81 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_81_2 : rest 119 81 20 = true := vizMemCalc_run_119_81_2.down
theorem row_119_81 : Rows 119 81 82 := single (bind run_119_81_0 (bind run_119_81_1 run_119_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_36 : PLift (many 123 36 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_36 : many 123 36 4 = true := vizMemCalc_run_123_36.down
theorem row_123_36 : Rows 123 36 40 := block run_123_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_7_0 : PLift (rest 124 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_7_0 : rest 124 7 0 = true := vizMemCalc_run_124_7_0.down
theorem row_124_7 : Rows 124 7 8 := single run_124_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_81_0 : PLift (rest 124 81 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_81_0 : rest 124 81 0 = true := vizMemCalc_run_124_81_0.down
theorem row_124_81 : Rows 124 81 82 := single run_124_81_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_21_0 : PLift (cut 125 21 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_21_0 : cut 125 21 0 13 = true := vizMemCalc_run_125_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_21_1 : PLift (cut 125 21 13 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_21_1 : cut 125 21 13 12 = true := vizMemCalc_run_125_21_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_21_2 : PLift (rest 125 21 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_21_2 : rest 125 21 25 = true := vizMemCalc_run_125_21_2.down
theorem row_125_21 : Rows 125 21 22 := single (bind run_125_21_0 (bind run_125_21_1 run_125_21_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_36_0 : PLift (cut 125 36 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_36_0 : cut 125 36 0 20 = true := vizMemCalc_run_125_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_36_1 : PLift (rest 125 36 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_36_1 : rest 125 36 20 = true := vizMemCalc_run_125_36_1.down
theorem row_125_36 : Rows 125 36 37 := single (bind run_125_36_0 run_125_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_56_0 : PLift (cut 125 56 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_56_0 : cut 125 56 0 23 = true := vizMemCalc_run_125_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_56_1 : PLift (rest 125 56 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_56_1 : rest 125 56 23 = true := vizMemCalc_run_125_56_1.down
theorem row_125_56 : Rows 125 56 57 := single (bind run_125_56_0 run_125_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_93_0 : PLift (rest 125 93 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_93_0 : rest 125 93 0 = true := vizMemCalc_run_125_93_0.down
theorem row_125_93 : Rows 125 93 94 := single run_125_93_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_111_0 : PLift (cut 125 111 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_111_0 : cut 125 111 0 8 = true := vizMemCalc_run_125_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_111_1 : PLift (rest 125 111 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_111_1 : rest 125 111 8 = true := vizMemCalc_run_125_111_1.down
theorem row_125_111 : Rows 125 111 112 := single (bind run_125_111_0 run_125_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_51 : PLift (many 126 51 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_51 : many 126 51 2 = true := vizMemCalc_run_126_51.down
theorem row_126_51 : Rows 126 51 53 := block run_126_51

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_13_0 : PLift (cut 127 13 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_13_0 : cut 127 13 0 14 = true := vizMemCalc_run_127_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_13_1 : PLift (rest 127 13 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_13_1 : rest 127 13 14 = true := vizMemCalc_run_127_13_1.down
theorem row_127_13 : Rows 127 13 14 := single (bind run_127_13_0 run_127_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_53_0 : PLift (cut 127 53 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_53_0 : cut 127 53 0 17 = true := vizMemCalc_run_127_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_53_1 : PLift (rest 127 53 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_53_1 : rest 127 53 17 = true := vizMemCalc_run_127_53_1.down
theorem row_127_53 : Rows 127 53 54 := single (bind run_127_53_0 run_127_53_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_1_0 : PLift (rest 129 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_1_0 : rest 129 1 0 = true := vizMemCalc_run_129_1_0.down
theorem row_129_1 : Rows 129 1 2 := single run_129_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_85_0 : PLift (cut 129 85 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_85_0 : cut 129 85 0 16 = true := vizMemCalc_run_129_85_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_85_1 : PLift (rest 129 85 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_85_1 : rest 129 85 16 = true := vizMemCalc_run_129_85_1.down
theorem row_129_85 : Rows 129 85 86 := single (bind run_129_85_0 run_129_85_1)


end KTen.SupportBatch
