import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_14 : PLift (many 6 14 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_6_14 : many 6 14 6 = true := vizMemCalc_run_6_14.down
theorem row_6_14 : Rows 6 14 20 := block run_6_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_3 : PLift (many 15 3 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_15_3 : many 15 3 5 = true := vizMemCalc_run_15_3.down
theorem row_15_3 : Rows 15 3 8 := block run_15_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_15_11 : PLift (many 15 11 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_15_11 : many 15 11 7 = true := vizMemCalc_run_15_11.down
theorem row_15_11 : Rows 15 11 18 := block run_15_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_11_0 : PLift (cut 19 11 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_19_11_0 : cut 19 11 0 15 = true := vizMemCalc_run_19_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_11_1 : PLift (rest 19 11 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_11_1 : rest 19 11 15 = true := vizMemCalc_run_19_11_1.down
theorem row_19_11 : Rows 19 11 12 := single (bind run_19_11_0 run_19_11_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_52 : PLift (many 23 52 23 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_52 : many 23 52 23 = true := vizMemCalc_run_23_52.down
theorem row_23_52 : Rows 23 52 75 := block run_23_52

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_9_0 : PLift (rest 25 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_9_0 : rest 25 9 0 = true := vizMemCalc_run_25_9_0.down
theorem row_25_9 : Rows 25 9 10 := single run_25_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_25_0 : PLift (rest 27 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_25_0 : rest 27 25 0 = true := vizMemCalc_run_27_25_0.down
theorem row_27_25 : Rows 27 25 26 := single run_27_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_39_0 : PLift (cut 27 39 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_39_0 : cut 27 39 0 10 = true := vizMemCalc_run_27_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_39_1 : PLift (cut 27 39 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_39_1 : cut 27 39 10 10 = true := vizMemCalc_run_27_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_39_2 : PLift (rest 27 39 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_39_2 : rest 27 39 20 = true := vizMemCalc_run_27_39_2.down
theorem row_27_39 : Rows 27 39 40 := single (bind run_27_39_0 (bind run_27_39_1 run_27_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_50_0 : PLift (rest 37 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_50_0 : rest 37 50 0 = true := vizMemCalc_run_37_50_0.down
theorem row_37_50 : Rows 37 50 51 := single run_37_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_36_0 : PLift (rest 45 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_36_0 : rest 45 36 0 = true := vizMemCalc_run_45_36_0.down
theorem row_45_36 : Rows 45 36 37 := single run_45_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_50_0 : PLift (cut 50 50 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_50_0 : cut 50 50 0 34 = true := vizMemCalc_run_50_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_50_1 : PLift (rest 50 50 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_50_1 : rest 50 50 34 = true := vizMemCalc_run_50_50_1.down
theorem row_50_50 : Rows 50 50 51 := single (bind run_50_50_0 run_50_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_0 : PLift (cut 50 93 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_93_0 : cut 50 93 0 8 = true := vizMemCalc_run_50_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_1 : PLift (cut 50 93 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_93_1 : cut 50 93 8 5 = true := vizMemCalc_run_50_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_2 : PLift (cut 50 93 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_93_2 : cut 50 93 13 5 = true := vizMemCalc_run_50_93_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_3 : PLift (cut 50 93 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_93_3 : cut 50 93 18 5 = true := vizMemCalc_run_50_93_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_4 : PLift (cut 50 93 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_93_4 : cut 50 93 23 4 = true := vizMemCalc_run_50_93_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_93_5 : PLift (rest 50 93 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_93_5 : rest 50 93 27 = true := vizMemCalc_run_50_93_5.down
theorem row_50_93 : Rows 50 93 94 := single (bind run_50_93_0 (bind run_50_93_1 (bind run_50_93_2 (bind run_50_93_3 (bind run_50_93_4 run_50_93_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_56_0 : PLift (cut 51 56 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_56_0 : cut 51 56 0 25 = true := vizMemCalc_run_51_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_56_1 : PLift (rest 51 56 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_56_1 : rest 51 56 25 = true := vizMemCalc_run_51_56_1.down
theorem row_51_56 : Rows 51 56 57 := single (bind run_51_56_0 run_51_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_130_0 : PLift (cut 52 130 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_130_0 : cut 52 130 0 3 = true := vizMemCalc_run_52_130_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_130_1 : PLift (cut 52 130 3 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_130_1 : cut 52 130 3 2 = true := vizMemCalc_run_52_130_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_130_2 : PLift (cut 52 130 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_130_2 : cut 52 130 5 2 = true := vizMemCalc_run_52_130_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_130_3 : PLift (cut 52 130 7 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_130_3 : cut 52 130 7 2 = true := vizMemCalc_run_52_130_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_130_4 : PLift (rest 52 130 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_130_4 : rest 52 130 9 = true := vizMemCalc_run_52_130_4.down
theorem row_52_130 : Rows 52 130 131 := single (bind run_52_130_0 (bind run_52_130_1 (bind run_52_130_2 (bind run_52_130_3 run_52_130_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_30_0 : PLift (cut 55 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_30_0 : cut 55 30 0 19 = true := vizMemCalc_run_55_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_30_1 : PLift (cut 55 30 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_30_1 : cut 55 30 19 4 = true := vizMemCalc_run_55_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_30_2 : PLift (cut 55 30 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_30_2 : cut 55 30 23 9 = true := vizMemCalc_run_55_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_30_3 : PLift (rest 55 30 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_30_3 : rest 55 30 32 = true := vizMemCalc_run_55_30_3.down
theorem row_55_30 : Rows 55 30 31 := single (bind run_55_30_0 (bind run_55_30_1 (bind run_55_30_2 run_55_30_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_99_0 : PLift (rest 58 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_99_0 : rest 58 99 0 = true := vizMemCalc_run_58_99_0.down
theorem row_58_99 : Rows 58 99 100 := single run_58_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_28_0 : PLift (cut 59 28 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_28_0 : cut 59 28 0 22 = true := vizMemCalc_run_59_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_28_1 : PLift (cut 59 28 22 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_28_1 : cut 59 28 22 14 = true := vizMemCalc_run_59_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_28_2 : PLift (rest 59 28 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_28_2 : rest 59 28 36 = true := vizMemCalc_run_59_28_2.down
theorem row_59_28 : Rows 59 28 29 := single (bind run_59_28_0 (bind run_59_28_1 run_59_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_25_0 : PLift (rest 66 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_66_25_0 : rest 66 25 0 = true := vizMemCalc_run_66_25_0.down
theorem row_66_25 : Rows 66 25 26 := single run_66_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_41_0 : PLift (rest 67 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_41_0 : rest 67 41 0 = true := vizMemCalc_run_67_41_0.down
theorem row_67_41 : Rows 67 41 42 := single run_67_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_11 : PLift (many 69 11 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_69_11 : many 69 11 2 = true := vizMemCalc_run_69_11.down
theorem row_69_11 : Rows 69 11 13 := block run_69_11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_102_0 : PLift (rest 70 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_102_0 : rest 70 102 0 = true := vizMemCalc_run_70_102_0.down
theorem row_70_102 : Rows 70 102 103 := single run_70_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_9_0 : PLift (rest 72 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_9_0 : rest 72 9 0 = true := vizMemCalc_run_72_9_0.down
theorem row_72_9 : Rows 72 9 10 := single run_72_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_66_0 : PLift (cut 72 66 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_66_0 : cut 72 66 0 11 = true := vizMemCalc_run_72_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_66_1 : PLift (rest 72 66 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_66_1 : rest 72 66 11 = true := vizMemCalc_run_72_66_1.down
theorem row_72_66 : Rows 72 66 67 := single (bind run_72_66_0 run_72_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_93_0 : PLift (cut 72 93 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_93_0 : cut 72 93 0 13 = true := vizMemCalc_run_72_93_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_93_1 : PLift (cut 72 93 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_93_1 : cut 72 93 13 10 = true := vizMemCalc_run_72_93_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_93_2 : PLift (cut 72 93 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_93_2 : cut 72 93 23 3 = true := vizMemCalc_run_72_93_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_93_3 : PLift (rest 72 93 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_93_3 : rest 72 93 26 = true := vizMemCalc_run_72_93_3.down
theorem row_72_93 : Rows 72 93 94 := single (bind run_72_93_0 (bind run_72_93_1 (bind run_72_93_2 run_72_93_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_51_0 : PLift (cut 73 51 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_51_0 : cut 73 51 0 25 = true := vizMemCalc_run_73_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_51_1 : PLift (cut 73 51 25 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_51_1 : cut 73 51 25 12 = true := vizMemCalc_run_73_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_51_2 : PLift (rest 73 51 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_51_2 : rest 73 51 37 = true := vizMemCalc_run_73_51_2.down
theorem row_73_51 : Rows 73 51 52 := single (bind run_73_51_0 (bind run_73_51_1 run_73_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_119_0 : PLift (rest 73 119 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_119_0 : rest 73 119 0 = true := vizMemCalc_run_73_119_0.down
theorem row_73_119 : Rows 73 119 120 := single run_73_119_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_24_0 : PLift (cut 74 24 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_24_0 : cut 74 24 0 12 = true := vizMemCalc_run_74_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_24_1 : PLift (cut 74 24 12 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_24_1 : cut 74 24 12 22 = true := vizMemCalc_run_74_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_24_2 : PLift (rest 74 24 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_24_2 : rest 74 24 34 = true := vizMemCalc_run_74_24_2.down
theorem row_74_24 : Rows 74 24 25 := single (bind run_74_24_0 (bind run_74_24_1 run_74_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_73_0 : PLift (cut 74 73 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_73_0 : cut 74 73 0 14 = true := vizMemCalc_run_74_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_73_1 : PLift (rest 74 73 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_73_1 : rest 74 73 14 = true := vizMemCalc_run_74_73_1.down
theorem row_74_73 : Rows 74 73 74 := single (bind run_74_73_0 run_74_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_103 : PLift (many 74 103 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_74_103 : many 74 103 2 = true := vizMemCalc_run_74_103.down
theorem row_74_103 : Rows 74 103 105 := block run_74_103

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_4_0 : PLift (cut 76 4 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_4_0 : cut 76 4 0 27 = true := vizMemCalc_run_76_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_4_1 : PLift (rest 76 4 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_4_1 : rest 76 4 27 = true := vizMemCalc_run_76_4_1.down
theorem row_76_4 : Rows 76 4 5 := single (bind run_76_4_0 run_76_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_11_0 : PLift (rest 76 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_11_0 : rest 76 11 0 = true := vizMemCalc_run_76_11_0.down
theorem row_76_11 : Rows 76 11 12 := single run_76_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_77_0 : PLift (cut 76 77 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_77_0 : cut 76 77 0 20 = true := vizMemCalc_run_76_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_77_1 : PLift (cut 76 77 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_77_1 : cut 76 77 20 9 = true := vizMemCalc_run_76_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_77_2 : PLift (rest 76 77 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_77_2 : rest 76 77 29 = true := vizMemCalc_run_76_77_2.down
theorem row_76_77 : Rows 76 77 78 := single (bind run_76_77_0 (bind run_76_77_1 run_76_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_88_0 : PLift (cut 76 88 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_88_0 : cut 76 88 0 8 = true := vizMemCalc_run_76_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_88_1 : PLift (cut 76 88 8 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_88_1 : cut 76 88 8 10 = true := vizMemCalc_run_76_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_88_2 : PLift (cut 76 88 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_88_2 : cut 76 88 18 4 = true := vizMemCalc_run_76_88_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_88_3 : PLift (rest 76 88 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_88_3 : rest 76 88 22 = true := vizMemCalc_run_76_88_3.down
theorem row_76_88 : Rows 76 88 89 := single (bind run_76_88_0 (bind run_76_88_1 (bind run_76_88_2 run_76_88_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_95_0 : PLift (cut 76 95 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_95_0 : cut 76 95 0 8 = true := vizMemCalc_run_76_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_95_1 : PLift (cut 76 95 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_95_1 : cut 76 95 8 2 = true := vizMemCalc_run_76_95_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_95_2 : PLift (cut 76 95 10 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_95_2 : cut 76 95 10 5 = true := vizMemCalc_run_76_95_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_95_3 : PLift (cut 76 95 15 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_95_3 : cut 76 95 15 11 = true := vizMemCalc_run_76_95_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_95_4 : PLift (rest 76 95 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_95_4 : rest 76 95 26 = true := vizMemCalc_run_76_95_4.down
theorem row_76_95 : Rows 76 95 96 := single (bind run_76_95_0 (bind run_76_95_1 (bind run_76_95_2 (bind run_76_95_3 run_76_95_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_8_0 : PLift (cut 78 8 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_8_0 : cut 78 8 0 4 = true := vizMemCalc_run_78_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_8_1 : PLift (cut 78 8 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_8_1 : cut 78 8 4 2 = true := vizMemCalc_run_78_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_8_2 : PLift (cut 78 8 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_8_2 : cut 78 8 6 3 = true := vizMemCalc_run_78_8_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_8_3 : PLift (rest 78 8 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_8_3 : rest 78 8 9 = true := vizMemCalc_run_78_8_3.down
theorem row_78_8 : Rows 78 8 9 := single (bind run_78_8_0 (bind run_78_8_1 (bind run_78_8_2 run_78_8_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_31_0 : PLift (rest 81 31 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_31_0 : rest 81 31 0 = true := vizMemCalc_run_81_31_0.down
theorem row_81_31 : Rows 81 31 32 := single run_81_31_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_52_0 : PLift (cut 81 52 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_52_0 : cut 81 52 0 28 = true := vizMemCalc_run_81_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_52_1 : PLift (rest 81 52 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_52_1 : rest 81 52 28 = true := vizMemCalc_run_81_52_1.down
theorem row_81_52 : Rows 81 52 53 := single (bind run_81_52_0 run_81_52_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_64_0 : PLift (cut 81 64 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_81_64_0 : cut 81 64 0 2 = true := vizMemCalc_run_81_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_64_1 : PLift (rest 81 64 2 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_64_1 : rest 81 64 2 = true := vizMemCalc_run_81_64_1.down
theorem row_81_64 : Rows 81 64 65 := single (bind run_81_64_0 run_81_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_25_0 : PLift (cut 82 25 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_25_0 : cut 82 25 0 17 = true := vizMemCalc_run_82_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_25_1 : PLift (rest 82 25 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_25_1 : rest 82 25 17 = true := vizMemCalc_run_82_25_1.down
theorem row_82_25 : Rows 82 25 26 := single (bind run_82_25_0 run_82_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_46_0 : PLift (cut 82 46 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_46_0 : cut 82 46 0 22 = true := vizMemCalc_run_82_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_46_1 : PLift (cut 82 46 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_46_1 : cut 82 46 22 10 = true := vizMemCalc_run_82_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_46_2 : PLift (rest 82 46 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_46_2 : rest 82 46 32 = true := vizMemCalc_run_82_46_2.down
theorem row_82_46 : Rows 82 46 47 := single (bind run_82_46_0 (bind run_82_46_1 run_82_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_110_0 : PLift (cut 82 110 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_110_0 : cut 82 110 0 7 = true := vizMemCalc_run_82_110_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_110_1 : PLift (rest 82 110 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_110_1 : rest 82 110 7 = true := vizMemCalc_run_82_110_1.down
theorem row_82_110 : Rows 82 110 111 := single (bind run_82_110_0 run_82_110_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_0 : PLift (cut 84 59 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_0 : cut 84 59 0 19 = true := vizMemCalc_run_84_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_1 : PLift (cut 84 59 19 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_1 : cut 84 59 19 1 = true := vizMemCalc_run_84_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_2 : PLift (cut 84 59 20 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_2 : cut 84 59 20 1 = true := vizMemCalc_run_84_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_3 : PLift (cut 84 59 21 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_3 : cut 84 59 21 11 = true := vizMemCalc_run_84_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_4 : PLift (cut 84 59 32 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_4 : cut 84 59 32 3 = true := vizMemCalc_run_84_59_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_5 : PLift (cut 84 59 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_5 : cut 84 59 35 1 = true := vizMemCalc_run_84_59_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_6 : PLift (cut 84 59 36 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_59_6 : cut 84 59 36 1 = true := vizMemCalc_run_84_59_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_59_7 : PLift (rest 84 59 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_59_7 : rest 84 59 37 = true := vizMemCalc_run_84_59_7.down
theorem row_84_59 : Rows 84 59 60 := single (bind run_84_59_0 (bind run_84_59_1 (bind run_84_59_2 (bind run_84_59_3 (bind run_84_59_4 (bind run_84_59_5 (bind run_84_59_6 run_84_59_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_66_0 : PLift (cut 84 66 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_66_0 : cut 84 66 0 9 = true := vizMemCalc_run_84_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_66_1 : PLift (rest 84 66 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_66_1 : rest 84 66 9 = true := vizMemCalc_run_84_66_1.down
theorem row_84_66 : Rows 84 66 67 := single (bind run_84_66_0 run_84_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_103_0 : PLift (cut 84 103 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_103_0 : cut 84 103 0 9 = true := vizMemCalc_run_84_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_103_1 : PLift (rest 84 103 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_103_1 : rest 84 103 9 = true := vizMemCalc_run_84_103_1.down
theorem row_84_103 : Rows 84 103 104 := single (bind run_84_103_0 run_84_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_2_0 : PLift (rest 85 2 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_2_0 : rest 85 2 0 = true := vizMemCalc_run_85_2_0.down
theorem row_85_2 : Rows 85 2 3 := single run_85_2_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_40_0 : PLift (cut 86 40 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_40_0 : cut 86 40 0 26 = true := vizMemCalc_run_86_40_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_40_1 : PLift (rest 86 40 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_40_1 : rest 86 40 26 = true := vizMemCalc_run_86_40_1.down
theorem row_86_40 : Rows 86 40 41 := single (bind run_86_40_0 run_86_40_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_78_0 : PLift (cut 87 78 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_78_0 : cut 87 78 0 24 = true := vizMemCalc_run_87_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_78_1 : PLift (rest 87 78 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_78_1 : rest 87 78 24 = true := vizMemCalc_run_87_78_1.down
theorem row_87_78 : Rows 87 78 79 := single (bind run_87_78_0 run_87_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_102_0 : PLift (rest 87 102 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_102_0 : rest 87 102 0 = true := vizMemCalc_run_87_102_0.down
theorem row_87_102 : Rows 87 102 103 := single run_87_102_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_5_0 : PLift (cut 88 5 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_5_0 : cut 88 5 0 29 = true := vizMemCalc_run_88_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_5_1 : PLift (rest 88 5 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_5_1 : rest 88 5 29 = true := vizMemCalc_run_88_5_1.down
theorem row_88_5 : Rows 88 5 6 := single (bind run_88_5_0 run_88_5_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_76_0 : PLift (cut 88 76 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_76_0 : cut 88 76 0 13 = true := vizMemCalc_run_88_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_76_1 : PLift (cut 88 76 13 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_76_1 : cut 88 76 13 1 = true := vizMemCalc_run_88_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_76_2 : PLift (cut 88 76 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_76_2 : cut 88 76 14 8 = true := vizMemCalc_run_88_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_76_3 : PLift (cut 88 76 22 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_76_3 : cut 88 76 22 2 = true := vizMemCalc_run_88_76_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_76_4 : PLift (rest 88 76 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_76_4 : rest 88 76 24 = true := vizMemCalc_run_88_76_4.down
theorem row_88_76 : Rows 88 76 77 := single (bind run_88_76_0 (bind run_88_76_1 (bind run_88_76_2 (bind run_88_76_3 run_88_76_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_37_0 : PLift (cut 89 37 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_37_0 : cut 89 37 0 18 = true := vizMemCalc_run_89_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_37_1 : PLift (cut 89 37 18 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_37_1 : cut 89 37 18 13 = true := vizMemCalc_run_89_37_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_37_2 : PLift (cut 89 37 31 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_37_2 : cut 89 37 31 1 = true := vizMemCalc_run_89_37_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_37_3 : PLift (rest 89 37 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_37_3 : rest 89 37 32 = true := vizMemCalc_run_89_37_3.down
theorem row_89_37 : Rows 89 37 38 := single (bind run_89_37_0 (bind run_89_37_1 (bind run_89_37_2 run_89_37_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_39_0 : PLift (cut 89 39 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_39_0 : cut 89 39 0 20 = true := vizMemCalc_run_89_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_39_1 : PLift (cut 89 39 20 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_39_1 : cut 89 39 20 13 = true := vizMemCalc_run_89_39_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_39_2 : PLift (rest 89 39 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_39_2 : rest 89 39 33 = true := vizMemCalc_run_89_39_2.down
theorem row_89_39 : Rows 89 39 40 := single (bind run_89_39_0 (bind run_89_39_1 run_89_39_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_91_0 : PLift (rest 89 91 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_91_0 : rest 89 91 0 = true := vizMemCalc_run_89_91_0.down
theorem row_89_91 : Rows 89 91 92 := single run_89_91_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_0 : PLift (cut 90 16 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_0 : cut 90 16 0 4 = true := vizMemCalc_run_90_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_1 : PLift (cut 90 16 4 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_1 : cut 90 16 4 8 = true := vizMemCalc_run_90_16_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_2 : PLift (cut 90 16 12 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_2 : cut 90 16 12 3 = true := vizMemCalc_run_90_16_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_3 : PLift (cut 90 16 15 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_3 : cut 90 16 15 2 = true := vizMemCalc_run_90_16_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_4 : PLift (cut 90 16 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_4 : cut 90 16 17 1 = true := vizMemCalc_run_90_16_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_5 : PLift (cut 90 16 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_16_5 : cut 90 16 18 8 = true := vizMemCalc_run_90_16_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_16_6 : PLift (rest 90 16 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_16_6 : rest 90 16 26 = true := vizMemCalc_run_90_16_6.down
theorem row_90_16 : Rows 90 16 17 := single (bind run_90_16_0 (bind run_90_16_1 (bind run_90_16_2 (bind run_90_16_3 (bind run_90_16_4 (bind run_90_16_5 run_90_16_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_13_0 : PLift (cut 97 13 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_13_0 : cut 97 13 0 10 = true := vizMemCalc_run_97_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_13_1 : PLift (rest 97 13 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_13_1 : rest 97 13 10 = true := vizMemCalc_run_97_13_1.down
theorem row_97_13 : Rows 97 13 14 := single (bind run_97_13_0 run_97_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_108_0 : PLift (cut 97 108 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_108_0 : cut 97 108 0 7 = true := vizMemCalc_run_97_108_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_108_1 : PLift (rest 97 108 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_108_1 : rest 97 108 7 = true := vizMemCalc_run_97_108_1.down
theorem row_97_108 : Rows 97 108 109 := single (bind run_97_108_0 run_97_108_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_105_0 : PLift (rest 98 105 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_105_0 : rest 98 105 0 = true := vizMemCalc_run_98_105_0.down
theorem row_98_105 : Rows 98 105 106 := single run_98_105_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_16_0 : PLift (rest 100 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_16_0 : rest 100 16 0 = true := vizMemCalc_run_100_16_0.down
theorem row_100_16 : Rows 100 16 17 := single run_100_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_46_0 : PLift (cut 102 46 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_46_0 : cut 102 46 0 3 = true := vizMemCalc_run_102_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_46_1 : PLift (cut 102 46 3 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_46_1 : cut 102 46 3 8 = true := vizMemCalc_run_102_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_46_2 : PLift (cut 102 46 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_46_2 : cut 102 46 11 6 = true := vizMemCalc_run_102_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_46_3 : PLift (cut 102 46 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_46_3 : cut 102 46 17 9 = true := vizMemCalc_run_102_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_46_4 : PLift (rest 102 46 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_46_4 : rest 102 46 26 = true := vizMemCalc_run_102_46_4.down
theorem row_102_46 : Rows 102 46 47 := single (bind run_102_46_0 (bind run_102_46_1 (bind run_102_46_2 (bind run_102_46_3 run_102_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_51_0 : PLift (cut 103 51 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_51_0 : cut 103 51 0 7 = true := vizMemCalc_run_103_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_51_1 : PLift (cut 103 51 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_51_1 : cut 103 51 7 5 = true := vizMemCalc_run_103_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_51_2 : PLift (cut 103 51 12 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_51_2 : cut 103 51 12 20 = true := vizMemCalc_run_103_51_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_51_3 : PLift (rest 103 51 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_51_3 : rest 103 51 32 = true := vizMemCalc_run_103_51_3.down
theorem row_103_51 : Rows 103 51 52 := single (bind run_103_51_0 (bind run_103_51_1 (bind run_103_51_2 run_103_51_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_98_0 : PLift (rest 103 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_98_0 : rest 103 98 0 = true := vizMemCalc_run_103_98_0.down
theorem row_103_98 : Rows 103 98 99 := single run_103_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_31_0 : PLift (cut 105 31 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_31_0 : cut 105 31 0 27 = true := vizMemCalc_run_105_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_31_1 : PLift (rest 105 31 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_31_1 : rest 105 31 27 = true := vizMemCalc_run_105_31_1.down
theorem row_105_31 : Rows 105 31 32 := single (bind run_105_31_0 run_105_31_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_110_10 : PLift (many 110 10 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_110_10 : many 110 10 3 = true := vizMemCalc_run_110_10.down
theorem row_110_10 : Rows 110 10 13 := block run_110_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_26_0 : PLift (cut 118 26 0 44 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_26_0 : cut 118 26 0 44 = true := vizMemCalc_run_118_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_26_1 : PLift (rest 118 26 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_26_1 : rest 118 26 44 = true := vizMemCalc_run_118_26_1.down
theorem row_118_26 : Rows 118 26 27 := single (bind run_118_26_0 run_118_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_81_0 : PLift (cut 118 81 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_81_0 : cut 118 81 0 16 = true := vizMemCalc_run_118_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_81_1 : PLift (cut 118 81 16 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_81_1 : cut 118 81 16 7 = true := vizMemCalc_run_118_81_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_81_2 : PLift (rest 118 81 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_81_2 : rest 118 81 23 = true := vizMemCalc_run_118_81_2.down
theorem row_118_81 : Rows 118 81 82 := single (bind run_118_81_0 (bind run_118_81_1 run_118_81_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_28_0 : PLift (cut 119 28 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_28_0 : cut 119 28 0 12 = true := vizMemCalc_run_119_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_28_1 : PLift (cut 119 28 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_28_1 : cut 119 28 12 12 = true := vizMemCalc_run_119_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_28_2 : PLift (cut 119 28 24 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_28_2 : cut 119 28 24 11 = true := vizMemCalc_run_119_28_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_28_3 : PLift (cut 119 28 35 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_28_3 : cut 119 28 35 8 = true := vizMemCalc_run_119_28_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_28_4 : PLift (rest 119 28 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_28_4 : rest 119 28 43 = true := vizMemCalc_run_119_28_4.down
theorem row_119_28 : Rows 119 28 29 := single (bind run_119_28_0 (bind run_119_28_1 (bind run_119_28_2 (bind run_119_28_3 run_119_28_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_101 : PLift (many 122 101 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_122_101 : many 122 101 2 = true := vizMemCalc_run_122_101.down
theorem row_122_101 : Rows 122 101 103 := block run_122_101

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_6_0 : PLift (rest 124 6 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_6_0 : rest 124 6 0 = true := vizMemCalc_run_124_6_0.down
theorem row_124_6 : Rows 124 6 7 := single run_124_6_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_8_0 : PLift (cut 124 8 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_8_0 : cut 124 8 0 4 = true := vizMemCalc_run_124_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_8_1 : PLift (cut 124 8 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_8_1 : cut 124 8 4 4 = true := vizMemCalc_run_124_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_8_2 : PLift (rest 124 8 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_8_2 : rest 124 8 8 = true := vizMemCalc_run_124_8_2.down
theorem row_124_8 : Rows 124 8 9 := single (bind run_124_8_0 (bind run_124_8_1 run_124_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_36_0 : PLift (cut 124 36 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_36_0 : cut 124 36 0 19 = true := vizMemCalc_run_124_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_36_1 : PLift (rest 124 36 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_36_1 : rest 124 36 19 = true := vizMemCalc_run_124_36_1.down
theorem row_124_36 : Rows 124 36 37 := single (bind run_124_36_0 run_124_36_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_57_0 : PLift (cut 124 57 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_57_0 : cut 124 57 0 2 = true := vizMemCalc_run_124_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_57_1 : PLift (cut 124 57 2 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_57_1 : cut 124 57 2 2 = true := vizMemCalc_run_124_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_57_2 : PLift (rest 124 57 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_57_2 : rest 124 57 4 = true := vizMemCalc_run_124_57_2.down
theorem row_124_57 : Rows 124 57 58 := single (bind run_124_57_0 (bind run_124_57_1 run_124_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_41_0 : PLift (cut 125 41 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_41_0 : cut 125 41 0 15 = true := vizMemCalc_run_125_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_41_1 : PLift (cut 125 41 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_41_1 : cut 125 41 15 14 = true := vizMemCalc_run_125_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_41_2 : PLift (rest 125 41 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_41_2 : rest 125 41 29 = true := vizMemCalc_run_125_41_2.down
theorem row_125_41 : Rows 125 41 42 := single (bind run_125_41_0 (bind run_125_41_1 run_125_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_78_0 : PLift (cut 125 78 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_78_0 : cut 125 78 0 11 = true := vizMemCalc_run_125_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_78_1 : PLift (rest 125 78 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_78_1 : rest 125 78 11 = true := vizMemCalc_run_125_78_1.down
theorem row_125_78 : Rows 125 78 79 := single (bind run_125_78_0 run_125_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_36 : PLift (many 126 36 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_126_36 : many 126 36 4 = true := vizMemCalc_run_126_36.down
theorem row_126_36 : Rows 126 36 40 := block run_126_36

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_18 : PLift (many 127 18 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_127_18 : many 127 18 2 = true := vizMemCalc_run_127_18.down
theorem row_127_18 : Rows 127 18 20 := block run_127_18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_38_0 : PLift (rest 127 38 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_38_0 : rest 127 38 0 = true := vizMemCalc_run_127_38_0.down
theorem row_127_38 : Rows 127 38 39 := single run_127_38_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_46_0 : PLift (cut 127 46 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_46_0 : cut 127 46 0 16 = true := vizMemCalc_run_127_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_46_1 : PLift (rest 127 46 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_46_1 : rest 127 46 16 = true := vizMemCalc_run_127_46_1.down
theorem row_127_46 : Rows 127 46 47 := single (bind run_127_46_0 run_127_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_63_0 : PLift (rest 127 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_63_0 : rest 127 63 0 = true := vizMemCalc_run_127_63_0.down
theorem row_127_63 : Rows 127 63 64 := single run_127_63_0


end KTen.SupportBatch
