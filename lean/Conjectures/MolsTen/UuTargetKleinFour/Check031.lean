import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_4_0 : PLift (rest 11 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_11_4_0 : rest 11 4 0 = true := vizMemCalc_run_11_4_0.down
theorem row_11_4 : Rows 11 4 5 := single run_11_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_21 : PLift (many 23 21 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_21 : many 23 21 2 = true := vizMemCalc_run_23_21.down
theorem row_23_21 : Rows 23 21 23 := block run_23_21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_26_51_0 : PLift (rest 26 51 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_26_51_0 : rest 26 51 0 = true := vizMemCalc_run_26_51_0.down
theorem row_26_51 : Rows 26 51 52 := single run_26_51_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_17_0 : PLift (cut 27 17 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_17_0 : cut 27 17 0 12 = true := vizMemCalc_run_27_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_17_1 : PLift (cut 27 17 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_17_1 : cut 27 17 12 10 = true := vizMemCalc_run_27_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_17_2 : PLift (cut 27 17 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_27_17_2 : cut 27 17 22 10 = true := vizMemCalc_run_27_17_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_17_3 : PLift (rest 27 17 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_27_17_3 : rest 27 17 32 = true := vizMemCalc_run_27_17_3.down
theorem row_27_17 : Rows 27 17 18 := single (bind run_27_17_0 (bind run_27_17_1 (bind run_27_17_2 run_27_17_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_0 : PLift (many 37 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_0 : many 37 0 3 = true := vizMemCalc_run_37_0.down
theorem row_37_0 : Rows 37 0 3 := block run_37_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_76_0 : PLift (cut 45 76 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_76_0 : cut 45 76 0 9 = true := vizMemCalc_run_45_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_76_1 : PLift (cut 45 76 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_76_1 : cut 45 76 9 5 = true := vizMemCalc_run_45_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_76_2 : PLift (cut 45 76 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_76_2 : cut 45 76 14 6 = true := vizMemCalc_run_45_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_76_3 : PLift (rest 45 76 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_76_3 : rest 45 76 20 = true := vizMemCalc_run_45_76_3.down
theorem row_45_76 : Rows 45 76 77 := single (bind run_45_76_0 (bind run_45_76_1 (bind run_45_76_2 run_45_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_84 : PLift (many 45 84 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_84 : many 45 84 4 = true := vizMemCalc_run_45_84.down
theorem row_45_84 : Rows 45 84 88 := block run_45_84

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_43_0 : PLift (cut 46 43 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_43_0 : cut 46 43 0 21 = true := vizMemCalc_run_46_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_43_1 : PLift (cut 46 43 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_43_1 : cut 46 43 21 5 = true := vizMemCalc_run_46_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_43_2 : PLift (rest 46 43 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_43_2 : rest 46 43 26 = true := vizMemCalc_run_46_43_2.down
theorem row_46_43 : Rows 46 43 44 := single (bind run_46_43_0 (bind run_46_43_1 run_46_43_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_48 : PLift (many 46 48 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_48 : many 46 48 2 = true := vizMemCalc_run_46_48.down
theorem row_46_48 : Rows 46 48 50 := block run_46_48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_79_0 : PLift (cut 46 79 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_79_0 : cut 46 79 0 7 = true := vizMemCalc_run_46_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_79_1 : PLift (cut 46 79 7 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_79_1 : cut 46 79 7 7 = true := vizMemCalc_run_46_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_79_2 : PLift (cut 46 79 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_79_2 : cut 46 79 14 5 = true := vizMemCalc_run_46_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_79_3 : PLift (rest 46 79 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_79_3 : rest 46 79 19 = true := vizMemCalc_run_46_79_3.down
theorem row_46_79 : Rows 46 79 80 := single (bind run_46_79_0 (bind run_46_79_1 (bind run_46_79_2 run_46_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_39_0 : PLift (cut 47 39 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_39_0 : cut 47 39 0 22 = true := vizMemCalc_run_47_39_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_39_1 : PLift (rest 47 39 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_39_1 : rest 47 39 22 = true := vizMemCalc_run_47_39_1.down
theorem row_47_39 : Rows 47 39 40 := single (bind run_47_39_0 run_47_39_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_50_0 : PLift (rest 47 50 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_50_0 : rest 47 50 0 = true := vizMemCalc_run_47_50_0.down
theorem row_47_50 : Rows 47 50 51 := single run_47_50_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_9_0 : PLift (rest 48 9 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_9_0 : rest 48 9 0 = true := vizMemCalc_run_48_9_0.down
theorem row_48_9 : Rows 48 9 10 := single run_48_9_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_121_0 : PLift (cut 49 121 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_121_0 : cut 49 121 0 7 = true := vizMemCalc_run_49_121_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_121_1 : PLift (rest 49 121 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_121_1 : rest 49 121 7 = true := vizMemCalc_run_49_121_1.down
theorem row_49_121 : Rows 49 121 122 := single (bind run_49_121_0 run_49_121_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_3_0 : PLift (rest 50 3 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_3_0 : rest 50 3 0 = true := vizMemCalc_run_50_3_0.down
theorem row_50_3 : Rows 50 3 4 := single run_50_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_0 : PLift (cut 50 56 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_0 : cut 50 56 0 4 = true := vizMemCalc_run_50_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_1 : PLift (cut 50 56 4 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_1 : cut 50 56 4 10 = true := vizMemCalc_run_50_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_2 : PLift (cut 50 56 14 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_2 : cut 50 56 14 2 = true := vizMemCalc_run_50_56_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_3 : PLift (cut 50 56 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_3 : cut 50 56 16 4 = true := vizMemCalc_run_50_56_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_4 : PLift (cut 50 56 20 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_4 : cut 50 56 20 10 = true := vizMemCalc_run_50_56_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_5 : PLift (cut 50 56 30 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_5 : cut 50 56 30 5 = true := vizMemCalc_run_50_56_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_6 : PLift (cut 50 56 35 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_6 : cut 50 56 35 1 = true := vizMemCalc_run_50_56_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_7 : PLift (cut 50 56 36 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_56_7 : cut 50 56 36 5 = true := vizMemCalc_run_50_56_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_56_8 : PLift (rest 50 56 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_56_8 : rest 50 56 41 = true := vizMemCalc_run_50_56_8.down
theorem row_50_56 : Rows 50 56 57 := single (bind run_50_56_0 (bind run_50_56_1 (bind run_50_56_2 (bind run_50_56_3 (bind run_50_56_4 (bind run_50_56_5 (bind run_50_56_6 (bind run_50_56_7 run_50_56_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_72_0 : PLift (cut 50 72 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_72_0 : cut 50 72 0 12 = true := vizMemCalc_run_50_72_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_72_1 : PLift (rest 50 72 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_72_1 : rest 50 72 12 = true := vizMemCalc_run_50_72_1.down
theorem row_50_72 : Rows 50 72 73 := single (bind run_50_72_0 run_50_72_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_41_0 : PLift (cut 51 41 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_41_0 : cut 51 41 0 29 = true := vizMemCalc_run_51_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_41_1 : PLift (rest 51 41 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_41_1 : rest 51 41 29 = true := vizMemCalc_run_51_41_1.down
theorem row_51_41 : Rows 51 41 42 := single (bind run_51_41_0 run_51_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_38_0 : PLift (cut 52 38 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_38_0 : cut 52 38 0 25 = true := vizMemCalc_run_52_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_38_1 : PLift (cut 52 38 25 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_38_1 : cut 52 38 25 18 = true := vizMemCalc_run_52_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_38_2 : PLift (rest 52 38 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_38_2 : rest 52 38 43 = true := vizMemCalc_run_52_38_2.down
theorem row_52_38 : Rows 52 38 39 := single (bind run_52_38_0 (bind run_52_38_1 run_52_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_53_0 : PLift (cut 52 53 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_53_0 : cut 52 53 0 22 = true := vizMemCalc_run_52_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_53_1 : PLift (cut 52 53 22 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_53_1 : cut 52 53 22 14 = true := vizMemCalc_run_52_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_53_2 : PLift (cut 52 53 36 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_53_2 : cut 52 53 36 2 = true := vizMemCalc_run_52_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_53_3 : PLift (cut 52 53 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_53_3 : cut 52 53 38 1 = true := vizMemCalc_run_52_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_53_4 : PLift (rest 52 53 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_53_4 : rest 52 53 39 = true := vizMemCalc_run_52_53_4.down
theorem row_52_53 : Rows 52 53 54 := single (bind run_52_53_0 (bind run_52_53_1 (bind run_52_53_2 (bind run_52_53_3 run_52_53_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_23_0 : PLift (cut 54 23 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_23_0 : cut 54 23 0 20 = true := vizMemCalc_run_54_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_23_1 : PLift (cut 54 23 20 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_23_1 : cut 54 23 20 2 = true := vizMemCalc_run_54_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_23_2 : PLift (rest 54 23 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_23_2 : rest 54 23 22 = true := vizMemCalc_run_54_23_2.down
theorem row_54_23 : Rows 54 23 24 := single (bind run_54_23_0 (bind run_54_23_1 run_54_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_43_0 : PLift (cut 54 43 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_43_0 : cut 54 43 0 15 = true := vizMemCalc_run_54_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_43_1 : PLift (cut 54 43 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_43_1 : cut 54 43 15 4 = true := vizMemCalc_run_54_43_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_43_2 : PLift (cut 54 43 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_43_2 : cut 54 43 19 5 = true := vizMemCalc_run_54_43_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_43_3 : PLift (rest 54 43 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_43_3 : rest 54 43 24 = true := vizMemCalc_run_54_43_3.down
theorem row_54_43 : Rows 54 43 44 := single (bind run_54_43_0 (bind run_54_43_1 (bind run_54_43_2 run_54_43_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_67 : PLift (many 54 67 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_67 : many 54 67 4 = true := vizMemCalc_run_54_67.down
theorem row_54_67 : Rows 54 67 71 := block run_54_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_33_0 : PLift (cut 58 33 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_33_0 : cut 58 33 0 18 = true := vizMemCalc_run_58_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_33_1 : PLift (cut 58 33 18 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_33_1 : cut 58 33 18 4 = true := vizMemCalc_run_58_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_33_2 : PLift (cut 58 33 22 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_33_2 : cut 58 33 22 4 = true := vizMemCalc_run_58_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_33_3 : PLift (cut 58 33 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_33_3 : cut 58 33 26 10 = true := vizMemCalc_run_58_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_33_4 : PLift (rest 58 33 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_33_4 : rest 58 33 36 = true := vizMemCalc_run_58_33_4.down
theorem row_58_33 : Rows 58 33 34 := single (bind run_58_33_0 (bind run_58_33_1 (bind run_58_33_2 (bind run_58_33_3 run_58_33_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_113_0 : PLift (cut 58 113 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_113_0 : cut 58 113 0 10 = true := vizMemCalc_run_58_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_113_1 : PLift (rest 58 113 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_113_1 : rest 58 113 10 = true := vizMemCalc_run_58_113_1.down
theorem row_58_113 : Rows 58 113 114 := single (bind run_58_113_0 run_58_113_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_41_0 : PLift (cut 59 41 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_41_0 : cut 59 41 0 25 = true := vizMemCalc_run_59_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_41_1 : PLift (cut 59 41 25 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_41_1 : cut 59 41 25 14 = true := vizMemCalc_run_59_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_41_2 : PLift (rest 59 41 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_41_2 : rest 59 41 39 = true := vizMemCalc_run_59_41_2.down
theorem row_59_41 : Rows 59 41 42 := single (bind run_59_41_0 (bind run_59_41_1 run_59_41_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_63_0 : PLift (rest 59 63 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_63_0 : rest 59 63 0 = true := vizMemCalc_run_59_63_0.down
theorem row_59_63 : Rows 59 63 64 := single run_59_63_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_35_0 : PLift (cut 67 35 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_35_0 : cut 67 35 0 5 = true := vizMemCalc_run_67_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_35_1 : PLift (rest 67 35 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_35_1 : rest 67 35 5 = true := vizMemCalc_run_67_35_1.down
theorem row_67_35 : Rows 67 35 36 := single (bind run_67_35_0 run_67_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_49_0 : PLift (rest 69 49 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_49_0 : rest 69 49 0 = true := vizMemCalc_run_69_49_0.down
theorem row_69_49 : Rows 69 49 50 := single run_69_49_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_80_0 : PLift (cut 70 80 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_70_80_0 : cut 70 80 0 11 = true := vizMemCalc_run_70_80_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_80_1 : PLift (rest 70 80 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_80_1 : rest 70 80 11 = true := vizMemCalc_run_70_80_1.down
theorem row_70_80 : Rows 70 80 81 := single (bind run_70_80_0 run_70_80_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_20_0 : PLift (rest 71 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_20_0 : rest 71 20 0 = true := vizMemCalc_run_71_20_0.down
theorem row_71_20 : Rows 71 20 21 := single run_71_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_81_0 : PLift (cut 71 81 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_81_0 : cut 71 81 0 18 = true := vizMemCalc_run_71_81_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_81_1 : PLift (rest 71 81 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_81_1 : rest 71 81 18 = true := vizMemCalc_run_71_81_1.down
theorem row_71_81 : Rows 71 81 82 := single (bind run_71_81_0 run_71_81_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_92 : PLift (many 71 92 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_71_92 : many 71 92 4 = true := vizMemCalc_run_71_92.down
theorem row_71_92 : Rows 71 92 96 := block run_71_92

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_43_0 : PLift (cut 72 43 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_43_0 : cut 72 43 0 15 = true := vizMemCalc_run_72_43_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_43_1 : PLift (rest 72 43 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_43_1 : rest 72 43 15 = true := vizMemCalc_run_72_43_1.down
theorem row_72_43 : Rows 72 43 44 := single (bind run_72_43_0 run_72_43_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_67 : PLift (many 72 67 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_67 : many 72 67 2 = true := vizMemCalc_run_72_67.down
theorem row_72_67 : Rows 72 67 69 := block run_72_67

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_88_0 : PLift (cut 72 88 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_88_0 : cut 72 88 0 8 = true := vizMemCalc_run_72_88_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_88_1 : PLift (cut 72 88 8 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_88_1 : cut 72 88 8 12 = true := vizMemCalc_run_72_88_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_88_2 : PLift (rest 72 88 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_88_2 : rest 72 88 20 = true := vizMemCalc_run_72_88_2.down
theorem row_72_88 : Rows 72 88 89 := single (bind run_72_88_0 (bind run_72_88_1 run_72_88_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_30_0 : PLift (cut 73 30 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_30_0 : cut 73 30 0 10 = true := vizMemCalc_run_73_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_30_1 : PLift (cut 73 30 10 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_30_1 : cut 73 30 10 10 = true := vizMemCalc_run_73_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_30_2 : PLift (cut 73 30 20 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_30_2 : cut 73 30 20 5 = true := vizMemCalc_run_73_30_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_30_3 : PLift (cut 73 30 25 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_30_3 : cut 73 30 25 12 = true := vizMemCalc_run_73_30_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_30_4 : PLift (rest 73 30 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_30_4 : rest 73 30 37 = true := vizMemCalc_run_73_30_4.down
theorem row_73_30 : Rows 73 30 31 := single (bind run_73_30_0 (bind run_73_30_1 (bind run_73_30_2 (bind run_73_30_3 run_73_30_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_69_0 : PLift (cut 74 69 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_69_0 : cut 74 69 0 15 = true := vizMemCalc_run_74_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_69_1 : PLift (cut 74 69 15 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_69_1 : cut 74 69 15 4 = true := vizMemCalc_run_74_69_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_69_2 : PLift (rest 74 69 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_69_2 : rest 74 69 19 = true := vizMemCalc_run_74_69_2.down
theorem row_74_69 : Rows 74 69 70 := single (bind run_74_69_0 (bind run_74_69_1 run_74_69_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_135_0 : PLift (cut 74 135 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_135_0 : cut 74 135 0 8 = true := vizMemCalc_run_74_135_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_135_1 : PLift (rest 74 135 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_135_1 : rest 74 135 8 = true := vizMemCalc_run_74_135_1.down
theorem row_74_135 : Rows 74 135 136 := single (bind run_74_135_0 run_74_135_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_0 : PLift (cut 75 36 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_36_0 : cut 75 36 0 11 = true := vizMemCalc_run_75_36_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_1 : PLift (cut 75 36 11 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_36_1 : cut 75 36 11 10 = true := vizMemCalc_run_75_36_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_2 : PLift (cut 75 36 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_36_2 : cut 75 36 21 4 = true := vizMemCalc_run_75_36_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_3 : PLift (cut 75 36 25 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_36_3 : cut 75 36 25 4 = true := vizMemCalc_run_75_36_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_4 : PLift (cut 75 36 29 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_36_4 : cut 75 36 29 3 = true := vizMemCalc_run_75_36_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_36_5 : PLift (rest 75 36 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_36_5 : rest 75 36 32 = true := vizMemCalc_run_75_36_5.down
theorem row_75_36 : Rows 75 36 37 := single (bind run_75_36_0 (bind run_75_36_1 (bind run_75_36_2 (bind run_75_36_3 (bind run_75_36_4 run_75_36_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_64_0 : PLift (rest 75 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_64_0 : rest 75 64 0 = true := vizMemCalc_run_75_64_0.down
theorem row_75_64 : Rows 75 64 65 := single run_75_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_3_0 : PLift (cut 76 3 0 40 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_3_0 : cut 76 3 0 40 = true := vizMemCalc_run_76_3_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_3_1 : PLift (rest 76 3 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_3_1 : rest 76 3 40 = true := vizMemCalc_run_76_3_1.down
theorem row_76_3 : Rows 76 3 4 := single (bind run_76_3_0 run_76_3_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_32_0 : PLift (rest 78 32 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_32_0 : rest 78 32 0 = true := vizMemCalc_run_78_32_0.down
theorem row_78_32 : Rows 78 32 33 := single run_78_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_35_0 : PLift (cut 80 35 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_35_0 : cut 80 35 0 35 = true := vizMemCalc_run_80_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_35_1 : PLift (rest 80 35 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_35_1 : rest 80 35 35 = true := vizMemCalc_run_80_35_1.down
theorem row_80_35 : Rows 80 35 36 := single (bind run_80_35_0 run_80_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_18_0 : PLift (rest 81 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_81_18_0 : rest 81 18 0 = true := vizMemCalc_run_81_18_0.down
theorem row_81_18 : Rows 81 18 19 := single run_81_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_44_0 : PLift (rest 82 44 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_44_0 : rest 82 44 0 = true := vizMemCalc_run_82_44_0.down
theorem row_82_44 : Rows 82 44 45 := single run_82_44_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_46_0 : PLift (cut 84 46 0 30 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_46_0 : cut 84 46 0 30 = true := vizMemCalc_run_84_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_46_1 : PLift (rest 84 46 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_46_1 : rest 84 46 30 = true := vizMemCalc_run_84_46_1.down
theorem row_84_46 : Rows 84 46 47 := single (bind run_84_46_0 run_84_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_45 : PLift (many 86 45 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_86_45 : many 86 45 2 = true := vizMemCalc_run_86_45.down
theorem row_86_45 : Rows 86 45 47 := block run_86_45

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_23_0 : PLift (cut 87 23 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_23_0 : cut 87 23 0 15 = true := vizMemCalc_run_87_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_23_1 : PLift (rest 87 23 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_23_1 : rest 87 23 15 = true := vizMemCalc_run_87_23_1.down
theorem row_87_23 : Rows 87 23 24 := single (bind run_87_23_0 run_87_23_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_32_0 : PLift (cut 87 32 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_32_0 : cut 87 32 0 28 = true := vizMemCalc_run_87_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_32_1 : PLift (rest 87 32 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_32_1 : rest 87 32 28 = true := vizMemCalc_run_87_32_1.down
theorem row_87_32 : Rows 87 32 33 := single (bind run_87_32_0 run_87_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_1_0 : PLift (cut 89 1 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_1_0 : cut 89 1 0 11 = true := vizMemCalc_run_89_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_1_1 : PLift (rest 89 1 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_1_1 : rest 89 1 11 = true := vizMemCalc_run_89_1_1.down
theorem row_89_1 : Rows 89 1 2 := single (bind run_89_1_0 run_89_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_18_0 : PLift (cut 89 18 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_18_0 : cut 89 18 0 6 = true := vizMemCalc_run_89_18_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_18_1 : PLift (cut 89 18 6 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_18_1 : cut 89 18 6 3 = true := vizMemCalc_run_89_18_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_18_2 : PLift (cut 89 18 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_18_2 : cut 89 18 9 2 = true := vizMemCalc_run_89_18_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_18_3 : PLift (rest 89 18 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_18_3 : rest 89 18 11 = true := vizMemCalc_run_89_18_3.down
theorem row_89_18 : Rows 89 18 19 := single (bind run_89_18_0 (bind run_89_18_1 (bind run_89_18_2 run_89_18_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_0 : PLift (cut 89 52 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_52_0 : cut 89 52 0 13 = true := vizMemCalc_run_89_52_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_1 : PLift (cut 89 52 13 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_52_1 : cut 89 52 13 13 = true := vizMemCalc_run_89_52_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_2 : PLift (cut 89 52 26 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_52_2 : cut 89 52 26 3 = true := vizMemCalc_run_89_52_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_3 : PLift (cut 89 52 29 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_52_3 : cut 89 52 29 1 = true := vizMemCalc_run_89_52_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_4 : PLift (cut 89 52 30 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_52_4 : cut 89 52 30 1 = true := vizMemCalc_run_89_52_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_52_5 : PLift (rest 89 52 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_52_5 : rest 89 52 31 = true := vizMemCalc_run_89_52_5.down
theorem row_89_52 : Rows 89 52 53 := single (bind run_89_52_0 (bind run_89_52_1 (bind run_89_52_2 (bind run_89_52_3 (bind run_89_52_4 run_89_52_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_41_0 : PLift (cut 90 41 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_41_0 : cut 90 41 0 28 = true := vizMemCalc_run_90_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_41_1 : PLift (cut 90 41 28 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_41_1 : cut 90 41 28 5 = true := vizMemCalc_run_90_41_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_41_2 : PLift (cut 90 41 33 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_41_2 : cut 90 41 33 4 = true := vizMemCalc_run_90_41_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_41_3 : PLift (rest 90 41 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_41_3 : rest 90 41 37 = true := vizMemCalc_run_90_41_3.down
theorem row_90_41 : Rows 90 41 42 := single (bind run_90_41_0 (bind run_90_41_1 (bind run_90_41_2 run_90_41_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_46_0 : PLift (cut 90 46 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_46_0 : cut 90 46 0 35 = true := vizMemCalc_run_90_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_46_1 : PLift (rest 90 46 35 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_46_1 : rest 90 46 35 = true := vizMemCalc_run_90_46_1.down
theorem row_90_46 : Rows 90 46 47 := single (bind run_90_46_0 run_90_46_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_82_0 : PLift (rest 90 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_82_0 : rest 90 82 0 = true := vizMemCalc_run_90_82_0.down
theorem row_90_82 : Rows 90 82 83 := single run_90_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_12_0 : PLift (cut 97 12 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_12_0 : cut 97 12 0 15 = true := vizMemCalc_run_97_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_12_1 : PLift (rest 97 12 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_12_1 : rest 97 12 15 = true := vizMemCalc_run_97_12_1.down
theorem row_97_12 : Rows 97 12 13 := single (bind run_97_12_0 run_97_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_26_0 : PLift (rest 97 26 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_26_0 : rest 97 26 0 = true := vizMemCalc_run_97_26_0.down
theorem row_97_26 : Rows 97 26 27 := single run_97_26_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_0_0 : PLift (rest 101 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_0_0 : rest 101 0 0 = true := vizMemCalc_run_101_0_0.down
theorem row_101_0 : Rows 101 0 1 := single run_101_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_34_0 : PLift (cut 102 34 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_34_0 : cut 102 34 0 17 = true := vizMemCalc_run_102_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_34_1 : PLift (cut 102 34 17 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_34_1 : cut 102 34 17 9 = true := vizMemCalc_run_102_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_34_2 : PLift (rest 102 34 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_34_2 : rest 102 34 26 = true := vizMemCalc_run_102_34_2.down
theorem row_102_34 : Rows 102 34 35 := single (bind run_102_34_0 (bind run_102_34_1 run_102_34_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_66_0 : PLift (cut 102 66 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_66_0 : cut 102 66 0 10 = true := vizMemCalc_run_102_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_66_1 : PLift (rest 102 66 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_66_1 : rest 102 66 10 = true := vizMemCalc_run_102_66_1.down
theorem row_102_66 : Rows 102 66 67 := single (bind run_102_66_0 run_102_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_44_0 : PLift (rest 103 44 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_44_0 : rest 103 44 0 = true := vizMemCalc_run_103_44_0.down
theorem row_103_44 : Rows 103 44 45 := single run_103_44_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_13_0 : PLift (cut 105 13 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_13_0 : cut 105 13 0 18 = true := vizMemCalc_run_105_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_13_1 : PLift (cut 105 13 18 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_13_1 : cut 105 13 18 14 = true := vizMemCalc_run_105_13_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_13_2 : PLift (rest 105 13 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_13_2 : rest 105 13 32 = true := vizMemCalc_run_105_13_2.down
theorem row_105_13 : Rows 105 13 14 := single (bind run_105_13_0 (bind run_105_13_1 run_105_13_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_108_8 : PLift (many 108 8 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_108_8 : many 108 8 7 = true := vizMemCalc_run_108_8.down
theorem row_108_8 : Rows 108 8 15 := block run_108_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_111_20 : PLift (many 111 20 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_111_20 : many 111 20 2 = true := vizMemCalc_run_111_20.down
theorem row_111_20 : Rows 111 20 22 := block run_111_20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_62_0 : PLift (cut 118 62 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_62_0 : cut 118 62 0 15 = true := vizMemCalc_run_118_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_62_1 : PLift (cut 118 62 15 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_62_1 : cut 118 62 15 29 = true := vizMemCalc_run_118_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_62_2 : PLift (rest 118 62 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_62_2 : rest 118 62 44 = true := vizMemCalc_run_118_62_2.down
theorem row_118_62 : Rows 118 62 63 := single (bind run_118_62_0 (bind run_118_62_1 run_118_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_86_0 : PLift (cut 118 86 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_86_0 : cut 118 86 0 15 = true := vizMemCalc_run_118_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_86_1 : PLift (cut 118 86 15 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_86_1 : cut 118 86 15 10 = true := vizMemCalc_run_118_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_86_2 : PLift (rest 118 86 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_86_2 : rest 118 86 25 = true := vizMemCalc_run_118_86_2.down
theorem row_118_86 : Rows 118 86 87 := single (bind run_118_86_0 (bind run_118_86_1 run_118_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_15_0 : PLift (cut 119 15 0 38 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_15_0 : cut 119 15 0 38 = true := vizMemCalc_run_119_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_15_1 : PLift (rest 119 15 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_15_1 : rest 119 15 38 = true := vizMemCalc_run_119_15_1.down
theorem row_119_15 : Rows 119 15 16 := single (bind run_119_15_0 run_119_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_17_0 : PLift (rest 122 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_17_0 : rest 122 17 0 = true := vizMemCalc_run_122_17_0.down
theorem row_122_17 : Rows 122 17 18 := single run_122_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_19_0 : PLift (rest 124 19 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_19_0 : rest 124 19 0 = true := vizMemCalc_run_124_19_0.down
theorem row_124_19 : Rows 124 19 20 := single run_124_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_66_0 : PLift (cut 124 66 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_66_0 : cut 124 66 0 11 = true := vizMemCalc_run_124_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_66_1 : PLift (rest 124 66 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_66_1 : rest 124 66 11 = true := vizMemCalc_run_124_66_1.down
theorem row_124_66 : Rows 124 66 67 := single (bind run_124_66_0 run_124_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_67_0 : PLift (cut 124 67 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_67_0 : cut 124 67 0 8 = true := vizMemCalc_run_124_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_67_1 : PLift (rest 124 67 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_67_1 : rest 124 67 8 = true := vizMemCalc_run_124_67_1.down
theorem row_124_67 : Rows 124 67 68 := single (bind run_124_67_0 run_124_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_15_0 : PLift (rest 125 15 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_15_0 : rest 125 15 0 = true := vizMemCalc_run_125_15_0.down
theorem row_125_15 : Rows 125 15 16 := single run_125_15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_95_0 : PLift (rest 125 95 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_95_0 : rest 125 95 0 = true := vizMemCalc_run_125_95_0.down
theorem row_125_95 : Rows 125 95 96 := single run_125_95_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_113_0 : PLift (cut 125 113 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_113_0 : cut 125 113 0 12 = true := vizMemCalc_run_125_113_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_113_1 : PLift (rest 125 113 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_113_1 : rest 125 113 12 = true := vizMemCalc_run_125_113_1.down
theorem row_125_113 : Rows 125 113 114 := single (bind run_125_113_0 run_125_113_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_30_0 : PLift (cut 126 30 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_126_30_0 : cut 126 30 0 12 = true := vizMemCalc_run_126_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_30_1 : PLift (rest 126 30 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_30_1 : rest 126 30 12 = true := vizMemCalc_run_126_30_1.down
theorem row_126_30 : Rows 126 30 31 := single (bind run_126_30_0 run_126_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_83_0 : PLift (cut 129 83 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_83_0 : cut 129 83 0 10 = true := vizMemCalc_run_129_83_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_83_1 : PLift (cut 129 83 10 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_83_1 : cut 129 83 10 12 = true := vizMemCalc_run_129_83_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_83_2 : PLift (rest 129 83 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_83_2 : rest 129 83 22 = true := vizMemCalc_run_129_83_2.down
theorem row_129_83 : Rows 129 83 84 := single (bind run_129_83_0 (bind run_129_83_1 run_129_83_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_130_30 : PLift (many 130 30 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_130_30 : many 130 30 4 = true := vizMemCalc_run_130_30.down
theorem row_130_30 : Rows 130 30 34 := block run_130_30


end KTen.SupportBatch
