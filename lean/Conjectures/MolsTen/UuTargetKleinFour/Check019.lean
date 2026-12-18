import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_0 : PLift (many 19 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_19_0 : many 19 0 3 = true := vizMemCalc_run_19_0.down
theorem row_19_0 : Rows 19 0 3 := block run_19_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_14 : PLift (many 25 14 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_25_14 : many 25 14 2 = true := vizMemCalc_run_25_14.down
theorem row_25_14 : Rows 25 14 16 := block run_25_14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_31_0 : PLift (cut 25 31 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_31_0 : cut 25 31 0 9 = true := vizMemCalc_run_25_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_31_1 : PLift (cut 25 31 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_31_1 : cut 25 31 9 2 = true := vizMemCalc_run_25_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_31_2 : PLift (cut 25 31 11 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_31_2 : cut 25 31 11 1 = true := vizMemCalc_run_25_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_31_3 : PLift (cut 25 31 12 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_25_31_3 : cut 25 31 12 13 = true := vizMemCalc_run_25_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_25_31_4 : PLift (rest 25 31 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_25_31_4 : rest 25 31 25 = true := vizMemCalc_run_25_31_4.down
theorem row_25_31 : Rows 25 31 32 := single (bind run_25_31_0 (bind run_25_31_1 (bind run_25_31_2 (bind run_25_31_3 run_25_31_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_27_8 : PLift (many 27 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_27_8 : many 27 8 2 = true := vizMemCalc_run_27_8.down
theorem row_27_8 : Rows 27 8 10 := block run_27_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_43_13 : PLift (many 43 13 5 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_43_13 : many 43 13 5 = true := vizMemCalc_run_43_13.down
theorem row_43_13 : Rows 43 13 18 := block run_43_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_48_0 : PLift (cut 45 48 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_48_0 : cut 45 48 0 22 = true := vizMemCalc_run_45_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_48_1 : PLift (rest 45 48 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_48_1 : rest 45 48 22 = true := vizMemCalc_run_45_48_1.down
theorem row_45_48 : Rows 45 48 49 := single (bind run_45_48_0 run_45_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_61_0 : PLift (cut 45 61 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_61_0 : cut 45 61 0 9 = true := vizMemCalc_run_45_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_61_1 : PLift (cut 45 61 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_61_1 : cut 45 61 9 10 = true := vizMemCalc_run_45_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_61_2 : PLift (rest 45 61 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_61_2 : rest 45 61 19 = true := vizMemCalc_run_45_61_2.down
theorem row_45_61 : Rows 45 61 62 := single (bind run_45_61_0 (bind run_45_61_1 run_45_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_17_0 : PLift (rest 46 17 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_17_0 : rest 46 17 0 = true := vizMemCalc_run_46_17_0.down
theorem row_46_17 : Rows 46 17 18 := single run_46_17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_101_0 : PLift (cut 46 101 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_101_0 : cut 46 101 0 7 = true := vizMemCalc_run_46_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_101_1 : PLift (rest 46 101 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_101_1 : rest 46 101 7 = true := vizMemCalc_run_46_101_1.down
theorem row_46_101 : Rows 46 101 102 := single (bind run_46_101_0 run_46_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_95 : PLift (many 47 95 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_95 : many 47 95 2 = true := vizMemCalc_run_47_95.down
theorem row_47_95 : Rows 47 95 97 := block run_47_95

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_98 : PLift (many 47 98 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_98 : many 47 98 3 = true := vizMemCalc_run_47_98.down
theorem row_47_98 : Rows 47 98 101 := block run_47_98

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_33_0 : PLift (rest 48 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_33_0 : rest 48 33 0 = true := vizMemCalc_run_48_33_0.down
theorem row_48_33 : Rows 48 33 34 := single run_48_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_8_0 : PLift (rest 49 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_8_0 : rest 49 8 0 = true := vizMemCalc_run_49_8_0.down
theorem row_49_8 : Rows 49 8 9 := single run_49_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_50_0 : PLift (cut 49 50 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_50_0 : cut 49 50 0 25 = true := vizMemCalc_run_49_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_50_1 : PLift (rest 49 50 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_50_1 : rest 49 50 25 = true := vizMemCalc_run_49_50_1.down
theorem row_49_50 : Rows 49 50 51 := single (bind run_49_50_0 run_49_50_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_24_0 : PLift (cut 51 24 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_24_0 : cut 51 24 0 9 = true := vizMemCalc_run_51_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_24_1 : PLift (cut 51 24 9 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_24_1 : cut 51 24 9 10 = true := vizMemCalc_run_51_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_24_2 : PLift (cut 51 24 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_24_2 : cut 51 24 19 6 = true := vizMemCalc_run_51_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_24_3 : PLift (rest 51 24 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_24_3 : rest 51 24 25 = true := vizMemCalc_run_51_24_3.down
theorem row_51_24 : Rows 51 24 25 := single (bind run_51_24_0 (bind run_51_24_1 (bind run_51_24_2 run_51_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_38 : PLift (many 51 38 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_51_38 : many 51 38 2 = true := vizMemCalc_run_51_38.down
theorem row_51_38 : Rows 51 38 40 := block run_51_38

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_53_0 : PLift (cut 51 53 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_53_0 : cut 51 53 0 21 = true := vizMemCalc_run_51_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_53_1 : PLift (cut 51 53 21 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_53_1 : cut 51 53 21 1 = true := vizMemCalc_run_51_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_53_2 : PLift (cut 51 53 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_53_2 : cut 51 53 22 11 = true := vizMemCalc_run_51_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_53_3 : PLift (rest 51 53 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_53_3 : rest 51 53 33 = true := vizMemCalc_run_51_53_3.down
theorem row_51_53 : Rows 51 53 54 := single (bind run_51_53_0 (bind run_51_53_1 (bind run_51_53_2 run_51_53_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_82_0 : PLift (cut 51 82 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_82_0 : cut 51 82 0 8 = true := vizMemCalc_run_51_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_82_1 : PLift (cut 51 82 8 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_82_1 : cut 51 82 8 7 = true := vizMemCalc_run_51_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_82_2 : PLift (cut 51 82 15 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_82_2 : cut 51 82 15 6 = true := vizMemCalc_run_51_82_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_82_3 : PLift (rest 51 82 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_82_3 : rest 51 82 21 = true := vizMemCalc_run_51_82_3.down
theorem row_51_82 : Rows 51 82 83 := single (bind run_51_82_0 (bind run_51_82_1 (bind run_51_82_2 run_51_82_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_126_0 : PLift (cut 52 126 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_126_0 : cut 52 126 0 11 = true := vizMemCalc_run_52_126_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_126_1 : PLift (rest 52 126 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_126_1 : rest 52 126 11 = true := vizMemCalc_run_52_126_1.down
theorem row_52_126 : Rows 52 126 127 := single (bind run_52_126_0 run_52_126_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_5 : PLift (many 54 5 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_5 : many 54 5 3 = true := vizMemCalc_run_54_5.down
theorem row_54_5 : Rows 54 5 8 := block run_54_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_61_0 : PLift (cut 54 61 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_61_0 : cut 54 61 0 18 = true := vizMemCalc_run_54_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_61_1 : PLift (cut 54 61 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_61_1 : cut 54 61 18 11 = true := vizMemCalc_run_54_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_61_2 : PLift (rest 54 61 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_61_2 : rest 54 61 29 = true := vizMemCalc_run_54_61_2.down
theorem row_54_61 : Rows 54 61 62 := single (bind run_54_61_0 (bind run_54_61_1 run_54_61_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_75_0 : PLift (rest 54 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_75_0 : rest 54 75 0 = true := vizMemCalc_run_54_75_0.down
theorem row_54_75 : Rows 54 75 76 := single run_54_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_53_0 : PLift (cut 58 53 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_53_0 : cut 58 53 0 20 = true := vizMemCalc_run_58_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_53_1 : PLift (cut 58 53 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_53_1 : cut 58 53 20 11 = true := vizMemCalc_run_58_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_53_2 : PLift (rest 58 53 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_53_2 : rest 58 53 31 = true := vizMemCalc_run_58_53_2.down
theorem row_58_53 : Rows 58 53 54 := single (bind run_58_53_0 (bind run_58_53_1 run_58_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_0_0 : PLift (rest 59 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_0_0 : rest 59 0 0 = true := vizMemCalc_run_59_0_0.down
theorem row_59_0 : Rows 59 0 1 := single run_59_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_49_0 : PLift (cut 59 49 0 46 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_49_0 : cut 59 49 0 46 = true := vizMemCalc_run_59_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_49_1 : PLift (rest 59 49 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_49_1 : rest 59 49 46 = true := vizMemCalc_run_59_49_1.down
theorem row_59_49 : Rows 59 49 50 := single (bind run_59_49_0 run_59_49_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_60_0 : PLift (cut 59 60 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_60_0 : cut 59 60 0 19 = true := vizMemCalc_run_59_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_60_1 : PLift (cut 59 60 19 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_60_1 : cut 59 60 19 7 = true := vizMemCalc_run_59_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_60_2 : PLift (cut 59 60 26 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_60_2 : cut 59 60 26 9 = true := vizMemCalc_run_59_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_60_3 : PLift (cut 59 60 35 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_60_3 : cut 59 60 35 7 = true := vizMemCalc_run_59_60_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_60_4 : PLift (rest 59 60 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_60_4 : rest 59 60 42 = true := vizMemCalc_run_59_60_4.down
theorem row_59_60 : Rows 59 60 61 := single (bind run_59_60_0 (bind run_59_60_1 (bind run_59_60_2 (bind run_59_60_3 run_59_60_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_90_0 : PLift (cut 59 90 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_90_0 : cut 59 90 0 11 = true := vizMemCalc_run_59_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_90_1 : PLift (cut 59 90 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_90_1 : cut 59 90 11 11 = true := vizMemCalc_run_59_90_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_90_2 : PLift (rest 59 90 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_90_2 : rest 59 90 22 = true := vizMemCalc_run_59_90_2.down
theorem row_59_90 : Rows 59 90 91 := single (bind run_59_90_0 (bind run_59_90_1 run_59_90_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_64_12 : PLift (many 64 12 9 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_64_12 : many 64 12 9 = true := vizMemCalc_run_64_12.down
theorem row_64_12 : Rows 64 12 21 := block run_64_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_15 : PLift (many 66 15 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_15 : many 66 15 2 = true := vizMemCalc_run_66_15.down
theorem row_66_15 : Rows 66 15 17 := block run_66_15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_26 : PLift (many 66 26 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_26 : many 66 26 2 = true := vizMemCalc_run_66_26.down
theorem row_66_26 : Rows 66 26 28 := block run_66_26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_65_0 : PLift (cut 67 65 0 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_67_65_0 : cut 67 65 0 1 = true := vizMemCalc_run_67_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_65_1 : PLift (rest 67 65 1 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_67_65_1 : rest 67 65 1 = true := vizMemCalc_run_67_65_1.down
theorem row_67_65 : Rows 67 65 66 := single (bind run_67_65_0 run_67_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_10_0 : PLift (rest 70 10 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_10_0 : rest 70 10 0 = true := vizMemCalc_run_70_10_0.down
theorem row_70_10 : Rows 70 10 11 := single run_70_10_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_25_0 : PLift (cut 71 25 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_25_0 : cut 71 25 0 14 = true := vizMemCalc_run_71_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_25_1 : PLift (rest 71 25 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_25_1 : rest 71 25 14 = true := vizMemCalc_run_71_25_1.down
theorem row_71_25 : Rows 71 25 26 := single (bind run_71_25_0 run_71_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_107_0 : PLift (cut 71 107 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_107_0 : cut 71 107 0 7 = true := vizMemCalc_run_71_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_107_1 : PLift (rest 71 107 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_107_1 : rest 71 107 7 = true := vizMemCalc_run_71_107_1.down
theorem row_71_107 : Rows 71 107 108 := single (bind run_71_107_0 run_71_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_65_0 : PLift (cut 73 65 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_65_0 : cut 73 65 0 16 = true := vizMemCalc_run_73_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_65_1 : PLift (rest 73 65 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_65_1 : rest 73 65 16 = true := vizMemCalc_run_73_65_1.down
theorem row_73_65 : Rows 73 65 66 := single (bind run_73_65_0 run_73_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_106_0 : PLift (cut 74 106 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_106_0 : cut 74 106 0 5 = true := vizMemCalc_run_74_106_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_106_1 : PLift (cut 74 106 5 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_106_1 : cut 74 106 5 2 = true := vizMemCalc_run_74_106_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_106_2 : PLift (rest 74 106 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_106_2 : rest 74 106 7 = true := vizMemCalc_run_74_106_2.down
theorem row_74_106 : Rows 74 106 107 := single (bind run_74_106_0 (bind run_74_106_1 run_74_106_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_20_0 : PLift (rest 75 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_20_0 : rest 75 20 0 = true := vizMemCalc_run_75_20_0.down
theorem row_75_20 : Rows 75 20 21 := single run_75_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_24_0 : PLift (cut 75 24 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_24_0 : cut 75 24 0 32 = true := vizMemCalc_run_75_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_24_1 : PLift (rest 75 24 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_24_1 : rest 75 24 32 = true := vizMemCalc_run_75_24_1.down
theorem row_75_24 : Rows 75 24 25 := single (bind run_75_24_0 run_75_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_89_0 : PLift (cut 75 89 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_89_0 : cut 75 89 0 16 = true := vizMemCalc_run_75_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_89_1 : PLift (cut 75 89 16 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_89_1 : cut 75 89 16 3 = true := vizMemCalc_run_75_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_89_2 : PLift (rest 75 89 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_89_2 : rest 75 89 19 = true := vizMemCalc_run_75_89_2.down
theorem row_75_89 : Rows 75 89 90 := single (bind run_75_89_0 (bind run_75_89_1 run_75_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_137_0 : PLift (cut 76 137 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_137_0 : cut 76 137 0 9 = true := vizMemCalc_run_76_137_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_137_1 : PLift (rest 76 137 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_137_1 : rest 76 137 9 = true := vizMemCalc_run_76_137_1.down
theorem row_76_137 : Rows 76 137 138 := single (bind run_76_137_0 run_76_137_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_16 : PLift (many 79 16 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_16 : many 79 16 3 = true := vizMemCalc_run_79_16.down
theorem row_79_16 : Rows 79 16 19 := block run_79_16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_45_0 : PLift (cut 80 45 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_45_0 : cut 80 45 0 13 = true := vizMemCalc_run_80_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_45_1 : PLift (cut 80 45 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_45_1 : cut 80 45 13 5 = true := vizMemCalc_run_80_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_45_2 : PLift (cut 80 45 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_45_2 : cut 80 45 18 11 = true := vizMemCalc_run_80_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_45_3 : PLift (rest 80 45 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_45_3 : rest 80 45 29 = true := vizMemCalc_run_80_45_3.down
theorem row_80_45 : Rows 80 45 46 := single (bind run_80_45_0 (bind run_80_45_1 (bind run_80_45_2 run_80_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_93 : PLift (many 80 93 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_93 : many 80 93 3 = true := vizMemCalc_run_80_93.down
theorem row_80_93 : Rows 80 93 96 := block run_80_93

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_89_0 : PLift (rest 82 89 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_89_0 : rest 82 89 0 = true := vizMemCalc_run_82_89_0.down
theorem row_82_89 : Rows 82 89 90 := single run_82_89_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_74 : PLift (many 84 74 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_74 : many 84 74 2 = true := vizMemCalc_run_84_74.down
theorem row_84_74 : Rows 84 74 76 := block run_84_74

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_35_0 : PLift (cut 86 35 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_35_0 : cut 86 35 0 17 = true := vizMemCalc_run_86_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_35_1 : PLift (rest 86 35 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_35_1 : rest 86 35 17 = true := vizMemCalc_run_86_35_1.down
theorem row_86_35 : Rows 86 35 36 := single (bind run_86_35_0 run_86_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_16_0 : PLift (rest 87 16 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_16_0 : rest 87 16 0 = true := vizMemCalc_run_87_16_0.down
theorem row_87_16 : Rows 87 16 17 := single run_87_16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_22_0 : PLift (rest 87 22 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_22_0 : rest 87 22 0 = true := vizMemCalc_run_87_22_0.down
theorem row_87_22 : Rows 87 22 23 := single run_87_22_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_95_0 : PLift (cut 87 95 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_95_0 : cut 87 95 0 8 = true := vizMemCalc_run_87_95_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_95_1 : PLift (rest 87 95 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_95_1 : rest 87 95 8 = true := vizMemCalc_run_87_95_1.down
theorem row_87_95 : Rows 87 95 96 := single (bind run_87_95_0 run_87_95_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_11_0 : PLift (cut 88 11 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_11_0 : cut 88 11 0 13 = true := vizMemCalc_run_88_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_11_1 : PLift (cut 88 11 13 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_11_1 : cut 88 11 13 10 = true := vizMemCalc_run_88_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_11_2 : PLift (rest 88 11 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_11_2 : rest 88 11 23 = true := vizMemCalc_run_88_11_2.down
theorem row_88_11 : Rows 88 11 12 := single (bind run_88_11_0 (bind run_88_11_1 run_88_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_26_0 : PLift (cut 89 26 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_26_0 : cut 89 26 0 16 = true := vizMemCalc_run_89_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_26_1 : PLift (cut 89 26 16 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_26_1 : cut 89 26 16 1 = true := vizMemCalc_run_89_26_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_26_2 : PLift (cut 89 26 17 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_26_2 : cut 89 26 17 8 = true := vizMemCalc_run_89_26_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_26_3 : PLift (cut 89 26 25 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_26_3 : cut 89 26 25 1 = true := vizMemCalc_run_89_26_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_26_4 : PLift (rest 89 26 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_26_4 : rest 89 26 26 = true := vizMemCalc_run_89_26_4.down
theorem row_89_26 : Rows 89 26 27 := single (bind run_89_26_0 (bind run_89_26_1 (bind run_89_26_2 (bind run_89_26_3 run_89_26_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_28_0 : PLift (cut 89 28 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_28_0 : cut 89 28 0 20 = true := vizMemCalc_run_89_28_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_28_1 : PLift (cut 89 28 20 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_28_1 : cut 89 28 20 11 = true := vizMemCalc_run_89_28_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_28_2 : PLift (rest 89 28 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_28_2 : rest 89 28 31 = true := vizMemCalc_run_89_28_2.down
theorem row_89_28 : Rows 89 28 29 := single (bind run_89_28_0 (bind run_89_28_1 run_89_28_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_0 : PLift (cut 90 29 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_29_0 : cut 90 29 0 14 = true := vizMemCalc_run_90_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_1 : PLift (cut 90 29 14 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_29_1 : cut 90 29 14 12 = true := vizMemCalc_run_90_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_2 : PLift (cut 90 29 26 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_29_2 : cut 90 29 26 4 = true := vizMemCalc_run_90_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_3 : PLift (cut 90 29 30 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_29_3 : cut 90 29 30 10 = true := vizMemCalc_run_90_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_4 : PLift (cut 90 29 40 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_29_4 : cut 90 29 40 3 = true := vizMemCalc_run_90_29_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_29_5 : PLift (rest 90 29 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_29_5 : rest 90 29 43 = true := vizMemCalc_run_90_29_5.down
theorem row_90_29 : Rows 90 29 30 := single (bind run_90_29_0 (bind run_90_29_1 (bind run_90_29_2 (bind run_90_29_3 (bind run_90_29_4 run_90_29_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_0 : PLift (cut 90 48 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_0 : cut 90 48 0 8 = true := vizMemCalc_run_90_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_1 : PLift (cut 90 48 8 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_1 : cut 90 48 8 3 = true := vizMemCalc_run_90_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_2 : PLift (cut 90 48 11 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_2 : cut 90 48 11 6 = true := vizMemCalc_run_90_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_3 : PLift (cut 90 48 17 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_3 : cut 90 48 17 2 = true := vizMemCalc_run_90_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_4 : PLift (cut 90 48 19 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_4 : cut 90 48 19 4 = true := vizMemCalc_run_90_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_5 : PLift (cut 90 48 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_5 : cut 90 48 23 3 = true := vizMemCalc_run_90_48_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_6 : PLift (cut 90 48 26 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_6 : cut 90 48 26 6 = true := vizMemCalc_run_90_48_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_7 : PLift (cut 90 48 32 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_48_7 : cut 90 48 32 5 = true := vizMemCalc_run_90_48_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_48_8 : PLift (rest 90 48 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_48_8 : rest 90 48 37 = true := vizMemCalc_run_90_48_8.down
theorem row_90_48 : Rows 90 48 49 := single (bind run_90_48_0 (bind run_90_48_1 (bind run_90_48_2 (bind run_90_48_3 (bind run_90_48_4 (bind run_90_48_5 (bind run_90_48_6 (bind run_90_48_7 run_90_48_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_57_0 : PLift (cut 90 57 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_57_0 : cut 90 57 0 25 = true := vizMemCalc_run_90_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_57_1 : PLift (cut 90 57 25 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_57_1 : cut 90 57 25 11 = true := vizMemCalc_run_90_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_57_2 : PLift (rest 90 57 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_57_2 : rest 90 57 36 = true := vizMemCalc_run_90_57_2.down
theorem row_90_57 : Rows 90 57 58 := single (bind run_90_57_0 (bind run_90_57_1 run_90_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_59_0 : PLift (cut 90 59 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_59_0 : cut 90 59 0 37 = true := vizMemCalc_run_90_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_59_1 : PLift (cut 90 59 37 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_59_1 : cut 90 59 37 8 = true := vizMemCalc_run_90_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_59_2 : PLift (rest 90 59 45 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_59_2 : rest 90 59 45 = true := vizMemCalc_run_90_59_2.down
theorem row_90_59 : Rows 90 59 60 := single (bind run_90_59_0 (bind run_90_59_1 run_90_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_76_0 : PLift (cut 90 76 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_76_0 : cut 90 76 0 15 = true := vizMemCalc_run_90_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_76_1 : PLift (rest 90 76 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_76_1 : rest 90 76 15 = true := vizMemCalc_run_90_76_1.down
theorem row_90_76 : Rows 90 76 77 := single (bind run_90_76_0 run_90_76_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_7_0 : PLift (cut 97 7 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_97_7_0 : cut 97 7 0 20 = true := vizMemCalc_run_97_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_7_1 : PLift (rest 97 7 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_7_1 : rest 97 7 20 = true := vizMemCalc_run_97_7_1.down
theorem row_97_7 : Rows 97 7 8 := single (bind run_97_7_0 run_97_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_22_0 : PLift (cut 98 22 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_22_0 : cut 98 22 0 22 = true := vizMemCalc_run_98_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_22_1 : PLift (rest 98 22 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_22_1 : rest 98 22 22 = true := vizMemCalc_run_98_22_1.down
theorem row_98_22 : Rows 98 22 23 := single (bind run_98_22_0 run_98_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_24_0 : PLift (cut 98 24 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_24_0 : cut 98 24 0 15 = true := vizMemCalc_run_98_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_24_1 : PLift (cut 98 24 15 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_24_1 : cut 98 24 15 14 = true := vizMemCalc_run_98_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_24_2 : PLift (rest 98 24 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_24_2 : rest 98 24 29 = true := vizMemCalc_run_98_24_2.down
theorem row_98_24 : Rows 98 24 25 := single (bind run_98_24_0 (bind run_98_24_1 run_98_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_65_0 : PLift (rest 98 65 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_65_0 : rest 98 65 0 = true := vizMemCalc_run_98_65_0.down
theorem row_98_65 : Rows 98 65 66 := single run_98_65_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_3 : PLift (many 101 3 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_3 : many 101 3 2 = true := vizMemCalc_run_101_3.down
theorem row_101_3 : Rows 101 3 5 := block run_101_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_5 : PLift (many 101 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_5 : many 101 5 2 = true := vizMemCalc_run_101_5.down
theorem row_101_5 : Rows 101 5 7 := block run_101_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_33_0 : PLift (rest 101 33 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_33_0 : rest 101 33 0 = true := vizMemCalc_run_101_33_0.down
theorem row_101_33 : Rows 101 33 34 := single run_101_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_0 : PLift (cut 102 48 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_48_0 : cut 102 48 0 9 = true := vizMemCalc_run_102_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_1 : PLift (cut 102 48 9 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_48_1 : cut 102 48 9 5 = true := vizMemCalc_run_102_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_2 : PLift (cut 102 48 14 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_48_2 : cut 102 48 14 11 = true := vizMemCalc_run_102_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_3 : PLift (cut 102 48 25 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_48_3 : cut 102 48 25 2 = true := vizMemCalc_run_102_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_4 : PLift (cut 102 48 27 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_48_4 : cut 102 48 27 4 = true := vizMemCalc_run_102_48_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_48_5 : PLift (rest 102 48 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_48_5 : rest 102 48 31 = true := vizMemCalc_run_102_48_5.down
theorem row_102_48 : Rows 102 48 49 := single (bind run_102_48_0 (bind run_102_48_1 (bind run_102_48_2 (bind run_102_48_3 (bind run_102_48_4 run_102_48_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_56_0 : PLift (cut 102 56 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_56_0 : cut 102 56 0 24 = true := vizMemCalc_run_102_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_56_1 : PLift (cut 102 56 24 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_56_1 : cut 102 56 24 16 = true := vizMemCalc_run_102_56_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_56_2 : PLift (rest 102 56 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_56_2 : rest 102 56 40 = true := vizMemCalc_run_102_56_2.down
theorem row_102_56 : Rows 102 56 57 := single (bind run_102_56_0 (bind run_102_56_1 run_102_56_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_101_0 : PLift (rest 102 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_101_0 : rest 102 101 0 = true := vizMemCalc_run_102_101_0.down
theorem row_102_101 : Rows 102 101 102 := single run_102_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_8_0 : PLift (cut 103 8 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_8_0 : cut 103 8 0 2 = true := vizMemCalc_run_103_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_8_1 : PLift (cut 103 8 2 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_8_1 : cut 103 8 2 9 = true := vizMemCalc_run_103_8_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_8_2 : PLift (rest 103 8 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_8_2 : rest 103 8 11 = true := vizMemCalc_run_103_8_2.down
theorem row_103_8 : Rows 103 8 9 := single (bind run_103_8_0 (bind run_103_8_1 run_103_8_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_56_0 : PLift (cut 103 56 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_56_0 : cut 103 56 0 36 = true := vizMemCalc_run_103_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_56_1 : PLift (rest 103 56 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_56_1 : rest 103 56 36 = true := vizMemCalc_run_103_56_1.down
theorem row_103_56 : Rows 103 56 57 := single (bind run_103_56_0 run_103_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_76_0 : PLift (cut 118 76 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_76_0 : cut 118 76 0 8 = true := vizMemCalc_run_118_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_76_1 : PLift (cut 118 76 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_76_1 : cut 118 76 8 2 = true := vizMemCalc_run_118_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_76_2 : PLift (cut 118 76 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_76_2 : cut 118 76 10 9 = true := vizMemCalc_run_118_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_76_3 : PLift (rest 118 76 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_76_3 : rest 118 76 19 = true := vizMemCalc_run_118_76_3.down
theorem row_118_76 : Rows 118 76 77 := single (bind run_118_76_0 (bind run_118_76_1 (bind run_118_76_2 run_118_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_13_0 : PLift (cut 119 13 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_13_0 : cut 119 13 0 23 = true := vizMemCalc_run_119_13_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_13_1 : PLift (rest 119 13 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_13_1 : rest 119 13 23 = true := vizMemCalc_run_119_13_1.down
theorem row_119_13 : Rows 119 13 14 := single (bind run_119_13_0 run_119_13_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_115_0 : PLift (cut 119 115 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_115_0 : cut 119 115 0 11 = true := vizMemCalc_run_119_115_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_115_1 : PLift (rest 119 115 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_115_1 : rest 119 115 11 = true := vizMemCalc_run_119_115_1.down
theorem row_119_115 : Rows 119 115 116 := single (bind run_119_115_0 run_119_115_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_7_0 : PLift (rest 122 7 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_7_0 : rest 122 7 0 = true := vizMemCalc_run_122_7_0.down
theorem row_122_7 : Rows 122 7 8 := single run_122_7_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_59_0 : PLift (rest 122 59 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_59_0 : rest 122 59 0 = true := vizMemCalc_run_122_59_0.down
theorem row_122_59 : Rows 122 59 60 := single run_122_59_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_4_0 : PLift (cut 125 4 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_4_0 : cut 125 4 0 20 = true := vizMemCalc_run_125_4_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_4_1 : PLift (rest 125 4 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_4_1 : rest 125 4 20 = true := vizMemCalc_run_125_4_1.down
theorem row_125_4 : Rows 125 4 5 := single (bind run_125_4_0 run_125_4_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_58_0 : PLift (cut 125 58 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_58_0 : cut 125 58 0 28 = true := vizMemCalc_run_125_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_58_1 : PLift (rest 125 58 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_58_1 : rest 125 58 28 = true := vizMemCalc_run_125_58_1.down
theorem row_125_58 : Rows 125 58 59 := single (bind run_125_58_0 run_125_58_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_12_0 : PLift (cut 127 12 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_12_0 : cut 127 12 0 5 = true := vizMemCalc_run_127_12_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_12_1 : PLift (rest 127 12 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_12_1 : rest 127 12 5 = true := vizMemCalc_run_127_12_1.down
theorem row_127_12 : Rows 127 12 13 := single (bind run_127_12_0 run_127_12_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_105_0 : PLift (cut 129 105 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_105_0 : cut 129 105 0 9 = true := vizMemCalc_run_129_105_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_105_1 : PLift (rest 129 105 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_105_1 : rest 129 105 9 = true := vizMemCalc_run_129_105_1.down
theorem row_129_105 : Rows 129 105 106 := single (bind run_129_105_0 run_129_105_1)


end KTen.SupportBatch
