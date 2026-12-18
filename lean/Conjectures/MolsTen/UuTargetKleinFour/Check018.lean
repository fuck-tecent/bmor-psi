import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_21_12_0 : PLift (rest 21 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_21_12_0 : rest 21 12 0 = true := vizMemCalc_run_21_12_0.down
theorem row_21_12 : Rows 21 12 13 := single run_21_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_31_4 : PLift (many 31 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_31_4 : many 31 4 2 = true := vizMemCalc_run_31_4.down
theorem row_31_4 : Rows 31 4 6 := block run_31_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_33_0 : PLift (cut 37 33 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_33_0 : cut 37 33 0 8 = true := vizMemCalc_run_37_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_33_1 : PLift (cut 37 33 8 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_33_1 : cut 37 33 8 14 = true := vizMemCalc_run_37_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_33_2 : PLift (cut 37 33 22 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_37_33_2 : cut 37 33 22 5 = true := vizMemCalc_run_37_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_33_3 : PLift (rest 37 33 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_37_33_3 : rest 37 33 27 = true := vizMemCalc_run_37_33_3.down
theorem row_37_33 : Rows 37 33 34 := single (bind run_37_33_0 (bind run_37_33_1 (bind run_37_33_2 run_37_33_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_22 : PLift (many 44 22 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_22 : many 44 22 3 = true := vizMemCalc_run_44_22.down
theorem row_44_22 : Rows 44 22 25 := block run_44_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_30_0 : PLift (rest 44 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_44_30_0 : rest 44 30 0 = true := vizMemCalc_run_44_30_0.down
theorem row_44_30 : Rows 44 30 31 := single run_44_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_51_0 : PLift (cut 46 51 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_51_0 : cut 46 51 0 22 = true := vizMemCalc_run_46_51_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_51_1 : PLift (cut 46 51 22 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_51_1 : cut 46 51 22 11 = true := vizMemCalc_run_46_51_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_51_2 : PLift (rest 46 51 33 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_51_2 : rest 46 51 33 = true := vizMemCalc_run_46_51_2.down
theorem row_46_51 : Rows 46 51 52 := single (bind run_46_51_0 (bind run_46_51_1 run_46_51_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_71 : PLift (many 46 71 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_46_71 : many 46 71 4 = true := vizMemCalc_run_46_71.down
theorem row_46_71 : Rows 46 71 75 := block run_46_71

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_44_0 : PLift (cut 47 44 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_44_0 : cut 47 44 0 9 = true := vizMemCalc_run_47_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_44_1 : PLift (cut 47 44 9 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_44_1 : cut 47 44 9 4 = true := vizMemCalc_run_47_44_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_44_2 : PLift (cut 47 44 13 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_44_2 : cut 47 44 13 5 = true := vizMemCalc_run_47_44_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_44_3 : PLift (cut 47 44 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_44_3 : cut 47 44 18 6 = true := vizMemCalc_run_47_44_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_44_4 : PLift (rest 47 44 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_44_4 : rest 47 44 24 = true := vizMemCalc_run_47_44_4.down
theorem row_47_44 : Rows 47 44 45 := single (bind run_47_44_0 (bind run_47_44_1 (bind run_47_44_2 (bind run_47_44_3 run_47_44_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_53_0 : PLift (cut 48 53 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_53_0 : cut 48 53 0 24 = true := vizMemCalc_run_48_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_53_1 : PLift (cut 48 53 24 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_53_1 : cut 48 53 24 14 = true := vizMemCalc_run_48_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_53_2 : PLift (rest 48 53 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_53_2 : rest 48 53 38 = true := vizMemCalc_run_48_53_2.down
theorem row_48_53 : Rows 48 53 54 := single (bind run_48_53_0 (bind run_48_53_1 run_48_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_55_0 : PLift (cut 48 55 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_55_0 : cut 48 55 0 21 = true := vizMemCalc_run_48_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_55_1 : PLift (cut 48 55 21 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_55_1 : cut 48 55 21 6 = true := vizMemCalc_run_48_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_55_2 : PLift (rest 48 55 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_55_2 : rest 48 55 27 = true := vizMemCalc_run_48_55_2.down
theorem row_48_55 : Rows 48 55 56 := single (bind run_48_55_0 (bind run_48_55_1 run_48_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_57_0 : PLift (cut 48 57 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_57_0 : cut 48 57 0 11 = true := vizMemCalc_run_48_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_57_1 : PLift (cut 48 57 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_57_1 : cut 48 57 11 5 = true := vizMemCalc_run_48_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_57_2 : PLift (cut 48 57 16 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_57_2 : cut 48 57 16 6 = true := vizMemCalc_run_48_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_57_3 : PLift (cut 48 57 22 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_57_3 : cut 48 57 22 9 = true := vizMemCalc_run_48_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_57_4 : PLift (rest 48 57 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_57_4 : rest 48 57 31 = true := vizMemCalc_run_48_57_4.down
theorem row_48_57 : Rows 48 57 58 := single (bind run_48_57_0 (bind run_48_57_1 (bind run_48_57_2 (bind run_48_57_3 run_48_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_0 : PLift (cut 49 55 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_55_0 : cut 49 55 0 12 = true := vizMemCalc_run_49_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_1 : PLift (cut 49 55 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_55_1 : cut 49 55 12 5 = true := vizMemCalc_run_49_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_2 : PLift (cut 49 55 17 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_55_2 : cut 49 55 17 1 = true := vizMemCalc_run_49_55_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_3 : PLift (cut 49 55 18 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_55_3 : cut 49 55 18 5 = true := vizMemCalc_run_49_55_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_4 : PLift (cut 49 55 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_49_55_4 : cut 49 55 23 9 = true := vizMemCalc_run_49_55_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_55_5 : PLift (rest 49 55 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_55_5 : rest 49 55 32 = true := vizMemCalc_run_49_55_5.down
theorem row_49_55 : Rows 49 55 56 := single (bind run_49_55_0 (bind run_49_55_1 (bind run_49_55_2 (bind run_49_55_3 (bind run_49_55_4 run_49_55_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_78_0 : PLift (cut 50 78 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_78_0 : cut 50 78 0 15 = true := vizMemCalc_run_50_78_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_78_1 : PLift (rest 50 78 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_78_1 : rest 50 78 15 = true := vizMemCalc_run_50_78_1.down
theorem row_50_78 : Rows 50 78 79 := single (bind run_50_78_0 run_50_78_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_30_0 : PLift (cut 52 30 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_30_0 : cut 52 30 0 11 = true := vizMemCalc_run_52_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_30_1 : PLift (cut 52 30 11 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_30_1 : cut 52 30 11 29 = true := vizMemCalc_run_52_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_30_2 : PLift (rest 52 30 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_30_2 : rest 52 30 40 = true := vizMemCalc_run_52_30_2.down
theorem row_52_30 : Rows 52 30 31 := single (bind run_52_30_0 (bind run_52_30_1 run_52_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_50_0 : PLift (cut 52 50 0 29 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_50_0 : cut 52 50 0 29 = true := vizMemCalc_run_52_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_50_1 : PLift (cut 52 50 29 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_50_1 : cut 52 50 29 11 = true := vizMemCalc_run_52_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_50_2 : PLift (cut 52 50 40 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_50_2 : cut 52 50 40 8 = true := vizMemCalc_run_52_50_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_50_3 : PLift (rest 52 50 48 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_50_3 : rest 52 50 48 = true := vizMemCalc_run_52_50_3.down
theorem row_52_50 : Rows 52 50 51 := single (bind run_52_50_0 (bind run_52_50_1 (bind run_52_50_2 run_52_50_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_120_0 : PLift (rest 52 120 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_120_0 : rest 52 120 0 = true := vizMemCalc_run_52_120_0.down
theorem row_52_120 : Rows 52 120 121 := single run_52_120_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_47_0 : PLift (cut 54 47 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_47_0 : cut 54 47 0 16 = true := vizMemCalc_run_54_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_47_1 : PLift (cut 54 47 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_54_47_1 : cut 54 47 16 11 = true := vizMemCalc_run_54_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_47_2 : PLift (rest 54 47 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_54_47_2 : rest 54 47 27 = true := vizMemCalc_run_54_47_2.down
theorem row_54_47 : Rows 54 47 48 := single (bind run_54_47_0 (bind run_54_47_1 run_54_47_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_64_0 : PLift (cut 55 64 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_64_0 : cut 55 64 0 11 = true := vizMemCalc_run_55_64_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_64_1 : PLift (rest 55 64 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_64_1 : rest 55 64 11 = true := vizMemCalc_run_55_64_1.down
theorem row_55_64 : Rows 55 64 65 := single (bind run_55_64_0 run_55_64_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_0 : PLift (cut 58 45 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_0 : cut 58 45 0 12 = true := vizMemCalc_run_58_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_1 : PLift (cut 58 45 12 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_1 : cut 58 45 12 6 = true := vizMemCalc_run_58_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_2 : PLift (cut 58 45 18 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_2 : cut 58 45 18 3 = true := vizMemCalc_run_58_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_3 : PLift (cut 58 45 21 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_3 : cut 58 45 21 4 = true := vizMemCalc_run_58_45_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_4 : PLift (cut 58 45 25 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_4 : cut 58 45 25 11 = true := vizMemCalc_run_58_45_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_5 : PLift (cut 58 45 36 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_45_5 : cut 58 45 36 3 = true := vizMemCalc_run_58_45_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_45_6 : PLift (rest 58 45 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_45_6 : rest 58 45 39 = true := vizMemCalc_run_58_45_6.down
theorem row_58_45 : Rows 58 45 46 := single (bind run_58_45_0 (bind run_58_45_1 (bind run_58_45_2 (bind run_58_45_3 (bind run_58_45_4 (bind run_58_45_5 run_58_45_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_97_0 : PLift (rest 58 97 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_97_0 : rest 58 97 0 = true := vizMemCalc_run_58_97_0.down
theorem row_58_97 : Rows 58 97 98 := single run_58_97_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_18_0 : PLift (rest 59 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_18_0 : rest 59 18 0 = true := vizMemCalc_run_59_18_0.down
theorem row_59_18 : Rows 59 18 19 := single run_59_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_60_46 : PLift (many 60 46 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_60_46 : many 60 46 2 = true := vizMemCalc_run_60_46.down
theorem row_60_46 : Rows 60 46 48 := block run_60_46

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_44 : PLift (many 63 44 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_63_44 : many 63 44 2 = true := vizMemCalc_run_63_44.down
theorem row_63_44 : Rows 63 44 46 := block run_63_44

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_52_0 : PLift (rest 63 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_52_0 : rest 63 52 0 = true := vizMemCalc_run_63_52_0.down
theorem row_63_52 : Rows 63 52 53 := single run_63_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_66_9 : PLift (many 66 9 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_66_9 : many 66 9 3 = true := vizMemCalc_run_66_9.down
theorem row_66_9 : Rows 66 9 12 := block run_66_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_36_0 : PLift (rest 69 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_36_0 : rest 69 36 0 = true := vizMemCalc_run_69_36_0.down
theorem row_69_36 : Rows 69 36 37 := single run_69_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_56_0 : PLift (cut 69 56 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_56_0 : cut 69 56 0 26 = true := vizMemCalc_run_69_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_56_1 : PLift (rest 69 56 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_56_1 : rest 69 56 26 = true := vizMemCalc_run_69_56_1.down
theorem row_69_56 : Rows 69 56 57 := single (bind run_69_56_0 run_69_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_76_0 : PLift (cut 69 76 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_76_0 : cut 69 76 0 6 = true := vizMemCalc_run_69_76_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_76_1 : PLift (cut 69 76 6 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_76_1 : cut 69 76 6 4 = true := vizMemCalc_run_69_76_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_76_2 : PLift (cut 69 76 10 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_76_2 : cut 69 76 10 3 = true := vizMemCalc_run_69_76_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_76_3 : PLift (rest 69 76 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_76_3 : rest 69 76 13 = true := vizMemCalc_run_69_76_3.down
theorem row_69_76 : Rows 69 76 77 := single (bind run_69_76_0 (bind run_69_76_1 (bind run_69_76_2 run_69_76_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_46_0 : PLift (rest 71 46 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_46_0 : rest 71 46 0 = true := vizMemCalc_run_71_46_0.down
theorem row_71_46 : Rows 71 46 47 := single run_71_46_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_70_0 : PLift (cut 72 70 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_70_0 : cut 72 70 0 4 = true := vizMemCalc_run_72_70_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_70_1 : PLift (cut 72 70 4 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_70_1 : cut 72 70 4 4 = true := vizMemCalc_run_72_70_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_70_2 : PLift (cut 72 70 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_70_2 : cut 72 70 8 6 = true := vizMemCalc_run_72_70_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_70_3 : PLift (rest 72 70 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_70_3 : rest 72 70 14 = true := vizMemCalc_run_72_70_3.down
theorem row_72_70 : Rows 72 70 71 := single (bind run_72_70_0 (bind run_72_70_1 (bind run_72_70_2 run_72_70_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_89_0 : PLift (cut 72 89 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_89_0 : cut 72 89 0 12 = true := vizMemCalc_run_72_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_89_1 : PLift (cut 72 89 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_89_1 : cut 72 89 12 10 = true := vizMemCalc_run_72_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_89_2 : PLift (rest 72 89 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_89_2 : rest 72 89 22 = true := vizMemCalc_run_72_89_2.down
theorem row_72_89 : Rows 72 89 90 := single (bind run_72_89_0 (bind run_72_89_1 run_72_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_73_0 : PLift (cut 73 73 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_73_0 : cut 73 73 0 19 = true := vizMemCalc_run_73_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_73_1 : PLift (cut 73 73 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_73_1 : cut 73 73 19 5 = true := vizMemCalc_run_73_73_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_73_2 : PLift (rest 73 73 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_73_2 : rest 73 73 24 = true := vizMemCalc_run_73_73_2.down
theorem row_73_73 : Rows 73 73 74 := single (bind run_73_73_0 (bind run_73_73_1 run_73_73_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_120_0 : PLift (cut 73 120 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_120_0 : cut 73 120 0 6 = true := vizMemCalc_run_73_120_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_120_1 : PLift (rest 73 120 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_120_1 : rest 73 120 6 = true := vizMemCalc_run_73_120_1.down
theorem row_73_120 : Rows 73 120 121 := single (bind run_73_120_0 run_73_120_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_63_0 : PLift (cut 75 63 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_63_0 : cut 75 63 0 9 = true := vizMemCalc_run_75_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_63_1 : PLift (rest 75 63 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_63_1 : rest 75 63 9 = true := vizMemCalc_run_75_63_1.down
theorem row_75_63 : Rows 75 63 64 := single (bind run_75_63_0 run_75_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_113_0 : PLift (rest 75 113 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_113_0 : rest 75 113 0 = true := vizMemCalc_run_75_113_0.down
theorem row_75_113 : Rows 75 113 114 := single run_75_113_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_0 : PLift (cut 76 31 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_31_0 : cut 76 31 0 8 = true := vizMemCalc_run_76_31_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_1 : PLift (cut 76 31 8 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_31_1 : cut 76 31 8 2 = true := vizMemCalc_run_76_31_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_2 : PLift (cut 76 31 10 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_31_2 : cut 76 31 10 9 = true := vizMemCalc_run_76_31_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_3 : PLift (cut 76 31 19 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_31_3 : cut 76 31 19 17 = true := vizMemCalc_run_76_31_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_4 : PLift (cut 76 31 36 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_31_4 : cut 76 31 36 7 = true := vizMemCalc_run_76_31_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_31_5 : PLift (rest 76 31 43 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_31_5 : rest 76 31 43 = true := vizMemCalc_run_76_31_5.down
theorem row_76_31 : Rows 76 31 32 := single (bind run_76_31_0 (bind run_76_31_1 (bind run_76_31_2 (bind run_76_31_3 (bind run_76_31_4 run_76_31_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_35_0 : PLift (cut 76 35 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_35_0 : cut 76 35 0 12 = true := vizMemCalc_run_76_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_35_1 : PLift (cut 76 35 12 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_35_1 : cut 76 35 12 15 = true := vizMemCalc_run_76_35_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_35_2 : PLift (cut 76 35 27 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_35_2 : cut 76 35 27 13 = true := vizMemCalc_run_76_35_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_35_3 : PLift (rest 76 35 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_35_3 : rest 76 35 40 = true := vizMemCalc_run_76_35_3.down
theorem row_76_35 : Rows 76 35 36 := single (bind run_76_35_0 (bind run_76_35_1 (bind run_76_35_2 run_76_35_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_133_0 : PLift (cut 76 133 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_133_0 : cut 76 133 0 8 = true := vizMemCalc_run_76_133_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_133_1 : PLift (rest 76 133 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_133_1 : rest 76 133 8 = true := vizMemCalc_run_76_133_1.down
theorem row_76_133 : Rows 76 133 134 := single (bind run_76_133_0 run_76_133_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_138 : PLift (many 76 138 32 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_76_138 : many 76 138 32 = true := vizMemCalc_run_76_138.down
theorem row_76_138 : Rows 76 138 170 := block run_76_138

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_63 : PLift (many 80 63 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_63 : many 80 63 2 = true := vizMemCalc_run_80_63.down
theorem row_80_63 : Rows 80 63 65 := block run_80_63

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_69 : PLift (many 84 69 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_69 : many 84 69 3 = true := vizMemCalc_run_84_69.down
theorem row_84_69 : Rows 84 69 72 := block run_84_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_90 : PLift (many 84 90 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_84_90 : many 84 90 2 = true := vizMemCalc_run_84_90.down
theorem row_84_90 : Rows 84 90 92 := block run_84_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_25_0 : PLift (cut 86 25 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_25_0 : cut 86 25 0 23 = true := vizMemCalc_run_86_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_25_1 : PLift (rest 86 25 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_25_1 : rest 86 25 23 = true := vizMemCalc_run_86_25_1.down
theorem row_86_25 : Rows 86 25 26 := single (bind run_86_25_0 run_86_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_93 : PLift (many 87 93 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_93 : many 87 93 2 = true := vizMemCalc_run_87_93.down
theorem row_87_93 : Rows 87 93 95 := block run_87_93

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_101_0 : PLift (rest 87 101 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_101_0 : rest 87 101 0 = true := vizMemCalc_run_87_101_0.down
theorem row_87_101 : Rows 87 101 102 := single run_87_101_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_64_0 : PLift (rest 88 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_64_0 : rest 88 64 0 = true := vizMemCalc_run_88_64_0.down
theorem row_88_64 : Rows 88 64 65 := single run_88_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_75_0 : PLift (rest 88 75 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_75_0 : rest 88 75 0 = true := vizMemCalc_run_88_75_0.down
theorem row_88_75 : Rows 88 75 76 := single run_88_75_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_25_0 : PLift (cut 89 25 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_25_0 : cut 89 25 0 16 = true := vizMemCalc_run_89_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_25_1 : PLift (cut 89 25 16 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_25_1 : cut 89 25 16 10 = true := vizMemCalc_run_89_25_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_25_2 : PLift (rest 89 25 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_25_2 : rest 89 25 26 = true := vizMemCalc_run_89_25_2.down
theorem row_89_25 : Rows 89 25 26 := single (bind run_89_25_0 (bind run_89_25_1 run_89_25_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_35_0 : PLift (cut 89 35 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_35_0 : cut 89 35 0 24 = true := vizMemCalc_run_89_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_35_1 : PLift (rest 89 35 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_35_1 : rest 89 35 24 = true := vizMemCalc_run_89_35_1.down
theorem row_89_35 : Rows 89 35 36 := single (bind run_89_35_0 run_89_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_61_0 : PLift (cut 89 61 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_61_0 : cut 89 61 0 20 = true := vizMemCalc_run_89_61_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_61_1 : PLift (cut 89 61 20 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_61_1 : cut 89 61 20 12 = true := vizMemCalc_run_89_61_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_61_2 : PLift (cut 89 61 32 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_61_2 : cut 89 61 32 7 = true := vizMemCalc_run_89_61_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_61_3 : PLift (rest 89 61 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_61_3 : rest 89 61 39 = true := vizMemCalc_run_89_61_3.down
theorem row_89_61 : Rows 89 61 62 := single (bind run_89_61_0 (bind run_89_61_1 (bind run_89_61_2 run_89_61_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_9_0 : PLift (cut 90 9 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_9_0 : cut 90 9 0 32 = true := vizMemCalc_run_90_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_9_1 : PLift (rest 90 9 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_9_1 : rest 90 9 32 = true := vizMemCalc_run_90_9_1.down
theorem row_90_9 : Rows 90 9 10 := single (bind run_90_9_0 run_90_9_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_0 : PLift (cut 90 53 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_0 : cut 90 53 0 7 = true := vizMemCalc_run_90_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_1 : PLift (cut 90 53 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_1 : cut 90 53 7 6 = true := vizMemCalc_run_90_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_2 : PLift (cut 90 53 13 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_2 : cut 90 53 13 6 = true := vizMemCalc_run_90_53_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_3 : PLift (cut 90 53 19 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_3 : cut 90 53 19 12 = true := vizMemCalc_run_90_53_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_4 : PLift (cut 90 53 31 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_4 : cut 90 53 31 3 = true := vizMemCalc_run_90_53_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_5 : PLift (cut 90 53 34 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_5 : cut 90 53 34 2 = true := vizMemCalc_run_90_53_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_6 : PLift (cut 90 53 36 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_6 : cut 90 53 36 4 = true := vizMemCalc_run_90_53_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_7 : PLift (cut 90 53 40 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_7 : cut 90 53 40 1 = true := vizMemCalc_run_90_53_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_8 : PLift (cut 90 53 41 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_53_8 : cut 90 53 41 6 = true := vizMemCalc_run_90_53_8.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_53_9 : PLift (rest 90 53 47 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_53_9 : rest 90 53 47 = true := vizMemCalc_run_90_53_9.down
theorem row_90_53 : Rows 90 53 54 := single (bind run_90_53_0 (bind run_90_53_1 (bind run_90_53_2 (bind run_90_53_3 (bind run_90_53_4 (bind run_90_53_5 (bind run_90_53_6 (bind run_90_53_7 (bind run_90_53_8 run_90_53_9)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_131_0 : PLift (rest 90 131 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_131_0 : rest 90 131 0 = true := vizMemCalc_run_90_131_0.down
theorem row_90_131 : Rows 90 131 132 := single run_90_131_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_76_0 : PLift (rest 97 76 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_76_0 : rest 97 76 0 = true := vizMemCalc_run_97_76_0.down
theorem row_97_76 : Rows 97 76 77 := single run_97_76_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_37_0 : PLift (cut 98 37 0 39 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_37_0 : cut 98 37 0 39 = true := vizMemCalc_run_98_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_37_1 : PLift (rest 98 37 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_37_1 : rest 98 37 39 = true := vizMemCalc_run_98_37_1.down
theorem row_98_37 : Rows 98 37 38 := single (bind run_98_37_0 run_98_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_107_0 : PLift (rest 98 107 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_107_0 : rest 98 107 0 = true := vizMemCalc_run_98_107_0.down
theorem row_98_107 : Rows 98 107 108 := single run_98_107_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_117_0 : PLift (cut 98 117 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_117_0 : cut 98 117 0 8 = true := vizMemCalc_run_98_117_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_117_1 : PLift (rest 98 117 8 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_117_1 : rest 98 117 8 = true := vizMemCalc_run_98_117_1.down
theorem row_98_117 : Rows 98 117 118 := single (bind run_98_117_0 run_98_117_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_48_0 : PLift (cut 101 48 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_48_0 : cut 101 48 0 13 = true := vizMemCalc_run_101_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_48_1 : PLift (cut 101 48 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_48_1 : cut 101 48 13 7 = true := vizMemCalc_run_101_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_48_2 : PLift (rest 101 48 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_48_2 : rest 101 48 20 = true := vizMemCalc_run_101_48_2.down
theorem row_101_48 : Rows 101 48 49 := single (bind run_101_48_0 (bind run_101_48_1 run_101_48_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_90 : PLift (many 101 90 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_90 : many 101 90 7 = true := vizMemCalc_run_101_90.down
theorem row_101_90 : Rows 101 90 97 := block run_101_90

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_11_0 : PLift (cut 102 11 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_11_0 : cut 102 11 0 11 = true := vizMemCalc_run_102_11_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_11_1 : PLift (cut 102 11 11 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_11_1 : cut 102 11 11 16 = true := vizMemCalc_run_102_11_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_11_2 : PLift (rest 102 11 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_11_2 : rest 102 11 27 = true := vizMemCalc_run_102_11_2.down
theorem row_102_11 : Rows 102 11 12 := single (bind run_102_11_0 (bind run_102_11_1 run_102_11_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_92_0 : PLift (cut 102 92 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_92_0 : cut 102 92 0 19 = true := vizMemCalc_run_102_92_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_92_1 : PLift (rest 102 92 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_92_1 : rest 102 92 19 = true := vizMemCalc_run_102_92_1.down
theorem row_102_92 : Rows 102 92 93 := single (bind run_102_92_0 run_102_92_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_10_0 : PLift (cut 105 10 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_10_0 : cut 105 10 0 19 = true := vizMemCalc_run_105_10_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_10_1 : PLift (cut 105 10 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_10_1 : cut 105 10 19 8 = true := vizMemCalc_run_105_10_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_10_2 : PLift (rest 105 10 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_10_2 : rest 105 10 27 = true := vizMemCalc_run_105_10_2.down
theorem row_105_10 : Rows 105 10 11 := single (bind run_105_10_0 (bind run_105_10_1 run_105_10_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_107_0 : PLift (cut 105 107 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_107_0 : cut 105 107 0 6 = true := vizMemCalc_run_105_107_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_107_1 : PLift (rest 105 107 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_107_1 : rest 105 107 6 = true := vizMemCalc_run_105_107_1.down
theorem row_105_107 : Rows 105 107 108 := single (bind run_105_107_0 run_105_107_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_109_73_0 : PLift (rest 109 73 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_109_73_0 : rest 109 73 0 = true := vizMemCalc_run_109_73_0.down
theorem row_109_73 : Rows 109 73 74 := single run_109_73_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_24_0 : PLift (cut 118 24 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_24_0 : cut 118 24 0 24 = true := vizMemCalc_run_118_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_24_1 : PLift (rest 118 24 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_24_1 : rest 118 24 24 = true := vizMemCalc_run_118_24_1.down
theorem row_118_24 : Rows 118 24 25 := single (bind run_118_24_0 run_118_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_11_0 : PLift (rest 119 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_11_0 : rest 119 11 0 = true := vizMemCalc_run_119_11_0.down
theorem row_119_11 : Rows 119 11 12 := single run_119_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_38_0 : PLift (cut 119 38 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_38_0 : cut 119 38 0 32 = true := vizMemCalc_run_119_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_38_1 : PLift (rest 119 38 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_38_1 : rest 119 38 32 = true := vizMemCalc_run_119_38_1.down
theorem row_119_38 : Rows 119 38 39 := single (bind run_119_38_0 run_119_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_79_0 : PLift (cut 119 79 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_79_0 : cut 119 79 0 18 = true := vizMemCalc_run_119_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_79_1 : PLift (rest 119 79 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_79_1 : rest 119 79 18 = true := vizMemCalc_run_119_79_1.down
theorem row_119_79 : Rows 119 79 80 := single (bind run_119_79_0 run_119_79_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_103_0 : PLift (cut 119 103 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_103_0 : cut 119 103 0 6 = true := vizMemCalc_run_119_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_103_1 : PLift (rest 119 103 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_103_1 : rest 119 103 6 = true := vizMemCalc_run_119_103_1.down
theorem row_119_103 : Rows 119 103 104 := single (bind run_119_103_0 run_119_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_120_10 : PLift (many 120 10 6 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_120_10 : many 120 10 6 = true := vizMemCalc_run_120_10.down
theorem row_120_10 : Rows 120 10 16 := block run_120_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_24_0 : PLift (cut 122 24 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_24_0 : cut 122 24 0 19 = true := vizMemCalc_run_122_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_24_1 : PLift (cut 122 24 19 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_24_1 : cut 122 24 19 5 = true := vizMemCalc_run_122_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_24_2 : PLift (rest 122 24 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_24_2 : rest 122 24 24 = true := vizMemCalc_run_122_24_2.down
theorem row_122_24 : Rows 122 24 25 := single (bind run_122_24_0 (bind run_122_24_1 run_122_24_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_37_0 : PLift (cut 124 37 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_37_0 : cut 124 37 0 16 = true := vizMemCalc_run_124_37_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_37_1 : PLift (rest 124 37 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_37_1 : rest 124 37 16 = true := vizMemCalc_run_124_37_1.down
theorem row_124_37 : Rows 124 37 38 := single (bind run_124_37_0 run_124_37_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_1_0 : PLift (cut 125 1 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_1_0 : cut 125 1 0 23 = true := vizMemCalc_run_125_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_1_1 : PLift (rest 125 1 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_1_1 : rest 125 1 23 = true := vizMemCalc_run_125_1_1.down
theorem row_125_1 : Rows 125 1 2 := single (bind run_125_1_0 run_125_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_25_0 : PLift (cut 127 25 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_25_0 : cut 127 25 0 23 = true := vizMemCalc_run_127_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_25_1 : PLift (rest 127 25 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_25_1 : rest 127 25 23 = true := vizMemCalc_run_127_25_1.down
theorem row_127_25 : Rows 127 25 26 := single (bind run_127_25_0 run_127_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_29_0 : PLift (cut 127 29 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_127_29_0 : cut 127 29 0 24 = true := vizMemCalc_run_127_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_127_29_1 : PLift (rest 127 29 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_127_29_1 : rest 127 29 24 = true := vizMemCalc_run_127_29_1.down
theorem row_127_29 : Rows 127 29 30 := single (bind run_127_29_0 run_127_29_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_15_0 : PLift (cut 128 15 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_128_15_0 : cut 128 15 0 6 = true := vizMemCalc_run_128_15_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_15_1 : PLift (rest 128 15 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_128_15_1 : rest 128 15 6 = true := vizMemCalc_run_128_15_1.down
theorem row_128_15 : Rows 128 15 16 := single (bind run_128_15_0 run_128_15_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_76 : PLift (many 128 76 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_76 : many 128 76 2 = true := vizMemCalc_run_128_76.down
theorem row_128_76 : Rows 128 76 78 := block run_128_76

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_42_0 : PLift (cut 129 42 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_42_0 : cut 129 42 0 36 = true := vizMemCalc_run_129_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_42_1 : PLift (rest 129 42 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_42_1 : rest 129 42 36 = true := vizMemCalc_run_129_42_1.down
theorem row_129_42 : Rows 129 42 43 := single (bind run_129_42_0 run_129_42_1)


end KTen.SupportBatch
