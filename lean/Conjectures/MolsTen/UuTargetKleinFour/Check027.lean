import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_7_0 : PLift (cut 6 7 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_7_0 : cut 6 7 0 2 = true := vizMemCalc_run_6_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_7_1 : PLift (cut 6 7 2 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_6_7_1 : cut 6 7 2 4 = true := vizMemCalc_run_6_7_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_6_7_2 : PLift (rest 6 7 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_6_7_2 : rest 6 7 6 = true := vizMemCalc_run_6_7_2.down
theorem row_6_7 : Rows 6 7 8 := single (bind run_6_7_0 (bind run_6_7_1 run_6_7_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_19_14_0 : PLift (rest 19 14 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_19_14_0 : rest 19 14 0 = true := vizMemCalc_run_19_14_0.down
theorem row_19_14 : Rows 19 14 15 := single run_19_14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_23_0 : PLift (many 23 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_23_0 : many 23 0 2 = true := vizMemCalc_run_23_0.down
theorem row_23_0 : Rows 23 0 2 := block run_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_0_0 : PLift (rest 28 0 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_0_0 : rest 28 0 0 = true := vizMemCalc_run_28_0_0.down
theorem row_28_0 : Rows 28 0 1 := single run_28_0_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_0 : PLift (cut 28 38 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_38_0 : cut 28 38 0 7 = true := vizMemCalc_run_28_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_1 : PLift (cut 28 38 7 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_38_1 : cut 28 38 7 1 = true := vizMemCalc_run_28_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_2 : PLift (cut 28 38 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_38_2 : cut 28 38 8 6 = true := vizMemCalc_run_28_38_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_3 : PLift (cut 28 38 14 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_38_3 : cut 28 38 14 6 = true := vizMemCalc_run_28_38_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_4 : PLift (cut 28 38 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_28_38_4 : cut 28 38 20 3 = true := vizMemCalc_run_28_38_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_28_38_5 : PLift (rest 28 38 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_28_38_5 : rest 28 38 23 = true := vizMemCalc_run_28_38_5.down
theorem row_28_38 : Rows 28 38 39 := single (bind run_28_38_0 (bind run_28_38_1 (bind run_28_38_2 (bind run_28_38_3 (bind run_28_38_4 run_28_38_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_0 : PLift (many 40 0 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_0 : many 40 0 3 = true := vizMemCalc_run_40_0.down
theorem row_40_0 : Rows 40 0 3 := block run_40_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_40_5 : PLift (many 40 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_40_5 : many 40 5 2 = true := vizMemCalc_run_40_5.down
theorem row_40_5 : Rows 40 5 7 := block run_40_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_44_13 : PLift (many 44 13 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_44_13 : many 44 13 4 = true := vizMemCalc_run_44_13.down
theorem row_44_13 : Rows 44 13 17 := block run_44_13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_104 : PLift (many 45 104 20 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_45_104 : many 45 104 20 = true := vizMemCalc_run_45_104.down
theorem row_45_104 : Rows 45 104 124 := block run_45_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_77_0 : PLift (cut 46 77 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_77_0 : cut 46 77 0 7 = true := vizMemCalc_run_46_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_77_1 : PLift (cut 46 77 7 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_77_1 : cut 46 77 7 13 = true := vizMemCalc_run_46_77_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_77_2 : PLift (rest 46 77 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_77_2 : rest 46 77 20 = true := vizMemCalc_run_46_77_2.down
theorem row_46_77 : Rows 46 77 78 := single (bind run_46_77_0 (bind run_46_77_1 run_46_77_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_98_0 : PLift (cut 46 98 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_98_0 : cut 46 98 0 4 = true := vizMemCalc_run_46_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_98_1 : PLift (rest 46 98 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_98_1 : rest 46 98 4 = true := vizMemCalc_run_46_98_1.down
theorem row_46_98 : Rows 46 98 99 := single (bind run_46_98_0 run_46_98_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_44_0 : PLift (cut 48 44 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_44_0 : cut 48 44 0 23 = true := vizMemCalc_run_48_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_44_1 : PLift (rest 48 44 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_44_1 : rest 48 44 23 = true := vizMemCalc_run_48_44_1.down
theorem row_48_44 : Rows 48 44 45 := single (bind run_48_44_0 run_48_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_7_0 : PLift (cut 50 7 0 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_7_0 : cut 50 7 0 20 = true := vizMemCalc_run_50_7_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_7_1 : PLift (rest 50 7 20 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_7_1 : rest 50 7 20 = true := vizMemCalc_run_50_7_1.down
theorem row_50_7 : Rows 50 7 8 := single (bind run_50_7_0 run_50_7_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_84_0 : PLift (cut 50 84 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_84_0 : cut 50 84 0 12 = true := vizMemCalc_run_50_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_84_1 : PLift (cut 50 84 12 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_84_1 : cut 50 84 12 9 = true := vizMemCalc_run_50_84_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_84_2 : PLift (rest 50 84 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_84_2 : rest 50 84 21 = true := vizMemCalc_run_50_84_2.down
theorem row_50_84 : Rows 50 84 85 := single (bind run_50_84_0 (bind run_50_84_1 run_50_84_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_62_0 : PLift (cut 52 62 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_62_0 : cut 52 62 0 21 = true := vizMemCalc_run_52_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_62_1 : PLift (cut 52 62 21 20 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_62_1 : cut 52 62 21 20 = true := vizMemCalc_run_52_62_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_62_2 : PLift (rest 52 62 41 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_62_2 : rest 52 62 41 = true := vizMemCalc_run_52_62_2.down
theorem row_52_62 : Rows 52 62 63 := single (bind run_52_62_0 (bind run_52_62_1 run_52_62_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_104 : PLift (many 54 104 22 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_104 : many 54 104 22 = true := vizMemCalc_run_54_104.down
theorem row_54_104 : Rows 54 104 126 := block run_54_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_57_0 : PLift (cut 55 57 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_57_0 : cut 55 57 0 18 = true := vizMemCalc_run_55_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_57_1 : PLift (cut 55 57 18 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_57_1 : cut 55 57 18 6 = true := vizMemCalc_run_55_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_57_2 : PLift (cut 55 57 24 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_57_2 : cut 55 57 24 7 = true := vizMemCalc_run_55_57_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_57_3 : PLift (cut 55 57 31 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_57_3 : cut 55 57 31 5 = true := vizMemCalc_run_55_57_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_57_4 : PLift (rest 55 57 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_57_4 : rest 55 57 36 = true := vizMemCalc_run_55_57_4.down
theorem row_55_57 : Rows 55 57 58 := single (bind run_55_57_0 (bind run_55_57_1 (bind run_55_57_2 (bind run_55_57_3 run_55_57_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_66_0 : PLift (cut 55 66 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_55_66_0 : cut 55 66 0 3 = true := vizMemCalc_run_55_66_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_55_66_1 : PLift (rest 55 66 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_55_66_1 : rest 55 66 3 = true := vizMemCalc_run_55_66_1.down
theorem row_55_66 : Rows 55 66 67 := single (bind run_55_66_0 run_55_66_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_23_0 : PLift (cut 58 23 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_23_0 : cut 58 23 0 17 = true := vizMemCalc_run_58_23_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_23_1 : PLift (cut 58 23 17 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_23_1 : cut 58 23 17 13 = true := vizMemCalc_run_58_23_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_23_2 : PLift (rest 58 23 30 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_23_2 : rest 58 23 30 = true := vizMemCalc_run_58_23_2.down
theorem row_58_23 : Rows 58 23 24 := single (bind run_58_23_0 (bind run_58_23_1 run_58_23_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_32_0 : PLift (cut 58 32 0 35 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_32_0 : cut 58 32 0 35 = true := vizMemCalc_run_58_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_32_1 : PLift (cut 58 32 35 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_32_1 : cut 58 32 35 3 = true := vizMemCalc_run_58_32_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_32_2 : PLift (cut 58 32 38 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_58_32_2 : cut 58 32 38 4 = true := vizMemCalc_run_58_32_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_58_32_3 : PLift (rest 58 32 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_58_32_3 : rest 58 32 42 = true := vizMemCalc_run_58_32_3.down
theorem row_58_32 : Rows 58 32 33 := single (bind run_58_32_0 (bind run_58_32_1 (bind run_58_32_2 run_58_32_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_0 : PLift (cut 59 27 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_0 : cut 59 27 0 6 = true := vizMemCalc_run_59_27_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_1 : PLift (cut 59 27 6 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_1 : cut 59 27 6 7 = true := vizMemCalc_run_59_27_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_2 : PLift (cut 59 27 13 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_2 : cut 59 27 13 4 = true := vizMemCalc_run_59_27_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_3 : PLift (cut 59 27 17 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_3 : cut 59 27 17 4 = true := vizMemCalc_run_59_27_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_4 : PLift (cut 59 27 21 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_4 : cut 59 27 21 5 = true := vizMemCalc_run_59_27_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_5 : PLift (cut 59 27 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_5 : cut 59 27 26 5 = true := vizMemCalc_run_59_27_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_6 : PLift (cut 59 27 31 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_6 : cut 59 27 31 5 = true := vizMemCalc_run_59_27_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_7 : PLift (cut 59 27 36 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_27_7 : cut 59 27 36 10 = true := vizMemCalc_run_59_27_7.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_27_8 : PLift (rest 59 27 46 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_27_8 : rest 59 27 46 = true := vizMemCalc_run_59_27_8.down
theorem row_59_27 : Rows 59 27 28 := single (bind run_59_27_0 (bind run_59_27_1 (bind run_59_27_2 (bind run_59_27_3 (bind run_59_27_4 (bind run_59_27_5 (bind run_59_27_6 (bind run_59_27_7 run_59_27_8))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_29_0 : PLift (cut 59 29 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_29_0 : cut 59 29 0 22 = true := vizMemCalc_run_59_29_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_29_1 : PLift (cut 59 29 22 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_29_1 : cut 59 29 22 10 = true := vizMemCalc_run_59_29_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_29_2 : PLift (cut 59 29 32 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_29_2 : cut 59 29 32 6 = true := vizMemCalc_run_59_29_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_29_3 : PLift (cut 59 29 38 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_29_3 : cut 59 29 38 1 = true := vizMemCalc_run_59_29_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_29_4 : PLift (rest 59 29 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_29_4 : rest 59 29 39 = true := vizMemCalc_run_59_29_4.down
theorem row_59_29 : Rows 59 29 30 := single (bind run_59_29_0 (bind run_59_29_1 (bind run_59_29_2 (bind run_59_29_3 run_59_29_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_70_0 : PLift (rest 59 70 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_70_0 : rest 59 70 0 = true := vizMemCalc_run_59_70_0.down
theorem row_59_70 : Rows 59 70 71 := single run_59_70_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_111_0 : PLift (cut 59 111 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_59_111_0 : cut 59 111 0 12 = true := vizMemCalc_run_59_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_111_1 : PLift (rest 59 111 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_111_1 : rest 59 111 12 = true := vizMemCalc_run_59_111_1.down
theorem row_59_111 : Rows 59 111 112 := single (bind run_59_111_0 run_59_111_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_62_23_0 : PLift (rest 62 23 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_62_23_0 : rest 62 23 0 = true := vizMemCalc_run_62_23_0.down
theorem row_62_23 : Rows 62 23 24 := single run_62_23_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_67_0 : PLift (many 67 0 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_67_0 : many 67 0 2 = true := vizMemCalc_run_67_0.down
theorem row_67_0 : Rows 67 0 2 := block run_67_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_68_9 : PLift (many 68 9 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_68_9 : many 68 9 2 = true := vizMemCalc_run_68_9.down
theorem row_68_9 : Rows 68 9 11 := block run_68_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_41_0 : PLift (cut 69 41 0 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_69_41_0 : cut 69 41 0 27 = true := vizMemCalc_run_69_41_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_69_41_1 : PLift (rest 69 41 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_69_41_1 : rest 69 41 27 = true := vizMemCalc_run_69_41_1.down
theorem row_69_41 : Rows 69 41 42 := single (bind run_69_41_0 run_69_41_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_12 : PLift (many 70 12 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_70_12 : many 70 12 2 = true := vizMemCalc_run_70_12.down
theorem row_70_12 : Rows 70 12 14 := block run_70_12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_18_0 : PLift (rest 70 18 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_18_0 : rest 70 18 0 = true := vizMemCalc_run_70_18_0.down
theorem row_70_18 : Rows 70 18 19 := single run_70_18_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_8_0 : PLift (rest 71 8 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_8_0 : rest 71 8 0 = true := vizMemCalc_run_71_8_0.down
theorem row_71_8 : Rows 71 8 9 := single run_71_8_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_66_0 : PLift (rest 71 66 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_66_0 : rest 71 66 0 = true := vizMemCalc_run_71_66_0.down
theorem row_71_66 : Rows 71 66 67 := single run_71_66_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_17_0 : PLift (cut 72 17 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_72_17_0 : cut 72 17 0 26 = true := vizMemCalc_run_72_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_17_1 : PLift (rest 72 17 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_17_1 : rest 72 17 26 = true := vizMemCalc_run_72_17_1.down
theorem row_72_17 : Rows 72 17 18 := single (bind run_72_17_0 run_72_17_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_30_0 : PLift (rest 72 30 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_72_30_0 : rest 72 30 0 = true := vizMemCalc_run_72_30_0.down
theorem row_72_30 : Rows 72 30 31 := single run_72_30_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_0 : PLift (cut 73 59 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_59_0 : cut 73 59 0 14 = true := vizMemCalc_run_73_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_1 : PLift (cut 73 59 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_59_1 : cut 73 59 14 5 = true := vizMemCalc_run_73_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_2 : PLift (cut 73 59 19 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_59_2 : cut 73 59 19 8 = true := vizMemCalc_run_73_59_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_3 : PLift (cut 73 59 27 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_59_3 : cut 73 59 27 3 = true := vizMemCalc_run_73_59_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_4 : PLift (cut 73 59 30 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_59_4 : cut 73 59 30 8 = true := vizMemCalc_run_73_59_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_59_5 : PLift (rest 73 59 38 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_59_5 : rest 73 59 38 = true := vizMemCalc_run_73_59_5.down
theorem row_73_59 : Rows 73 59 60 := single (bind run_73_59_0 (bind run_73_59_1 (bind run_73_59_2 (bind run_73_59_3 (bind run_73_59_4 run_73_59_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_13_0 : PLift (rest 74 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_13_0 : rest 74 13 0 = true := vizMemCalc_run_74_13_0.down
theorem row_74_13 : Rows 74 13 14 := single run_74_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_60_0 : PLift (cut 74 60 0 34 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_60_0 : cut 74 60 0 34 = true := vizMemCalc_run_74_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_60_1 : PLift (cut 74 60 34 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_60_1 : cut 74 60 34 16 = true := vizMemCalc_run_74_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_60_2 : PLift (rest 74 60 50 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_60_2 : rest 74 60 50 = true := vizMemCalc_run_74_60_2.down
theorem row_74_60 : Rows 74 60 61 := single (bind run_74_60_0 (bind run_74_60_1 run_74_60_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_0 : PLift (cut 74 98 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_98_0 : cut 74 98 0 8 = true := vizMemCalc_run_74_98_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_1 : PLift (cut 74 98 8 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_98_1 : cut 74 98 8 5 = true := vizMemCalc_run_74_98_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_2 : PLift (cut 74 98 13 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_98_2 : cut 74 98 13 7 = true := vizMemCalc_run_74_98_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_3 : PLift (cut 74 98 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_98_3 : cut 74 98 20 3 = true := vizMemCalc_run_74_98_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_4 : PLift (cut 74 98 23 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_74_98_4 : cut 74 98 23 3 = true := vizMemCalc_run_74_98_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_74_98_5 : PLift (rest 74 98 26 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_74_98_5 : rest 74 98 26 = true := vizMemCalc_run_74_98_5.down
theorem row_74_98 : Rows 74 98 99 := single (bind run_74_98_0 (bind run_74_98_1 (bind run_74_98_2 (bind run_74_98_3 (bind run_74_98_4 run_74_98_5)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_53_0 : PLift (cut 75 53 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_53_0 : cut 75 53 0 22 = true := vizMemCalc_run_75_53_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_53_1 : PLift (cut 75 53 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_53_1 : cut 75 53 22 1 = true := vizMemCalc_run_75_53_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_53_2 : PLift (rest 75 53 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_53_2 : rest 75 53 23 = true := vizMemCalc_run_75_53_2.down
theorem row_75_53 : Rows 75 53 54 := single (bind run_75_53_0 (bind run_75_53_1 run_75_53_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_1_0 : PLift (cut 76 1 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_1_0 : cut 76 1 0 32 = true := vizMemCalc_run_76_1_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_1_1 : PLift (rest 76 1 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_1_1 : rest 76 1 32 = true := vizMemCalc_run_76_1_1.down
theorem row_76_1 : Rows 76 1 2 := single (bind run_76_1_0 run_76_1_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_38_0 : PLift (cut 76 38 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_38_0 : cut 76 38 0 26 = true := vizMemCalc_run_76_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_38_1 : PLift (cut 76 38 26 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_76_38_1 : cut 76 38 26 13 = true := vizMemCalc_run_76_38_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_76_38_2 : PLift (rest 76 38 39 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_76_38_2 : rest 76 38 39 = true := vizMemCalc_run_76_38_2.down
theorem row_76_38 : Rows 76 38 39 := single (bind run_76_38_0 (bind run_76_38_1 run_76_38_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_79_47 : PLift (many 79 47 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_79_47 : many 79 47 2 = true := vizMemCalc_run_79_47.down
theorem row_79_47 : Rows 79 47 49 := block run_79_47

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_46_0 : PLift (cut 80 46 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_46_0 : cut 80 46 0 18 = true := vizMemCalc_run_80_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_46_1 : PLift (cut 80 46 18 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_46_1 : cut 80 46 18 7 = true := vizMemCalc_run_80_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_46_2 : PLift (rest 80 46 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_46_2 : rest 80 46 25 = true := vizMemCalc_run_80_46_2.down
theorem row_80_46 : Rows 80 46 47 := single (bind run_80_46_0 (bind run_80_46_1 run_80_46_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_69_0 : PLift (rest 80 69 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_69_0 : rest 80 69 0 = true := vizMemCalc_run_80_69_0.down
theorem row_80_69 : Rows 80 69 70 := single run_80_69_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_96 : PLift (many 80 96 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_96 : many 80 96 2 = true := vizMemCalc_run_80_96.down
theorem row_80_96 : Rows 80 96 98 := block run_80_96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_109 : PLift (many 80 109 24 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_80_109 : many 80 109 24 = true := vizMemCalc_run_80_109.down
theorem row_80_109 : Rows 80 109 133 := block run_80_109

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_48_0 : PLift (cut 82 48 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_48_0 : cut 82 48 0 14 = true := vizMemCalc_run_82_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_48_1 : PLift (cut 82 48 14 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_48_1 : cut 82 48 14 8 = true := vizMemCalc_run_82_48_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_48_2 : PLift (cut 82 48 22 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_48_2 : cut 82 48 22 6 = true := vizMemCalc_run_82_48_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_48_3 : PLift (cut 82 48 28 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_48_3 : cut 82 48 28 6 = true := vizMemCalc_run_82_48_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_48_4 : PLift (rest 82 48 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_48_4 : rest 82 48 34 = true := vizMemCalc_run_82_48_4.down
theorem row_82_48 : Rows 82 48 49 := single (bind run_82_48_0 (bind run_82_48_1 (bind run_82_48_2 (bind run_82_48_3 run_82_48_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_45_0 : PLift (cut 84 45 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_45_0 : cut 84 45 0 23 = true := vizMemCalc_run_84_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_45_1 : PLift (cut 84 45 23 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_45_1 : cut 84 45 23 5 = true := vizMemCalc_run_84_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_45_2 : PLift (cut 84 45 28 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_84_45_2 : cut 84 45 28 8 = true := vizMemCalc_run_84_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_84_45_3 : PLift (rest 84 45 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_84_45_3 : rest 84 45 36 = true := vizMemCalc_run_84_45_3.down
theorem row_84_45 : Rows 84 45 46 := single (bind run_84_45_0 (bind run_84_45_1 (bind run_84_45_2 run_84_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_63_0 : PLift (cut 86 63 0 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_63_0 : cut 86 63 0 2 = true := vizMemCalc_run_86_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_63_1 : PLift (cut 86 63 2 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_86_63_1 : cut 86 63 2 1 = true := vizMemCalc_run_86_63_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_63_2 : PLift (rest 86 63 3 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_63_2 : rest 86 63 3 = true := vizMemCalc_run_86_63_2.down
theorem row_86_63 : Rows 86 63 64 := single (bind run_86_63_0 (bind run_86_63_1 run_86_63_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_64_0 : PLift (rest 86 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_64_0 : rest 86 64 0 = true := vizMemCalc_run_86_64_0.down
theorem row_86_64 : Rows 86 64 65 := single run_86_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_103_0 : PLift (cut 87 103 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_103_0 : cut 87 103 0 10 = true := vizMemCalc_run_87_103_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_103_1 : PLift (rest 87 103 10 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_103_1 : rest 87 103 10 = true := vizMemCalc_run_87_103_1.down
theorem row_87_103 : Rows 87 103 104 := single (bind run_87_103_0 run_87_103_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_12_0 : PLift (rest 88 12 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_12_0 : rest 88 12 0 = true := vizMemCalc_run_88_12_0.down
theorem row_88_12 : Rows 88 12 13 := single run_88_12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_60_0 : PLift (cut 88 60 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_60_0 : cut 88 60 0 18 = true := vizMemCalc_run_88_60_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_60_1 : PLift (cut 88 60 18 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_60_1 : cut 88 60 18 9 = true := vizMemCalc_run_88_60_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_60_2 : PLift (cut 88 60 27 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_60_2 : cut 88 60 27 15 = true := vizMemCalc_run_88_60_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_60_3 : PLift (rest 88 60 42 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_60_3 : rest 88 60 42 = true := vizMemCalc_run_88_60_3.down
theorem row_88_60 : Rows 88 60 61 := single (bind run_88_60_0 (bind run_88_60_1 (bind run_88_60_2 run_88_60_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_65_0 : PLift (cut 89 65 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_65_0 : cut 89 65 0 11 = true := vizMemCalc_run_89_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_65_1 : PLift (rest 89 65 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_65_1 : rest 89 65 11 = true := vizMemCalc_run_89_65_1.down
theorem row_89_65 : Rows 89 65 66 := single (bind run_89_65_0 run_89_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_82_0 : PLift (rest 89 82 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_82_0 : rest 89 82 0 = true := vizMemCalc_run_89_82_0.down
theorem row_89_82 : Rows 89 82 83 := single run_89_82_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_73_0 : PLift (cut 90 73 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_73_0 : cut 90 73 0 16 = true := vizMemCalc_run_90_73_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_73_1 : PLift (rest 90 73 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_73_1 : rest 90 73 16 = true := vizMemCalc_run_90_73_1.down
theorem row_90_73 : Rows 90 73 74 := single (bind run_90_73_0 run_90_73_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_19_0 : PLift (cut 98 19 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_19_0 : cut 98 19 0 10 = true := vizMemCalc_run_98_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_19_1 : PLift (cut 98 19 10 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_19_1 : cut 98 19 10 4 = true := vizMemCalc_run_98_19_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_19_2 : PLift (cut 98 19 14 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_19_2 : cut 98 19 14 1 = true := vizMemCalc_run_98_19_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_19_3 : PLift (rest 98 19 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_19_3 : rest 98 19 15 = true := vizMemCalc_run_98_19_3.down
theorem row_98_19 : Rows 98 19 20 := single (bind run_98_19_0 (bind run_98_19_1 (bind run_98_19_2 run_98_19_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_67_0 : PLift (cut 98 67 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_98_67_0 : cut 98 67 0 13 = true := vizMemCalc_run_98_67_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_67_1 : PLift (rest 98 67 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_67_1 : rest 98 67 13 = true := vizMemCalc_run_98_67_1.down
theorem row_98_67 : Rows 98 67 68 := single (bind run_98_67_0 run_98_67_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_36_0 : PLift (rest 100 36 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_100_36_0 : rest 100 36 0 = true := vizMemCalc_run_100_36_0.down
theorem row_100_36 : Rows 100 36 37 := single run_100_36_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_30_0 : PLift (cut 101 30 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_30_0 : cut 101 30 0 19 = true := vizMemCalc_run_101_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_30_1 : PLift (rest 101 30 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_30_1 : rest 101 30 19 = true := vizMemCalc_run_101_30_1.down
theorem row_101_30 : Rows 101 30 31 := single (bind run_101_30_0 run_101_30_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_35_0 : PLift (cut 101 35 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_35_0 : cut 101 35 0 21 = true := vizMemCalc_run_101_35_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_35_1 : PLift (rest 101 35 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_35_1 : rest 101 35 21 = true := vizMemCalc_run_101_35_1.down
theorem row_101_35 : Rows 101 35 36 := single (bind run_101_35_0 run_101_35_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_111 : PLift (many 101 111 18 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_101_111 : many 101 111 18 = true := vizMemCalc_run_101_111.down
theorem row_101_111 : Rows 101 111 129 := block run_101_111

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_21_0 : PLift (cut 103 21 0 36 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_103_21_0 : cut 103 21 0 36 = true := vizMemCalc_run_103_21_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_103_21_1 : PLift (rest 103 21 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_103_21_1 : rest 103 21 36 = true := vizMemCalc_run_103_21_1.down
theorem row_103_21 : Rows 103 21 22 := single (bind run_103_21_0 run_103_21_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_8 : PLift (many 104 8 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_104_8 : many 104 8 2 = true := vizMemCalc_run_104_8.down
theorem row_104_8 : Rows 104 8 10 := block run_104_8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_9_0 : PLift (cut 118 9 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_9_0 : cut 118 9 0 3 = true := vizMemCalc_run_118_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_9_1 : PLift (cut 118 9 3 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_9_1 : cut 118 9 3 7 = true := vizMemCalc_run_118_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_9_2 : PLift (cut 118 9 10 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_118_9_2 : cut 118 9 10 13 = true := vizMemCalc_run_118_9_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_9_3 : PLift (rest 118 9 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_9_3 : rest 118 9 23 = true := vizMemCalc_run_118_9_3.down
theorem row_118_9 : Rows 118 9 10 := single (bind run_118_9_0 (bind run_118_9_1 (bind run_118_9_2 run_118_9_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_65_0 : PLift (cut 119 65 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_65_0 : cut 119 65 0 15 = true := vizMemCalc_run_119_65_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_65_1 : PLift (rest 119 65 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_65_1 : rest 119 65 15 = true := vizMemCalc_run_119_65_1.down
theorem row_119_65 : Rows 119 65 66 := single (bind run_119_65_0 run_119_65_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_82_0 : PLift (cut 119 82 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_82_0 : cut 119 82 0 8 = true := vizMemCalc_run_119_82_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_82_1 : PLift (cut 119 82 8 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_82_1 : cut 119 82 8 10 = true := vizMemCalc_run_119_82_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_82_2 : PLift (rest 119 82 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_82_2 : rest 119 82 18 = true := vizMemCalc_run_119_82_2.down
theorem row_119_82 : Rows 119 82 83 := single (bind run_119_82_0 (bind run_119_82_1 run_119_82_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_48_0 : PLift (cut 122 48 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_122_48_0 : cut 122 48 0 24 = true := vizMemCalc_run_122_48_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_122_48_1 : PLift (rest 122 48 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_122_48_1 : rest 122 48 24 = true := vizMemCalc_run_122_48_1.down
theorem row_122_48 : Rows 122 48 49 := single (bind run_122_48_0 run_122_48_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_68_0 : PLift (cut 124 68 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_124_68_0 : cut 124 68 0 12 = true := vizMemCalc_run_124_68_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_68_1 : PLift (rest 124 68 12 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_68_1 : rest 124 68 12 = true := vizMemCalc_run_124_68_1.down
theorem row_124_68 : Rows 124 68 69 := single (bind run_124_68_0 run_124_68_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_55_0 : PLift (cut 125 55 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_55_0 : cut 125 55 0 13 = true := vizMemCalc_run_125_55_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_55_1 : PLift (cut 125 55 13 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_55_1 : cut 125 55 13 21 = true := vizMemCalc_run_125_55_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_55_2 : PLift (rest 125 55 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_55_2 : rest 125 55 34 = true := vizMemCalc_run_125_55_2.down
theorem row_125_55 : Rows 125 55 56 := single (bind run_125_55_0 (bind run_125_55_1 run_125_55_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_101_0 : PLift (cut 125 101 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_101_0 : cut 125 101 0 5 = true := vizMemCalc_run_125_101_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_101_1 : PLift (rest 125 101 5 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_101_1 : rest 125 101 5 = true := vizMemCalc_run_125_101_1.down
theorem row_125_101 : Rows 125 101 102 := single (bind run_125_101_0 run_125_101_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_126_11_0 : PLift (rest 126 11 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_126_11_0 : rest 126 11 0 = true := vizMemCalc_run_126_11_0.down
theorem row_126_11 : Rows 126 11 12 := single run_126_11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_128_25 : PLift (many 128 25 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_128_25 : many 128 25 2 = true := vizMemCalc_run_128_25.down
theorem row_128_25 : Rows 128 25 27 := block run_128_25

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_69_0 : PLift (cut 129 69 0 21 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_69_0 : cut 129 69 0 21 = true := vizMemCalc_run_129_69_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_69_1 : PLift (rest 129 69 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_69_1 : rest 129 69 21 = true := vizMemCalc_run_129_69_1.down
theorem row_129_69 : Rows 129 69 70 := single (bind run_129_69_0 run_129_69_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_84_0 : PLift (cut 129 84 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_84_0 : cut 129 84 0 14 = true := vizMemCalc_run_129_84_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_84_1 : PLift (rest 129 84 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_84_1 : rest 129 84 14 = true := vizMemCalc_run_129_84_1.down
theorem row_129_84 : Rows 129 84 85 := single (bind run_129_84_0 run_129_84_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_89_0 : PLift (cut 129 89 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_89_0 : cut 129 89 0 13 = true := vizMemCalc_run_129_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_89_1 : PLift (rest 129 89 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_89_1 : rest 129 89 13 = true := vizMemCalc_run_129_89_1.down
theorem row_129_89 : Rows 129 89 90 := single (bind run_129_89_0 run_129_89_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_98_0 : PLift (rest 129 98 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_98_0 : rest 129 98 0 = true := vizMemCalc_run_129_98_0.down
theorem row_129_98 : Rows 129 98 99 := single run_129_98_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_111_0 : PLift (cut 129 111 0 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_111_0 : cut 129 111 0 5 = true := vizMemCalc_run_129_111_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_111_1 : PLift (cut 129 111 5 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_111_1 : cut 129 111 5 4 = true := vizMemCalc_run_129_111_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_111_2 : PLift (rest 129 111 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_111_2 : rest 129 111 9 = true := vizMemCalc_run_129_111_2.down
theorem row_129_111 : Rows 129 111 112 := single (bind run_129_111_0 (bind run_129_111_1 run_129_111_2))


end KTen.SupportBatch
