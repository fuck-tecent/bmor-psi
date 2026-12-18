import Conjectures.MolsTen.UuTargetKleinFour.SupportCore

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_11_9 : PLift (many 11 9 7 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_11_9 : many 11 9 7 = true := vizMemCalc_run_11_9.down
theorem row_11_9 : Rows 11 9 16 := block run_11_9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_24_4 : PLift (many 24 4 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_24_4 : many 24 4 2 = true := vizMemCalc_run_24_4.down
theorem row_24_4 : Rows 24 4 6 := block run_24_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_42_0 : PLift (cut 36 42 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_36_42_0 : cut 36 42 0 6 = true := vizMemCalc_run_36_42_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_36_42_1 : PLift (rest 36 42 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_36_42_1 : rest 36 42 6 = true := vizMemCalc_run_36_42_1.down
theorem row_36_42 : Rows 36 42 43 := single (bind run_36_42_0 run_36_42_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_37_47 : PLift (many 37 47 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_37_47 : many 37 47 3 = true := vizMemCalc_run_37_47.down
theorem row_37_47 : Rows 37 47 50 := block run_37_47

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_5_0 : PLift (cut 38 5 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_5_0 : cut 38 5 0 9 = true := vizMemCalc_run_38_5_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_5_1 : PLift (cut 38 5 9 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_38_5_1 : cut 38 5 9 2 = true := vizMemCalc_run_38_5_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_38_5_2 : PLift (rest 38 5 11 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_38_5_2 : rest 38 5 11 = true := vizMemCalc_run_38_5_2.down
theorem row_38_5 : Rows 38 5 6 := single (bind run_38_5_0 (bind run_38_5_1 run_38_5_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_24_0 : PLift (cut 45 24 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_24_0 : cut 45 24 0 16 = true := vizMemCalc_run_45_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_24_1 : PLift (cut 45 24 16 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_24_1 : cut 45 24 16 5 = true := vizMemCalc_run_45_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_24_2 : PLift (cut 45 24 21 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_24_2 : cut 45 24 21 7 = true := vizMemCalc_run_45_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_24_3 : PLift (rest 45 24 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_24_3 : rest 45 24 28 = true := vizMemCalc_run_45_24_3.down
theorem row_45_24 : Rows 45 24 25 := single (bind run_45_24_0 (bind run_45_24_1 (bind run_45_24_2 run_45_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_0 : PLift (cut 45 34 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_0 : cut 45 34 0 6 = true := vizMemCalc_run_45_34_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_1 : PLift (cut 45 34 6 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_1 : cut 45 34 6 5 = true := vizMemCalc_run_45_34_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_2 : PLift (cut 45 34 11 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_2 : cut 45 34 11 5 = true := vizMemCalc_run_45_34_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_3 : PLift (cut 45 34 16 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_3 : cut 45 34 16 4 = true := vizMemCalc_run_45_34_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_4 : PLift (cut 45 34 20 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_4 : cut 45 34 20 3 = true := vizMemCalc_run_45_34_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_5 : PLift (cut 45 34 23 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_45_34_5 : cut 45 34 23 9 = true := vizMemCalc_run_45_34_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_45_34_6 : PLift (rest 45 34 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_45_34_6 : rest 45 34 32 = true := vizMemCalc_run_45_34_6.down
theorem row_45_34 : Rows 45 34 35 := single (bind run_45_34_0 (bind run_45_34_1 (bind run_45_34_2 (bind run_45_34_3 (bind run_45_34_4 (bind run_45_34_5 run_45_34_6))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_26_0 : PLift (cut 46 26 0 32 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_26_0 : cut 46 26 0 32 = true := vizMemCalc_run_46_26_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_26_1 : PLift (rest 46 26 32 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_26_1 : rest 46 26 32 = true := vizMemCalc_run_46_26_1.down
theorem row_46_26 : Rows 46 26 27 := single (bind run_46_26_0 run_46_26_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_46_0 : PLift (cut 46 46 0 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_46_0 : cut 46 46 0 11 = true := vizMemCalc_run_46_46_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_46_1 : PLift (cut 46 46 11 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_46_1 : cut 46 46 11 11 = true := vizMemCalc_run_46_46_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_46_2 : PLift (cut 46 46 22 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_46_2 : cut 46 46 22 1 = true := vizMemCalc_run_46_46_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_46_3 : PLift (cut 46 46 23 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_46_46_3 : cut 46 46 23 4 = true := vizMemCalc_run_46_46_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_46_46_4 : PLift (rest 46 46 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_46_46_4 : rest 46 46 27 = true := vizMemCalc_run_46_46_4.down
theorem row_46_46 : Rows 46 46 47 := single (bind run_46_46_0 (bind run_46_46_1 (bind run_46_46_2 (bind run_46_46_3 run_46_46_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_58_0 : PLift (cut 47 58 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_58_0 : cut 47 58 0 12 = true := vizMemCalc_run_47_58_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_58_1 : PLift (cut 47 58 12 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_47_58_1 : cut 47 58 12 12 = true := vizMemCalc_run_47_58_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_58_2 : PLift (rest 47 58 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_47_58_2 : rest 47 58 24 = true := vizMemCalc_run_47_58_2.down
theorem row_47_58 : Rows 47 58 59 := single (bind run_47_58_0 (bind run_47_58_1 run_47_58_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_47_68 : PLift (many 47 68 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_47_68 : many 47 68 2 = true := vizMemCalc_run_47_68.down
theorem row_47_68 : Rows 47 68 70 := block run_47_68

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_2 : PLift (many 48 2 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_48_2 : many 48 2 2 = true := vizMemCalc_run_48_2.down
theorem row_48_2 : Rows 48 2 4 := block run_48_2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_24_0 : PLift (cut 48 24 0 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_24_0 : cut 48 24 0 8 = true := vizMemCalc_run_48_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_24_1 : PLift (cut 48 24 8 27 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_24_1 : cut 48 24 8 27 = true := vizMemCalc_run_48_24_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_24_2 : PLift (cut 48 24 35 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_24_2 : cut 48 24 35 5 = true := vizMemCalc_run_48_24_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_24_3 : PLift (rest 48 24 40 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_24_3 : rest 48 24 40 = true := vizMemCalc_run_48_24_3.down
theorem row_48_24 : Rows 48 24 25 := single (bind run_48_24_0 (bind run_48_24_1 (bind run_48_24_2 run_48_24_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_50_0 : PLift (cut 48 50 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_50_0 : cut 48 50 0 19 = true := vizMemCalc_run_48_50_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_50_1 : PLift (cut 48 50 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_50_1 : cut 48 50 19 9 = true := vizMemCalc_run_48_50_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_50_2 : PLift (rest 48 50 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_50_2 : rest 48 50 28 = true := vizMemCalc_run_48_50_2.down
theorem row_48_50 : Rows 48 50 51 := single (bind run_48_50_0 (bind run_48_50_1 run_48_50_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_71_0 : PLift (cut 48 71 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_48_71_0 : cut 48 71 0 4 = true := vizMemCalc_run_48_71_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_71_1 : PLift (rest 48 71 4 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_71_1 : rest 48 71 4 = true := vizMemCalc_run_48_71_1.down
theorem row_48_71 : Rows 48 71 72 := single (bind run_48_71_0 run_48_71_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_48_116_0 : PLift (rest 48 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_48_116_0 : rest 48 116 0 = true := vizMemCalc_run_48_116_0.down
theorem row_48_116 : Rows 48 116 117 := single run_48_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_49_5_0 : PLift (rest 49 5 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_49_5_0 : rest 49 5 0 = true := vizMemCalc_run_49_5_0.down
theorem row_49_5 : Rows 49 5 6 := single run_49_5_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_32_0 : PLift (cut 50 32 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_50_32_0 : cut 50 32 0 19 = true := vizMemCalc_run_50_32_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_50_32_1 : PLift (rest 50 32 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_50_32_1 : rest 50 32 19 = true := vizMemCalc_run_50_32_1.down
theorem row_50_32 : Rows 50 32 33 := single (bind run_50_32_0 run_50_32_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_22_0 : PLift (cut 51 22 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_22_0 : cut 51 22 0 18 = true := vizMemCalc_run_51_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_22_1 : PLift (cut 51 22 18 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_51_22_1 : cut 51 22 18 11 = true := vizMemCalc_run_51_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_22_2 : PLift (rest 51 22 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_22_2 : rest 51 22 29 = true := vizMemCalc_run_51_22_2.down
theorem row_51_22 : Rows 51 22 23 := single (bind run_51_22_0 (bind run_51_22_1 run_51_22_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_51_108_0 : PLift (rest 51 108 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_51_108_0 : rest 51 108 0 = true := vizMemCalc_run_51_108_0.down
theorem row_51_108 : Rows 51 108 109 := single run_51_108_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_74_0 : PLift (cut 52 74 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_52_74_0 : cut 52 74 0 9 = true := vizMemCalc_run_52_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_52_74_1 : PLift (rest 52 74 9 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_52_74_1 : rest 52 74 9 = true := vizMemCalc_run_52_74_1.down
theorem row_52_74 : Rows 52 74 75 := single (bind run_52_74_0 run_52_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_54_10 : PLift (many 54 10 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_54_10 : many 54 10 2 = true := vizMemCalc_run_54_10.down
theorem row_54_10 : Rows 54 10 12 := block run_54_10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_59_116_0 : PLift (rest 59 116 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_59_116_0 : rest 59 116 0 = true := vizMemCalc_run_59_116_0.down
theorem row_59_116 : Rows 59 116 117 := single run_59_116_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_63_4_0 : PLift (rest 63 4 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_63_4_0 : rest 63 4 0 = true := vizMemCalc_run_63_4_0.down
theorem row_63_4 : Rows 63 4 5 := single run_63_4_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_70_1_0 : PLift (rest 70 1 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_70_1_0 : rest 70 1 0 = true := vizMemCalc_run_70_1_0.down
theorem row_70_1 : Rows 70 1 2 := single run_70_1_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_47_0 : PLift (cut 71 47 0 31 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_47_0 : cut 71 47 0 31 = true := vizMemCalc_run_71_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_47_1 : PLift (rest 71 47 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_47_1 : rest 71 47 31 = true := vizMemCalc_run_71_47_1.down
theorem row_71_47 : Rows 71 47 48 := single (bind run_71_47_0 run_71_47_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_59_0 : PLift (cut 71 59 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_59_0 : cut 71 59 0 13 = true := vizMemCalc_run_71_59_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_59_1 : PLift (cut 71 59 13 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_59_1 : cut 71 59 13 14 = true := vizMemCalc_run_71_59_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_59_2 : PLift (rest 71 59 27 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_59_2 : rest 71 59 27 = true := vizMemCalc_run_71_59_2.down
theorem row_71_59 : Rows 71 59 60 := single (bind run_71_59_0 (bind run_71_59_1 run_71_59_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_77_0 : PLift (cut 71 77 0 15 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_71_77_0 : cut 71 77 0 15 = true := vizMemCalc_run_71_77_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_71_77_1 : PLift (rest 71 77 15 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_71_77_1 : rest 71 77 15 = true := vizMemCalc_run_71_77_1.down
theorem row_71_77 : Rows 71 77 78 := single (bind run_71_77_0 run_71_77_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_72_128 : PLift (many 72 128 24 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_72_128 : many 72 128 24 = true := vizMemCalc_run_72_128.down
theorem row_72_128 : Rows 72 128 152 := block run_72_128

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_63_0 : PLift (cut 73 63 0 17 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_63_0 : cut 73 63 0 17 = true := vizMemCalc_run_73_63_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_63_1 : PLift (rest 73 63 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_63_1 : rest 73 63 17 = true := vizMemCalc_run_73_63_1.down
theorem row_73_63 : Rows 73 63 64 := single (bind run_73_63_0 run_73_63_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_69 : PLift (many 73 69 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_73_69 : many 73 69 2 = true := vizMemCalc_run_73_69.down
theorem row_73_69 : Rows 73 69 71 := block run_73_69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_74_0 : PLift (cut 73 74 0 24 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_74_0 : cut 73 74 0 24 = true := vizMemCalc_run_73_74_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_74_1 : PLift (rest 73 74 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_74_1 : rest 73 74 24 = true := vizMemCalc_run_73_74_1.down
theorem row_73_74 : Rows 73 74 75 := single (bind run_73_74_0 run_73_74_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_79_0 : PLift (cut 73 79 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_79_0 : cut 73 79 0 7 = true := vizMemCalc_run_73_79_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_79_1 : PLift (cut 73 79 7 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_79_1 : cut 73 79 7 6 = true := vizMemCalc_run_73_79_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_79_2 : PLift (cut 73 79 13 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_73_79_2 : cut 73 79 13 9 = true := vizMemCalc_run_73_79_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_73_79_3 : PLift (rest 73 79 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_73_79_3 : rest 73 79 22 = true := vizMemCalc_run_73_79_3.down
theorem row_73_79 : Rows 73 79 80 := single (bind run_73_79_0 (bind run_73_79_1 (bind run_73_79_2 run_73_79_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_16_0 : PLift (cut 75 16 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_16_0 : cut 75 16 0 18 = true := vizMemCalc_run_75_16_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_16_1 : PLift (rest 75 16 18 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_16_1 : rest 75 16 18 = true := vizMemCalc_run_75_16_1.down
theorem row_75_16 : Rows 75 16 17 := single (bind run_75_16_0 run_75_16_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_27_0 : PLift (rest 75 27 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_27_0 : rest 75 27 0 = true := vizMemCalc_run_75_27_0.down
theorem row_75_27 : Rows 75 27 28 := single run_75_27_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_30_0 : PLift (cut 75 30 0 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_30_0 : cut 75 30 0 10 = true := vizMemCalc_run_75_30_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_30_1 : PLift (cut 75 30 10 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_30_1 : cut 75 30 10 11 = true := vizMemCalc_run_75_30_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_30_2 : PLift (rest 75 30 21 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_30_2 : rest 75 30 21 = true := vizMemCalc_run_75_30_2.down
theorem row_75_30 : Rows 75 30 31 := single (bind run_75_30_0 (bind run_75_30_1 run_75_30_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_44_0 : PLift (cut 75 44 0 22 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_75_44_0 : cut 75 44 0 22 = true := vizMemCalc_run_75_44_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_44_1 : PLift (rest 75 44 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_44_1 : rest 75 44 22 = true := vizMemCalc_run_75_44_1.down
theorem row_75_44 : Rows 75 44 45 := single (bind run_75_44_0 run_75_44_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_75_71_0 : PLift (rest 75 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_75_71_0 : rest 75 71 0 = true := vizMemCalc_run_75_71_0.down
theorem row_75_71 : Rows 75 71 72 := single run_75_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_77_31 : PLift (many 77 31 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_77_31 : many 77 31 4 = true := vizMemCalc_run_77_31.down
theorem row_77_31 : Rows 77 31 35 := block run_77_31

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_33_0 : PLift (cut 78 33 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_33_0 : cut 78 33 0 4 = true := vizMemCalc_run_78_33_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_33_1 : PLift (cut 78 33 4 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_33_1 : cut 78 33 4 1 = true := vizMemCalc_run_78_33_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_33_2 : PLift (cut 78 33 5 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_33_2 : cut 78 33 5 3 = true := vizMemCalc_run_78_33_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_33_3 : PLift (cut 78 33 8 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_78_33_3 : cut 78 33 8 6 = true := vizMemCalc_run_78_33_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_78_33_4 : PLift (rest 78 33 14 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_78_33_4 : rest 78 33 14 = true := vizMemCalc_run_78_33_4.down
theorem row_78_33 : Rows 78 33 34 := single (bind run_78_33_0 (bind run_78_33_1 (bind run_78_33_2 (bind run_78_33_3 run_78_33_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_52_0 : PLift (rest 80 52 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_52_0 : rest 80 52 0 = true := vizMemCalc_run_80_52_0.down
theorem row_80_52 : Rows 80 52 53 := single run_80_52_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_62_0 : PLift (cut 80 62 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_80_62_0 : cut 80 62 0 25 = true := vizMemCalc_run_80_62_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_80_62_1 : PLift (rest 80 62 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_80_62_1 : rest 80 62 25 = true := vizMemCalc_run_80_62_1.down
theorem row_80_62 : Rows 80 62 63 := single (bind run_80_62_0 run_80_62_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_81_4 : PLift (many 81 4 4 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_81_4 : many 81 4 4 = true := vizMemCalc_run_81_4.down
theorem row_81_4 : Rows 81 4 8 := block run_81_4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_17_0 : PLift (cut 82 17 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_17_0 : cut 82 17 0 14 = true := vizMemCalc_run_82_17_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_17_1 : PLift (cut 82 17 14 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_17_1 : cut 82 17 14 5 = true := vizMemCalc_run_82_17_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_17_2 : PLift (rest 82 17 19 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_17_2 : rest 82 17 19 = true := vizMemCalc_run_82_17_2.down
theorem row_82_17 : Rows 82 17 18 := single (bind run_82_17_0 (bind run_82_17_1 run_82_17_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_86_0 : PLift (cut 82 86 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_86_0 : cut 82 86 0 19 = true := vizMemCalc_run_82_86_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_86_1 : PLift (cut 82 86 19 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_82_86_1 : cut 82 86 19 6 = true := vizMemCalc_run_82_86_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_82_86_2 : PLift (rest 82 86 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_82_86_2 : rest 82 86 25 = true := vizMemCalc_run_82_86_2.down
theorem row_82_86 : Rows 82 86 87 := single (bind run_82_86_0 (bind run_82_86_1 run_82_86_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_85_13_0 : PLift (rest 85 13 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_85_13_0 : rest 85 13 0 = true := vizMemCalc_run_85_13_0.down
theorem row_85_13 : Rows 85 13 14 := single run_85_13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_86_41_0 : PLift (rest 86 41 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_86_41_0 : rest 86 41 0 = true := vizMemCalc_run_86_41_0.down
theorem row_86_41 : Rows 86 41 42 := single run_86_41_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_71_0 : PLift (rest 87 71 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_71_0 : rest 87 71 0 = true := vizMemCalc_run_87_71_0.down
theorem row_87_71 : Rows 87 71 72 := single run_87_71_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_99_0 : PLift (rest 87 99 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_99_0 : rest 87 99 0 = true := vizMemCalc_run_87_99_0.down
theorem row_87_99 : Rows 87 99 100 := single run_87_99_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_100_0 : PLift (cut 87 100 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_87_100_0 : cut 87 100 0 7 = true := vizMemCalc_run_87_100_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_100_1 : PLift (rest 87 100 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_87_100_1 : rest 87 100 7 = true := vizMemCalc_run_87_100_1.down
theorem row_87_100 : Rows 87 100 101 := single (bind run_87_100_0 run_87_100_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_87_104 : PLift (many 87 104 26 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_87_104 : many 87 104 26 = true := vizMemCalc_run_87_104.down
theorem row_87_104 : Rows 87 104 130 := block run_87_104

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_38_0 : PLift (cut 88 38 0 37 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_38_0 : cut 88 38 0 37 = true := vizMemCalc_run_88_38_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_38_1 : PLift (rest 88 38 37 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_38_1 : rest 88 38 37 = true := vizMemCalc_run_88_38_1.down
theorem row_88_38 : Rows 88 38 39 := single (bind run_88_38_0 run_88_38_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_56_0 : PLift (cut 88 56 0 25 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_88_56_0 : cut 88 56 0 25 = true := vizMemCalc_run_88_56_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_88_56_1 : PLift (rest 88 56 25 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_88_56_1 : rest 88 56 25 = true := vizMemCalc_run_88_56_1.down
theorem row_88_56 : Rows 88 56 57 := single (bind run_88_56_0 run_88_56_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_49_0 : PLift (cut 89 49 0 26 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_49_0 : cut 89 49 0 26 = true := vizMemCalc_run_89_49_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_49_1 : PLift (cut 89 49 26 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_89_49_1 : cut 89 49 26 5 = true := vizMemCalc_run_89_49_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_89_49_2 : PLift (rest 89 49 31 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_89_49_2 : rest 89 49 31 = true := vizMemCalc_run_89_49_2.down
theorem row_89_49 : Rows 89 49 50 := single (bind run_89_49_0 (bind run_89_49_1 run_89_49_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_6_0 : PLift (cut 90 6 0 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_6_0 : cut 90 6 0 3 = true := vizMemCalc_run_90_6_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_6_1 : PLift (cut 90 6 3 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_6_1 : cut 90 6 3 13 = true := vizMemCalc_run_90_6_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_6_2 : PLift (cut 90 6 16 11 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_6_2 : cut 90 6 16 11 = true := vizMemCalc_run_90_6_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_6_3 : PLift (cut 90 6 27 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_6_3 : cut 90 6 27 7 = true := vizMemCalc_run_90_6_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_6_4 : PLift (rest 90 6 34 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_6_4 : rest 90 6 34 = true := vizMemCalc_run_90_6_4.down
theorem row_90_6 : Rows 90 6 7 := single (bind run_90_6_0 (bind run_90_6_1 (bind run_90_6_2 (bind run_90_6_3 run_90_6_4))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_90_0 : PLift (cut 90 90 0 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_90_90_0 : cut 90 90 0 16 = true := vizMemCalc_run_90_90_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_90_90_1 : PLift (rest 90 90 16 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_90_90_1 : rest 90 90 16 = true := vizMemCalc_run_90_90_1.down
theorem row_90_90 : Rows 90 90 91 := single (bind run_90_90_0 run_90_90_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_97_20_0 : PLift (rest 97 20 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_97_20_0 : rest 97 20 0 = true := vizMemCalc_run_97_20_0.down
theorem row_97_20 : Rows 97 20 21 := single run_97_20_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_98_72_0 : PLift (rest 98 72 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_98_72_0 : rest 98 72 0 = true := vizMemCalc_run_98_72_0.down
theorem row_98_72 : Rows 98 72 73 := single run_98_72_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_100_39 : PLift (many 100 39 3 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_100_39 : many 100 39 3 = true := vizMemCalc_run_100_39.down
theorem row_100_39 : Rows 100 39 42 := block run_100_39

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_89_0 : PLift (cut 101 89 0 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_89_0 : cut 101 89 0 9 = true := vizMemCalc_run_101_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_89_1 : PLift (cut 101 89 9 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_101_89_1 : cut 101 89 9 8 = true := vizMemCalc_run_101_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_101_89_2 : PLift (rest 101 89 17 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_101_89_2 : rest 101 89 17 = true := vizMemCalc_run_101_89_2.down
theorem row_101_89 : Rows 101 89 90 := single (bind run_101_89_0 (bind run_101_89_1 run_101_89_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_25_0 : PLift (cut 102 25 0 13 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_102_25_0 : cut 102 25 0 13 = true := vizMemCalc_run_102_25_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_102_25_1 : PLift (rest 102 25 13 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_102_25_1 : rest 102 25 13 = true := vizMemCalc_run_102_25_1.down
theorem row_102_25 : Rows 102 25 26 := single (bind run_102_25_0 run_102_25_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_22_0 : PLift (cut 104 22 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_104_22_0 : cut 104 22 0 7 = true := vizMemCalc_run_104_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_104_22_1 : PLift (rest 104 22 7 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_104_22_1 : rest 104 22 7 = true := vizMemCalc_run_104_22_1.down
theorem row_104_22 : Rows 104 22 23 := single (bind run_104_22_0 run_104_22_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_57_0 : PLift (cut 105 57 0 14 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_57_0 : cut 105 57 0 14 = true := vizMemCalc_run_105_57_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_57_1 : PLift (cut 105 57 14 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_105_57_1 : cut 105 57 14 10 = true := vizMemCalc_run_105_57_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_105_57_2 : PLift (rest 105 57 24 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_105_57_2 : rest 105 57 24 = true := vizMemCalc_run_105_57_2.down
theorem row_105_57 : Rows 105 57 58 := single (bind run_105_57_0 (bind run_105_57_1 run_105_57_2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_5 : PLift (many 113 5 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_113_5 : many 113 5 2 = true := vizMemCalc_run_113_5.down
theorem row_113_5 : Rows 113 5 7 := block run_113_5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_113_21_0 : PLift (rest 113 21 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_113_21_0 : rest 113 21 0 = true := vizMemCalc_run_113_21_0.down
theorem row_113_21 : Rows 113 21 22 := single run_113_21_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_118_64_0 : PLift (rest 118 64 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_118_64_0 : rest 118 64 0 = true := vizMemCalc_run_118_64_0.down
theorem row_118_64 : Rows 118 64 65 := single run_118_64_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_0_0 : PLift (cut 119 0 0 23 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_0_0 : cut 119 0 0 23 = true := vizMemCalc_run_119_0_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_0_1 : PLift (rest 119 0 23 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_0_1 : rest 119 0 23 = true := vizMemCalc_run_119_0_1.down
theorem row_119_0 : Rows 119 0 1 := single (bind run_119_0_0 run_119_0_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_0 : PLift (cut 119 9 0 4 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_0 : cut 119 9 0 4 = true := vizMemCalc_run_119_9_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_1 : PLift (cut 119 9 4 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_1 : cut 119 9 4 2 = true := vizMemCalc_run_119_9_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_2 : PLift (cut 119 9 6 1 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_2 : cut 119 9 6 1 = true := vizMemCalc_run_119_9_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_3 : PLift (cut 119 9 7 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_3 : cut 119 9 7 8 = true := vizMemCalc_run_119_9_3.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_4 : PLift (cut 119 9 15 3 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_4 : cut 119 9 15 3 = true := vizMemCalc_run_119_9_4.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_5 : PLift (cut 119 9 18 2 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_5 : cut 119 9 18 2 = true := vizMemCalc_run_119_9_5.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_6 : PLift (cut 119 9 20 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_9_6 : cut 119 9 20 9 = true := vizMemCalc_run_119_9_6.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_9_7 : PLift (rest 119 9 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_9_7 : rest 119 9 29 = true := vizMemCalc_run_119_9_7.down
theorem row_119_9 : Rows 119 9 10 := single (bind run_119_9_0 (bind run_119_9_1 (bind run_119_9_2 (bind run_119_9_3 (bind run_119_9_4 (bind run_119_9_5 (bind run_119_9_6 run_119_9_7)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_19_0 : PLift (cut 119 19 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_19_0 : cut 119 19 0 28 = true := vizMemCalc_run_119_19_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_19_1 : PLift (rest 119 19 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_19_1 : rest 119 19 28 = true := vizMemCalc_run_119_19_1.down
theorem row_119_19 : Rows 119 19 20 := single (bind run_119_19_0 run_119_19_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_47_0 : PLift (cut 119 47 0 19 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_47_0 : cut 119 47 0 19 = true := vizMemCalc_run_119_47_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_47_1 : PLift (cut 119 47 19 9 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_47_1 : cut 119 47 19 9 = true := vizMemCalc_run_119_47_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_47_2 : PLift (cut 119 47 28 16 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_47_2 : cut 119 47 28 16 = true := vizMemCalc_run_119_47_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_47_3 : PLift (rest 119 47 44 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_47_3 : rest 119 47 44 = true := vizMemCalc_run_119_47_3.down
theorem row_119_47 : Rows 119 47 48 := single (bind run_119_47_0 (bind run_119_47_1 (bind run_119_47_2 run_119_47_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_89_0 : PLift (cut 119 89 0 7 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_89_0 : cut 119 89 0 7 = true := vizMemCalc_run_119_89_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_89_1 : PLift (cut 119 89 7 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_89_1 : cut 119 89 7 5 = true := vizMemCalc_run_119_89_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_89_2 : PLift (cut 119 89 12 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_89_2 : cut 119 89 12 10 = true := vizMemCalc_run_119_89_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_89_3 : PLift (rest 119 89 22 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_89_3 : rest 119 89 22 = true := vizMemCalc_run_119_89_3.down
theorem row_119_89 : Rows 119 89 90 := single (bind run_119_89_0 (bind run_119_89_1 (bind run_119_89_2 run_119_89_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_104_0 : PLift (cut 119 104 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_119_104_0 : cut 119 104 0 6 = true := vizMemCalc_run_119_104_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_119_104_1 : PLift (rest 119 104 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_119_104_1 : rest 119 104 6 = true := vizMemCalc_run_119_104_1.down
theorem row_119_104 : Rows 119 104 105 := single (bind run_119_104_0 run_119_104_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_22 : PLift (many 123 22 2 = true) :=
  ⟨batched (by decide +kernel)⟩
theorem run_123_22 : many 123 22 2 = true := vizMemCalc_run_123_22.down
theorem row_123_22 : Rows 123 22 24 := block run_123_22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_24_0 : PLift (cut 123 24 0 6 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_123_24_0 : cut 123 24 0 6 = true := vizMemCalc_run_123_24_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_123_24_1 : PLift (rest 123 24 6 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_123_24_1 : rest 123 24 6 = true := vizMemCalc_run_123_24_1.down
theorem row_123_24 : Rows 123 24 25 := single (bind run_123_24_0 run_123_24_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_124_25_0 : PLift (rest 124 25 0 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_124_25_0 : rest 124 25 0 = true := vizMemCalc_run_124_25_0.down
theorem row_124_25 : Rows 124 25 26 := single run_124_25_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_45_0 : PLift (cut 125 45 0 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_45_0 : cut 125 45 0 12 = true := vizMemCalc_run_125_45_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_45_1 : PLift (cut 125 45 12 5 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_45_1 : cut 125 45 12 5 = true := vizMemCalc_run_125_45_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_45_2 : PLift (cut 125 45 17 12 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_125_45_2 : cut 125 45 17 12 = true := vizMemCalc_run_125_45_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_125_45_3 : PLift (rest 125 45 29 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_125_45_3 : rest 125 45 29 = true := vizMemCalc_run_125_45_3.down
theorem row_125_45 : Rows 125 45 46 := single (bind run_125_45_0 (bind run_125_45_1 (bind run_125_45_2 run_125_45_3)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_8_0 : PLift (cut 129 8 0 28 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_8_0 : cut 129 8 0 28 = true := vizMemCalc_run_129_8_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_8_1 : PLift (rest 129 8 28 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_8_1 : rest 129 8 28 = true := vizMemCalc_run_129_8_1.down
theorem row_129_8 : Rows 129 8 9 := single (bind run_129_8_0 run_129_8_1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_22_0 : PLift (cut 129 22 0 18 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_22_0 : cut 129 22 0 18 = true := vizMemCalc_run_129_22_0.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_22_1 : PLift (cut 129 22 18 8 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_22_1 : cut 129 22 18 8 = true := vizMemCalc_run_129_22_1.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_22_2 : PLift (cut 129 22 26 10 = true) :=
  ⟨loaded (by decide +kernel)⟩
theorem run_129_22_2 : cut 129 22 26 10 = true := vizMemCalc_run_129_22_2.down
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def vizMemCalc_run_129_22_3 : PLift (rest 129 22 36 = true) :=
  ⟨completed (by decide +kernel)⟩
theorem run_129_22_3 : rest 129 22 36 = true := vizMemCalc_run_129_22_3.down
theorem row_129_22 : Rows 129 22 23 := single (bind run_129_22_0 (bind run_129_22_1 (bind run_129_22_2 run_129_22_3)))


end KTen.SupportBatch
