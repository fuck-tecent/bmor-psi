import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_48_0 : PLift (cut 45 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_48_1 : PLift (rest 45 48 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_48 : Rows 45 48 49 := single (bind c_45_48_0.down c_45_48_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_54 : PLift (many 45 54 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_54 : Rows 45 54 55 := block c_45_54.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_63_0 : PLift (cut 45 63 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_63_1 : PLift (cut 45 63 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_63_2 : PLift (rest 45 63 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_63 : Rows 45 63 64 := single (bind c_45_63_0.down (bind c_45_63_1.down c_45_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_64_0 : PLift (cut 45 64 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_64_1 : PLift (rest 45 64 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_64 : Rows 45 64 65 := single (bind c_45_64_0.down c_45_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_73 : PLift (many 45 73 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_73 : Rows 45 73 76 := block c_45_73.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_78_0 : PLift (cut 45 78 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_78_1 : PLift (rest 45 78 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_78 : Rows 45 78 79 := single (bind c_45_78_0.down c_45_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_97 : PLift (many 45 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_97 : Rows 45 97 98 := block c_45_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_102_0 : PLift (cut 45 102 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_102_1 : PLift (rest 45 102 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_102 : Rows 45 102 103 := single (bind c_45_102_0.down c_45_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_21_0 : PLift (cut 46 21 0 50 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_21_1 : PLift (rest 46 21 50 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_21 : Rows 46 21 22 := single (bind c_46_21_0.down c_46_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_37_0 : PLift (cut 46 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_37_1 : PLift (rest 46 37 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_37 : Rows 46 37 38 := single (bind c_46_37_0.down c_46_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_38_0 : PLift (cut 46 38 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_38_1 : PLift (rest 46 38 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_38 : Rows 46 38 39 := single (bind c_46_38_0.down c_46_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_55_0 : PLift (cut 46 55 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_55_1 : PLift (cut 46 55 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_55_2 : PLift (cut 46 55 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_55_3 : PLift (rest 46 55 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_55 : Rows 46 55 56 := single (bind c_46_55_0.down (bind c_46_55_1.down (bind c_46_55_2.down c_46_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_65_0 : PLift (cut 46 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_65_1 : PLift (cut 46 65 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_65_2 : PLift (cut 46 65 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_65_3 : PLift (cut 46 65 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_65_4 : PLift (rest 46 65 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_65 : Rows 46 65 66 := single (bind c_46_65_0.down (bind c_46_65_1.down (bind c_46_65_2.down (bind c_46_65_3.down c_46_65_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_69_0 : PLift (cut 46 69 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_69_1 : PLift (cut 46 69 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_69_2 : PLift (cut 46 69 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_69_3 : PLift (rest 46 69 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_69 : Rows 46 69 70 := single (bind c_46_69_0.down (bind c_46_69_1.down (bind c_46_69_2.down c_46_69_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_85 : PLift (many 46 85 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_85 : Rows 46 85 89 := block c_46_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_93 : PLift (many 46 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_93 : Rows 46 93 94 := block c_46_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_101 : PLift (many 46 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_101 : Rows 46 101 102 := block c_46_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_14 : PLift (many 47 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_14 : Rows 47 14 15 := block c_47_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_0 : PLift (cut 47 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_1 : PLift (cut 47 20 8 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_2 : PLift (cut 47 20 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_3 : PLift (cut 47 20 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_4 : PLift (cut 47 20 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_5 : PLift (cut 47 20 35 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_20_6 : PLift (rest 47 20 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_20 : Rows 47 20 21 := single (bind c_47_20_0.down (bind c_47_20_1.down (bind c_47_20_2.down (bind c_47_20_3.down (bind c_47_20_4.down (bind c_47_20_5.down c_47_20_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_0 : PLift (cut 47 36 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_1 : PLift (cut 47 36 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_2 : PLift (cut 47 36 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_3 : PLift (cut 47 36 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_4 : PLift (cut 47 36 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_5 : PLift (cut 47 36 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_6 : PLift (cut 47 36 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_7 : PLift (cut 47 36 39 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_8 : PLift (cut 47 36 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_36_9 : PLift (rest 47 36 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_36 : Rows 47 36 37 := single (bind c_47_36_0.down (bind c_47_36_1.down (bind c_47_36_2.down (bind c_47_36_3.down (bind c_47_36_4.down (bind c_47_36_5.down (bind c_47_36_6.down (bind c_47_36_7.down (bind c_47_36_8.down c_47_36_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_40_0 : PLift (cut 47 40 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_40_1 : PLift (cut 47 40 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_40_2 : PLift (cut 47 40 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_40_3 : PLift (cut 47 40 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_40_4 : PLift (rest 47 40 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_40 : Rows 47 40 41 := single (bind c_47_40_0.down (bind c_47_40_1.down (bind c_47_40_2.down (bind c_47_40_3.down c_47_40_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_42_0 : PLift (cut 47 42 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_42_1 : PLift (cut 47 42 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_42_2 : PLift (rest 47 42 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_42 : Rows 47 42 43 := single (bind c_47_42_0.down (bind c_47_42_1.down c_47_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_0 : PLift (cut 47 44 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_1 : PLift (cut 47 44 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_2 : PLift (cut 47 44 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_3 : PLift (cut 47 44 18 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_4 : PLift (cut 47 44 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_5 : PLift (cut 47 44 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_6 : PLift (cut 47 44 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_44_7 : PLift (rest 47 44 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_44 : Rows 47 44 45 := single (bind c_47_44_0.down (bind c_47_44_1.down (bind c_47_44_2.down (bind c_47_44_3.down (bind c_47_44_4.down (bind c_47_44_5.down (bind c_47_44_6.down c_47_44_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_62_0 : PLift (cut 47 62 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_62_1 : PLift (cut 47 62 5 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_62_2 : PLift (cut 47 62 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_62_3 : PLift (rest 47 62 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_62 : Rows 47 62 63 := single (bind c_47_62_0.down (bind c_47_62_1.down (bind c_47_62_2.down c_47_62_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_63_0 : PLift (cut 47 63 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_63_1 : PLift (cut 47 63 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_63_2 : PLift (cut 47 63 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_63_3 : PLift (cut 47 63 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_63_4 : PLift (rest 47 63 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_63 : Rows 47 63 64 := single (bind c_47_63_0.down (bind c_47_63_1.down (bind c_47_63_2.down (bind c_47_63_3.down c_47_63_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_0 : PLift (cut 47 64 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_1 : PLift (cut 47 64 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_2 : PLift (cut 47 64 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_3 : PLift (cut 47 64 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_4 : PLift (cut 47 64 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_64_5 : PLift (rest 47 64 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_64 : Rows 47 64 65 := single (bind c_47_64_0.down (bind c_47_64_1.down (bind c_47_64_2.down (bind c_47_64_3.down (bind c_47_64_4.down c_47_64_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_113_0 : PLift (cut 47 113 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_113_1 : PLift (cut 47 113 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_113_2 : PLift (rest 47 113 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_113 : Rows 47 113 114 := single (bind c_47_113_0.down (bind c_47_113_1.down c_47_113_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_0 : PLift (cut 48 16 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_1 : PLift (cut 48 16 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_2 : PLift (cut 48 16 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_3 : PLift (cut 48 16 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_4 : PLift (cut 48 16 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_5 : PLift (cut 48 16 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_6 : PLift (cut 48 16 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_7 : PLift (cut 48 16 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_8 : PLift (cut 48 16 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_9 : PLift (cut 48 16 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_10 : PLift (cut 48 16 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_11 : PLift (cut 48 16 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_12 : PLift (cut 48 16 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_13 : PLift (cut 48 16 32 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_16_14 : PLift (rest 48 16 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_16 : Rows 48 16 17 := single (bind c_48_16_0.down (bind c_48_16_1.down (bind c_48_16_2.down (bind c_48_16_3.down (bind c_48_16_4.down (bind c_48_16_5.down (bind c_48_16_6.down (bind c_48_16_7.down (bind c_48_16_8.down (bind c_48_16_9.down (bind c_48_16_10.down (bind c_48_16_11.down (bind c_48_16_12.down (bind c_48_16_13.down c_48_16_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_0 : PLift (cut 48 19 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_1 : PLift (cut 48 19 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_2 : PLift (cut 48 19 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_3 : PLift (cut 48 19 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_4 : PLift (cut 48 19 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_5 : PLift (cut 48 19 28 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_6 : PLift (cut 48 19 36 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_19_7 : PLift (rest 48 19 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_19 : Rows 48 19 20 := single (bind c_48_19_0.down (bind c_48_19_1.down (bind c_48_19_2.down (bind c_48_19_3.down (bind c_48_19_4.down (bind c_48_19_5.down (bind c_48_19_6.down c_48_19_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_47 : PLift (many 48 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_47 : Rows 48 47 48 := block c_48_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_0 : PLift (cut 48 75 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_1 : PLift (cut 48 75 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_2 : PLift (cut 48 75 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_3 : PLift (cut 48 75 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_4 : PLift (cut 48 75 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_75_5 : PLift (rest 48 75 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_75 : Rows 48 75 76 := single (bind c_48_75_0.down (bind c_48_75_1.down (bind c_48_75_2.down (bind c_48_75_3.down (bind c_48_75_4.down c_48_75_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_89_0 : PLift (cut 48 89 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_89_1 : PLift (rest 48 89 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_89 : Rows 48 89 90 := single (bind c_48_89_0.down c_48_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_93 : PLift (many 48 93 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_93 : Rows 48 93 94 := block c_48_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_12_0 : PLift (cut 49 12 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_12_1 : PLift (rest 49 12 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_12 : Rows 49 12 13 := single (bind c_49_12_0.down c_49_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_17_0 : PLift (cut 49 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_17_1 : PLift (cut 49 17 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_17_2 : PLift (rest 49 17 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_17 : Rows 49 17 18 := single (bind c_49_17_0.down (bind c_49_17_1.down c_49_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_25_0 : PLift (cut 49 25 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_25_1 : PLift (rest 49 25 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_25 : Rows 49 25 26 := single (bind c_49_25_0.down c_49_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_35_0 : PLift (cut 49 35 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_35_1 : PLift (cut 49 35 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_35_2 : PLift (cut 49 35 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_35_3 : PLift (cut 49 35 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_35_4 : PLift (rest 49 35 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_35 : Rows 49 35 36 := single (bind c_49_35_0.down (bind c_49_35_1.down (bind c_49_35_2.down (bind c_49_35_3.down c_49_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_39 : PLift (many 49 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_39 : Rows 49 39 40 := block c_49_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_51_0 : PLift (cut 49 51 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_51_1 : PLift (rest 49 51 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_51 : Rows 49 51 52 := single (bind c_49_51_0.down c_49_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_69_0 : PLift (cut 49 69 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_69_1 : PLift (cut 49 69 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_69_2 : PLift (rest 49 69 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_69 : Rows 49 69 70 := single (bind c_49_69_0.down (bind c_49_69_1.down c_49_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_84_0 : PLift (cut 49 84 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_84_1 : PLift (cut 49 84 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_84_2 : PLift (rest 49 84 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_84 : Rows 49 84 85 := single (bind c_49_84_0.down (bind c_49_84_1.down c_49_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_90_0 : PLift (cut 49 90 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_90_1 : PLift (rest 49 90 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_90 : Rows 49 90 91 := single (bind c_49_90_0.down c_49_90_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_115 : PLift (many 49 115 37 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_115 : Rows 49 115 152 := block c_49_115.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_10 : PLift (many 50 10 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_10 : Rows 50 10 12 := block c_50_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_15_0 : PLift (cut 50 15 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_15_1 : PLift (cut 50 15 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_15_2 : PLift (rest 50 15 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_15 : Rows 50 15 16 := single (bind c_50_15_0.down (bind c_50_15_1.down c_50_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_28_0 : PLift (cut 50 28 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_28_1 : PLift (rest 50 28 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_28 : Rows 50 28 29 := single (bind c_50_28_0.down c_50_28_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_10 : PLift (many 51 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_10 : Rows 51 10 11 := block c_51_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_0 : PLift (cut 51 23 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_1 : PLift (cut 51 23 13 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_2 : PLift (cut 51 23 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_3 : PLift (cut 51 23 32 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_4 : PLift (cut 51 23 43 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_23_5 : PLift (rest 51 23 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_23 : Rows 51 23 24 := single (bind c_51_23_0.down (bind c_51_23_1.down (bind c_51_23_2.down (bind c_51_23_3.down (bind c_51_23_4.down c_51_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_25_0 : PLift (cut 51 25 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_25_1 : PLift (rest 51 25 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_25 : Rows 51 25 26 := single (bind c_51_25_0.down c_51_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_44_0 : PLift (cut 51 44 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_44_1 : PLift (cut 51 44 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_44_2 : PLift (rest 51 44 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_44 : Rows 51 44 45 := single (bind c_51_44_0.down (bind c_51_44_1.down c_51_44_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_68_0 : PLift (cut 51 68 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_68_1 : PLift (cut 51 68 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_68_2 : PLift (cut 51 68 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_68_3 : PLift (rest 51 68 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_68 : Rows 51 68 69 := single (bind c_51_68_0.down (bind c_51_68_1.down (bind c_51_68_2.down c_51_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_74_0 : PLift (cut 51 74 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_74_1 : PLift (cut 51 74 11 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_74_2 : PLift (rest 51 74 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_74 : Rows 51 74 75 := single (bind c_51_74_0.down (bind c_51_74_1.down c_51_74_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_85 : PLift (many 51 85 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_85 : Rows 51 85 87 := block c_51_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_97 : PLift (many 51 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_97 : Rows 51 97 98 := block c_51_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_106 : PLift (many 51 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_106 : Rows 51 106 107 := block c_51_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_0 : PLift (cut 52 32 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_1 : PLift (cut 52 32 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_2 : PLift (cut 52 32 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_3 : PLift (cut 52 32 29 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_4 : PLift (cut 52 32 37 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_32_5 : PLift (rest 52 32 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_32 : Rows 52 32 33 := single (bind c_52_32_0.down (bind c_52_32_1.down (bind c_52_32_2.down (bind c_52_32_3.down (bind c_52_32_4.down c_52_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_51_0 : PLift (cut 52 51 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_51_1 : PLift (cut 52 51 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_51_2 : PLift (cut 52 51 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_51_3 : PLift (rest 52 51 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_51 : Rows 52 51 52 := single (bind c_52_51_0.down (bind c_52_51_1.down (bind c_52_51_2.down c_52_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_75 : PLift (many 52 75 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_75 : Rows 52 75 80 := block c_52_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_91_0 : PLift (cut 52 91 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_91_1 : PLift (rest 52 91 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_91 : Rows 52 91 92 := single (bind c_52_91_0.down c_52_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_77_0 : PLift (cut 53 77 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_77_1 : PLift (rest 53 77 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_77 : Rows 53 77 78 := single (bind c_53_77_0.down c_53_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_25_0 : PLift (cut 54 25 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_25_1 : PLift (rest 54 25 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_25 : Rows 54 25 26 := single (bind c_54_25_0.down c_54_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_37 : PLift (many 54 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_37 : Rows 54 37 38 := block c_54_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_45_0 : PLift (cut 54 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_45_1 : PLift (rest 54 45 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_45 : Rows 54 45 46 := single (bind c_54_45_0.down c_54_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_46_0 : PLift (cut 54 46 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_46_1 : PLift (cut 54 46 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_46_2 : PLift (cut 54 46 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_46_3 : PLift (cut 54 46 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_46_4 : PLift (rest 54 46 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_46 : Rows 54 46 47 := single (bind c_54_46_0.down (bind c_54_46_1.down (bind c_54_46_2.down (bind c_54_46_3.down c_54_46_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_64_0 : PLift (cut 54 64 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_64_1 : PLift (cut 54 64 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_64_2 : PLift (rest 54 64 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_64 : Rows 54 64 65 := single (bind c_54_64_0.down (bind c_54_64_1.down c_54_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_67_0 : PLift (cut 54 67 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_67_1 : PLift (cut 54 67 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_67_2 : PLift (cut 54 67 15 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_67_3 : PLift (rest 54 67 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_67 : Rows 54 67 68 := single (bind c_54_67_0.down (bind c_54_67_1.down (bind c_54_67_2.down c_54_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_104 : PLift (many 54 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_104 : Rows 54 104 105 := block c_54_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_110 : PLift (many 54 110 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_110 : Rows 54 110 146 := block c_54_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_0 : PLift (cut 55 5 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_1 : PLift (cut 55 5 9 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_2 : PLift (cut 55 5 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_3 : PLift (cut 55 5 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_4 : PLift (cut 55 5 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_5 : PLift (cut 55 5 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_5_6 : PLift (rest 55 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_5 : Rows 55 5 6 := single (bind c_55_5_0.down (bind c_55_5_1.down (bind c_55_5_2.down (bind c_55_5_3.down (bind c_55_5_4.down (bind c_55_5_5.down c_55_5_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_10 : PLift (many 55 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_10 : Rows 55 10 11 := block c_55_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_0 : PLift (cut 55 15 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_1 : PLift (cut 55 15 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_2 : PLift (cut 55 15 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_3 : PLift (cut 55 15 19 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_4 : PLift (cut 55 15 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_5 : PLift (cut 55 15 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_6 : PLift (cut 55 15 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_7 : PLift (cut 55 15 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_8 : PLift (cut 55 15 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_15_9 : PLift (rest 55 15 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_15 : Rows 55 15 16 := single (bind c_55_15_0.down (bind c_55_15_1.down (bind c_55_15_2.down (bind c_55_15_3.down (bind c_55_15_4.down (bind c_55_15_5.down (bind c_55_15_6.down (bind c_55_15_7.down (bind c_55_15_8.down c_55_15_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_0 : PLift (cut 55 32 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_1 : PLift (cut 55 32 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_2 : PLift (cut 55 32 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_3 : PLift (cut 55 32 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_4 : PLift (cut 55 32 27 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_5 : PLift (cut 55 32 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_6 : PLift (cut 55 32 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_32_7 : PLift (rest 55 32 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_32 : Rows 55 32 33 := single (bind c_55_32_0.down (bind c_55_32_1.down (bind c_55_32_2.down (bind c_55_32_3.down (bind c_55_32_4.down (bind c_55_32_5.down (bind c_55_32_6.down c_55_32_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_0 : PLift (cut 55 41 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_1 : PLift (cut 55 41 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_2 : PLift (cut 55 41 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_3 : PLift (cut 55 41 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_4 : PLift (cut 55 41 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_41_5 : PLift (rest 55 41 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_41 : Rows 55 41 42 := single (bind c_55_41_0.down (bind c_55_41_1.down (bind c_55_41_2.down (bind c_55_41_3.down (bind c_55_41_4.down c_55_41_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_0 : PLift (cut 55 53 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_1 : PLift (cut 55 53 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_2 : PLift (cut 55 53 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_3 : PLift (cut 55 53 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_4 : PLift (cut 55 53 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_53_5 : PLift (rest 55 53 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_53 : Rows 55 53 54 := single (bind c_55_53_0.down (bind c_55_53_1.down (bind c_55_53_2.down (bind c_55_53_3.down (bind c_55_53_4.down c_55_53_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_68_0 : PLift (cut 55 68 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_68_1 : PLift (rest 55 68 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_68 : Rows 55 68 69 := single (bind c_55_68_0.down c_55_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_0 : PLift (cut 55 75 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_1 : PLift (cut 55 75 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_2 : PLift (cut 55 75 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_3 : PLift (cut 55 75 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_4 : PLift (cut 55 75 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_5 : PLift (cut 55 75 7 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_6 : PLift (cut 55 75 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_7 : PLift (cut 55 75 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_8 : PLift (cut 55 75 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_75_9 : PLift (rest 55 75 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_75 : Rows 55 75 76 := single (bind c_55_75_0.down (bind c_55_75_1.down (bind c_55_75_2.down (bind c_55_75_3.down (bind c_55_75_4.down (bind c_55_75_5.down (bind c_55_75_6.down (bind c_55_75_7.down (bind c_55_75_8.down c_55_75_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_94_0 : PLift (cut 55 94 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_94_1 : PLift (rest 55 94 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_94 : Rows 55 94 95 := single (bind c_55_94_0.down c_55_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_95_0 : PLift (cut 55 95 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_95_1 : PLift (cut 55 95 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_95_2 : PLift (rest 55 95 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_95 : Rows 55 95 96 := single (bind c_55_95_0.down (bind c_55_95_1.down c_55_95_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_0 : PLift (cut 56 5 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_1 : PLift (cut 56 5 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_2 : PLift (cut 56 5 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_3 : PLift (cut 56 5 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_4 : PLift (cut 56 5 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_5 : PLift (cut 56 5 24 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_5_6 : PLift (rest 56 5 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_5 : Rows 56 5 6 := single (bind c_56_5_0.down (bind c_56_5_1.down (bind c_56_5_2.down (bind c_56_5_3.down (bind c_56_5_4.down (bind c_56_5_5.down c_56_5_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_0 : PLift (cut 56 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_1 : PLift (cut 56 12 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_2 : PLift (cut 56 12 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_3 : PLift (cut 56 12 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_4 : PLift (cut 56 12 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_5 : PLift (cut 56 12 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_6 : PLift (cut 56 12 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_7 : PLift (cut 56 12 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_8 : PLift (cut 56 12 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_9 : PLift (cut 56 12 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_10 : PLift (cut 56 12 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_12_11 : PLift (rest 56 12 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_12 : Rows 56 12 13 := single (bind c_56_12_0.down (bind c_56_12_1.down (bind c_56_12_2.down (bind c_56_12_3.down (bind c_56_12_4.down (bind c_56_12_5.down (bind c_56_12_6.down (bind c_56_12_7.down (bind c_56_12_8.down (bind c_56_12_9.down (bind c_56_12_10.down c_56_12_11.down)))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_0 : PLift (cut 56 31 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_1 : PLift (cut 56 31 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_2 : PLift (cut 56 31 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_3 : PLift (cut 56 31 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_4 : PLift (cut 56 31 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_5 : PLift (cut 56 31 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_6 : PLift (cut 56 31 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_7 : PLift (cut 56 31 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_8 : PLift (cut 56 31 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_9 : PLift (cut 56 31 40 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_31_10 : PLift (rest 56 31 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_31 : Rows 56 31 32 := single (bind c_56_31_0.down (bind c_56_31_1.down (bind c_56_31_2.down (bind c_56_31_3.down (bind c_56_31_4.down (bind c_56_31_5.down (bind c_56_31_6.down (bind c_56_31_7.down (bind c_56_31_8.down (bind c_56_31_9.down c_56_31_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_34_0 : PLift (cut 56 34 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_34_1 : PLift (cut 56 34 21 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_34_2 : PLift (rest 56 34 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_34 : Rows 56 34 35 := single (bind c_56_34_0.down (bind c_56_34_1.down c_56_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_41 : PLift (many 56 41 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_41 : Rows 56 41 43 := block c_56_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_57_0 : PLift (cut 56 57 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_57_1 : PLift (cut 56 57 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_57_2 : PLift (rest 56 57 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_57 : Rows 56 57 58 := single (bind c_56_57_0.down (bind c_56_57_1.down c_56_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_58_0 : PLift (cut 56 58 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_58_1 : PLift (cut 56 58 5 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_58_2 : PLift (cut 56 58 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_58_3 : PLift (cut 56 58 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_58_4 : PLift (rest 56 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_58 : Rows 56 58 59 := single (bind c_56_58_0.down (bind c_56_58_1.down (bind c_56_58_2.down (bind c_56_58_3.down c_56_58_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_60_0 : PLift (cut 56 60 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_60_1 : PLift (cut 56 60 4 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_60_2 : PLift (cut 56 60 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_60_3 : PLift (rest 56 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_60 : Rows 56 60 61 := single (bind c_56_60_0.down (bind c_56_60_1.down (bind c_56_60_2.down c_56_60_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_62_0 : PLift (cut 56 62 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_62_1 : PLift (rest 56 62 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_62 : Rows 56 62 63 := single (bind c_56_62_0.down c_56_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_65_0 : PLift (cut 56 65 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_65_1 : PLift (cut 56 65 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_65_2 : PLift (cut 56 65 13 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_65_3 : PLift (rest 56 65 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_65 : Rows 56 65 66 := single (bind c_56_65_0.down (bind c_56_65_1.down (bind c_56_65_2.down c_56_65_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_92_0 : PLift (cut 56 92 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_92_1 : PLift (cut 56 92 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_92_2 : PLift (rest 56 92 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_92 : Rows 56 92 93 := single (bind c_56_92_0.down (bind c_56_92_1.down c_56_92_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_106_0 : PLift (cut 56 106 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_106_1 : PLift (cut 56 106 1 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_106_2 : PLift (rest 56 106 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_106 : Rows 56 106 107 := single (bind c_56_106_0.down (bind c_56_106_1.down c_56_106_2.down))

end KThree.SupportBatch3
