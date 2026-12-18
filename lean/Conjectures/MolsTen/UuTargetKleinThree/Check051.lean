import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_5 : PLift (many 45 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_5 : Rows 45 5 6 := block c_45_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_9_0 : PLift (cut 45 9 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_9_1 : PLift (rest 45 9 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_9 : Rows 45 9 10 := single (bind c_45_9_0.down c_45_9_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_10_0 : PLift (cut 45 10 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_10_1 : PLift (rest 45 10 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_10 : Rows 45 10 11 := single (bind c_45_10_0.down c_45_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_13_0 : PLift (cut 45 13 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_13_1 : PLift (cut 45 13 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_13_2 : PLift (cut 45 13 20 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_13_3 : PLift (rest 45 13 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_13 : Rows 45 13 14 := single (bind c_45_13_0.down (bind c_45_13_1.down (bind c_45_13_2.down c_45_13_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_0 : PLift (cut 45 40 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_1 : PLift (cut 45 40 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_2 : PLift (cut 45 40 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_3 : PLift (cut 45 40 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_4 : PLift (cut 45 40 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_40_5 : PLift (rest 45 40 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_40 : Rows 45 40 41 := single (bind c_45_40_0.down (bind c_45_40_1.down (bind c_45_40_2.down (bind c_45_40_3.down (bind c_45_40_4.down c_45_40_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_47_0 : PLift (cut 45 47 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_47_1 : PLift (cut 45 47 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_47_2 : PLift (cut 45 47 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_47_3 : PLift (cut 45 47 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_47_4 : PLift (rest 45 47 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_47 : Rows 45 47 48 := single (bind c_45_47_0.down (bind c_45_47_1.down (bind c_45_47_2.down (bind c_45_47_3.down c_45_47_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_83 : PLift (many 45 83 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_83 : Rows 45 83 85 := block c_45_83.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_92 : PLift (many 45 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_92 : Rows 45 92 93 := block c_45_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_93 : PLift (many 45 93 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_93 : Rows 45 93 95 := block c_45_93.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_15_0 : PLift (cut 46 15 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_15_1 : PLift (cut 46 15 18 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_15_2 : PLift (cut 46 15 33 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_15_3 : PLift (rest 46 15 52 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_15 : Rows 46 15 16 := single (bind c_46_15_0.down (bind c_46_15_1.down (bind c_46_15_2.down c_46_15_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_47 : PLift (many 46 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_47 : Rows 46 47 48 := block c_46_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_48_0 : PLift (cut 46 48 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_48_1 : PLift (cut 46 48 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_48_2 : PLift (rest 46 48 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_48 : Rows 46 48 49 := single (bind c_46_48_0.down (bind c_46_48_1.down c_46_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_51_0 : PLift (cut 46 51 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_51_1 : PLift (cut 46 51 10 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_51_2 : PLift (rest 46 51 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_51 : Rows 46 51 52 := single (bind c_46_51_0.down (bind c_46_51_1.down c_46_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_72_0 : PLift (cut 46 72 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_72_1 : PLift (cut 46 72 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_72_2 : PLift (cut 46 72 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_72_3 : PLift (cut 46 72 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_72_4 : PLift (rest 46 72 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_72 : Rows 46 72 73 := single (bind c_46_72_0.down (bind c_46_72_1.down (bind c_46_72_2.down (bind c_46_72_3.down c_46_72_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_90 : PLift (many 46 90 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_90 : Rows 46 90 91 := block c_46_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_108_0 : PLift (cut 46 108 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_108_1 : PLift (rest 46 108 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_108 : Rows 46 108 109 := single (bind c_46_108_0.down c_46_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_0 : PLift (many 47 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_0 : Rows 47 0 1 := block c_47_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_0 : PLift (cut 47 5 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_1 : PLift (cut 47 5 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_2 : PLift (cut 47 5 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_3 : PLift (cut 47 5 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_4 : PLift (cut 47 5 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_5_5 : PLift (rest 47 5 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_5 : Rows 47 5 6 := single (bind c_47_5_0.down (bind c_47_5_1.down (bind c_47_5_2.down (bind c_47_5_3.down (bind c_47_5_4.down c_47_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_0 : PLift (cut 47 9 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_1 : PLift (cut 47 9 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_2 : PLift (cut 47 9 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_3 : PLift (cut 47 9 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_4 : PLift (cut 47 9 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_5 : PLift (cut 47 9 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_6 : PLift (cut 47 9 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_7 : PLift (cut 47 9 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_8 : PLift (cut 47 9 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_9 : PLift (cut 47 9 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_9_10 : PLift (rest 47 9 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_9 : Rows 47 9 10 := single (bind c_47_9_0.down (bind c_47_9_1.down (bind c_47_9_2.down (bind c_47_9_3.down (bind c_47_9_4.down (bind c_47_9_5.down (bind c_47_9_6.down (bind c_47_9_7.down (bind c_47_9_8.down (bind c_47_9_9.down c_47_9_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_0 : PLift (cut 47 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_1 : PLift (cut 47 50 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_2 : PLift (cut 47 50 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_3 : PLift (cut 47 50 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_4 : PLift (cut 47 50 17 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_5 : PLift (cut 47 50 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_6 : PLift (cut 47 50 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_7 : PLift (cut 47 50 24 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_50_8 : PLift (rest 47 50 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_50 : Rows 47 50 51 := single (bind c_47_50_0.down (bind c_47_50_1.down (bind c_47_50_2.down (bind c_47_50_3.down (bind c_47_50_4.down (bind c_47_50_5.down (bind c_47_50_6.down (bind c_47_50_7.down c_47_50_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_52_0 : PLift (cut 47 52 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_52_1 : PLift (cut 47 52 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_52_2 : PLift (cut 47 52 16 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_52_3 : PLift (cut 47 52 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_52_4 : PLift (rest 47 52 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_52 : Rows 47 52 53 := single (bind c_47_52_0.down (bind c_47_52_1.down (bind c_47_52_2.down (bind c_47_52_3.down c_47_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_55_0 : PLift (cut 47 55 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_55_1 : PLift (cut 47 55 7 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_55_2 : PLift (cut 47 55 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_55_3 : PLift (cut 47 55 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_55_4 : PLift (rest 47 55 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_55 : Rows 47 55 56 := single (bind c_47_55_0.down (bind c_47_55_1.down (bind c_47_55_2.down (bind c_47_55_3.down c_47_55_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_59_0 : PLift (cut 47 59 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_59_1 : PLift (cut 47 59 9 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_59_2 : PLift (rest 47 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_59 : Rows 47 59 60 := single (bind c_47_59_0.down (bind c_47_59_1.down c_47_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_0 : PLift (cut 47 60 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_1 : PLift (cut 47 60 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_2 : PLift (cut 47 60 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_3 : PLift (cut 47 60 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_4 : PLift (cut 47 60 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_5 : PLift (cut 47 60 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_60_6 : PLift (rest 47 60 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_60 : Rows 47 60 61 := single (bind c_47_60_0.down (bind c_47_60_1.down (bind c_47_60_2.down (bind c_47_60_3.down (bind c_47_60_4.down (bind c_47_60_5.down c_47_60_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_66 : PLift (many 47 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_66 : Rows 47 66 67 := block c_47_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_92 : PLift (many 47 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_92 : Rows 47 92 93 := block c_47_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_97 : PLift (many 47 97 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_97 : Rows 47 97 99 := block c_47_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_99_0 : PLift (cut 47 99 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_99_1 : PLift (rest 47 99 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_99 : Rows 47 99 100 := single (bind c_47_99_0.down c_47_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_103_0 : PLift (cut 47 103 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_103_1 : PLift (cut 47 103 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_103_2 : PLift (rest 47 103 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_103 : Rows 47 103 104 := single (bind c_47_103_0.down (bind c_47_103_1.down c_47_103_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_105_0 : PLift (cut 47 105 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_105_1 : PLift (cut 47 105 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_105_2 : PLift (cut 47 105 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_105_3 : PLift (cut 47 105 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_105_4 : PLift (rest 47 105 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_105 : Rows 47 105 106 := single (bind c_47_105_0.down (bind c_47_105_1.down (bind c_47_105_2.down (bind c_47_105_3.down c_47_105_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_10 : PLift (many 48 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_10 : Rows 48 10 11 := block c_48_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_0 : PLift (cut 48 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_1 : PLift (cut 48 18 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_2 : PLift (cut 48 18 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_3 : PLift (cut 48 18 13 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_4 : PLift (cut 48 18 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_5 : PLift (cut 48 18 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_6 : PLift (cut 48 18 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_7 : PLift (cut 48 18 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_8 : PLift (cut 48 18 35 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_9 : PLift (cut 48 18 47 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_18_10 : PLift (rest 48 18 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_18 : Rows 48 18 19 := single (bind c_48_18_0.down (bind c_48_18_1.down (bind c_48_18_2.down (bind c_48_18_3.down (bind c_48_18_4.down (bind c_48_18_5.down (bind c_48_18_6.down (bind c_48_18_7.down (bind c_48_18_8.down (bind c_48_18_9.down c_48_18_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_0 : PLift (cut 48 45 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_1 : PLift (cut 48 45 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_2 : PLift (cut 48 45 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_3 : PLift (cut 48 45 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_4 : PLift (cut 48 45 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_45_5 : PLift (rest 48 45 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_45 : Rows 48 45 46 := single (bind c_48_45_0.down (bind c_48_45_1.down (bind c_48_45_2.down (bind c_48_45_3.down (bind c_48_45_4.down c_48_45_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_0 : PLift (cut 48 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_1 : PLift (cut 48 50 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_2 : PLift (cut 48 50 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_3 : PLift (cut 48 50 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_4 : PLift (cut 48 50 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_5 : PLift (cut 48 50 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_6 : PLift (cut 48 50 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_7 : PLift (cut 48 50 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_50_8 : PLift (rest 48 50 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_50 : Rows 48 50 51 := single (bind c_48_50_0.down (bind c_48_50_1.down (bind c_48_50_2.down (bind c_48_50_3.down (bind c_48_50_4.down (bind c_48_50_5.down (bind c_48_50_6.down (bind c_48_50_7.down c_48_50_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_56_0 : PLift (cut 48 56 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_56_1 : PLift (cut 48 56 5 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_56_2 : PLift (cut 48 56 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_56_3 : PLift (cut 48 56 28 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_56_4 : PLift (rest 48 56 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_56 : Rows 48 56 57 := single (bind c_48_56_0.down (bind c_48_56_1.down (bind c_48_56_2.down (bind c_48_56_3.down c_48_56_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_71 : PLift (many 48 71 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_71 : Rows 48 71 72 := block c_48_71.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_0 : PLift (cut 48 74 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_1 : PLift (cut 48 74 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_2 : PLift (cut 48 74 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_3 : PLift (cut 48 74 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_4 : PLift (cut 48 74 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_5 : PLift (cut 48 74 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_6 : PLift (cut 48 74 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_74_7 : PLift (rest 48 74 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_74 : Rows 48 74 75 := single (bind c_48_74_0.down (bind c_48_74_1.down (bind c_48_74_2.down (bind c_48_74_3.down (bind c_48_74_4.down (bind c_48_74_5.down (bind c_48_74_6.down c_48_74_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_84_0 : PLift (cut 48 84 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_84_1 : PLift (rest 48 84 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_84 : Rows 48 84 85 := single (bind c_48_84_0.down c_48_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_94 : PLift (many 48 94 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_94 : Rows 48 94 95 := block c_48_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_102_0 : PLift (cut 48 102 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_102_1 : PLift (cut 48 102 5 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_102_2 : PLift (rest 48 102 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_102 : Rows 48 102 103 := single (bind c_48_102_0.down (bind c_48_102_1.down c_48_102_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_0_0 : PLift (cut 49 0 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_0_1 : PLift (rest 49 0 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_0 : Rows 49 0 1 := single (bind c_49_0_0.down c_49_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_0 : PLift (cut 49 23 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_1 : PLift (cut 49 23 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_2 : PLift (cut 49 23 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_3 : PLift (cut 49 23 41 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_4 : PLift (cut 49 23 46 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_23_5 : PLift (rest 49 23 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_23 : Rows 49 23 24 := single (bind c_49_23_0.down (bind c_49_23_1.down (bind c_49_23_2.down (bind c_49_23_3.down (bind c_49_23_4.down c_49_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_0 : PLift (cut 49 32 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_1 : PLift (cut 49 32 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_2 : PLift (cut 49 32 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_3 : PLift (cut 49 32 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_4 : PLift (cut 49 32 15 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_5 : PLift (cut 49 32 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_6 : PLift (cut 49 32 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_7 : PLift (cut 49 32 35 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_8 : PLift (cut 49 32 41 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_32_9 : PLift (rest 49 32 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_32 : Rows 49 32 33 := single (bind c_49_32_0.down (bind c_49_32_1.down (bind c_49_32_2.down (bind c_49_32_3.down (bind c_49_32_4.down (bind c_49_32_5.down (bind c_49_32_6.down (bind c_49_32_7.down (bind c_49_32_8.down c_49_32_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_66_0 : PLift (cut 49 66 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_66_1 : PLift (cut 49 66 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_66_2 : PLift (cut 49 66 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_66_3 : PLift (rest 49 66 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_66 : Rows 49 66 67 := single (bind c_49_66_0.down (bind c_49_66_1.down (bind c_49_66_2.down c_49_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_91 : PLift (many 49 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_91 : Rows 49 91 92 := block c_49_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_2_0 : PLift (cut 50 2 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_2_1 : PLift (rest 50 2 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_2 : Rows 50 2 3 := single (bind c_50_2_0.down c_50_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_20_0 : PLift (cut 50 20 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_20_1 : PLift (rest 50 20 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_20 : Rows 50 20 21 := single (bind c_50_20_0.down c_50_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_40_0 : PLift (cut 50 40 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_40_1 : PLift (rest 50 40 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_40 : Rows 50 40 41 := single (bind c_50_40_0.down c_50_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_52 : PLift (many 50 52 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_52 : Rows 50 52 53 := block c_50_52.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_66 : PLift (many 50 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_66 : Rows 50 66 67 := block c_50_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_0 : PLift (many 51 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_0 : Rows 51 0 1 := block c_51_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_7 : PLift (many 51 7 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_7 : Rows 51 7 9 := block c_51_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_0 : PLift (cut 51 28 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_1 : PLift (cut 51 28 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_2 : PLift (cut 51 28 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_3 : PLift (cut 51 28 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_4 : PLift (cut 51 28 25 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_5 : PLift (cut 51 28 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_6 : PLift (cut 51 28 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_28_7 : PLift (rest 51 28 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_28 : Rows 51 28 29 := single (bind c_51_28_0.down (bind c_51_28_1.down (bind c_51_28_2.down (bind c_51_28_3.down (bind c_51_28_4.down (bind c_51_28_5.down (bind c_51_28_6.down c_51_28_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_34_0 : PLift (cut 51 34 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_34_1 : PLift (rest 51 34 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_34 : Rows 51 34 35 := single (bind c_51_34_0.down c_51_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_39_0 : PLift (cut 51 39 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_39_1 : PLift (cut 51 39 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_39_2 : PLift (rest 51 39 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_39 : Rows 51 39 40 := single (bind c_51_39_0.down (bind c_51_39_1.down c_51_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_57_0 : PLift (cut 51 57 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_57_1 : PLift (cut 51 57 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_57_2 : PLift (rest 51 57 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_57 : Rows 51 57 58 := single (bind c_51_57_0.down (bind c_51_57_1.down c_51_57_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_58_0 : PLift (cut 51 58 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_58_1 : PLift (cut 51 58 13 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_58_2 : PLift (rest 51 58 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_58 : Rows 51 58 59 := single (bind c_51_58_0.down (bind c_51_58_1.down c_51_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_59_0 : PLift (cut 51 59 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_59_1 : PLift (cut 51 59 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_59_2 : PLift (rest 51 59 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_59 : Rows 51 59 60 := single (bind c_51_59_0.down (bind c_51_59_1.down c_51_59_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_63_0 : PLift (cut 51 63 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_63_1 : PLift (cut 51 63 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_63_2 : PLift (rest 51 63 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_63 : Rows 51 63 64 := single (bind c_51_63_0.down (bind c_51_63_1.down c_51_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_75_0 : PLift (cut 51 75 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_75_1 : PLift (cut 51 75 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_75_2 : PLift (cut 51 75 7 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_75_3 : PLift (cut 51 75 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_75_4 : PLift (rest 51 75 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_75 : Rows 51 75 76 := single (bind c_51_75_0.down (bind c_51_75_1.down (bind c_51_75_2.down (bind c_51_75_3.down c_51_75_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_84_0 : PLift (cut 51 84 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_84_1 : PLift (rest 51 84 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_84 : Rows 51 84 85 := single (bind c_51_84_0.down c_51_84_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_87_0 : PLift (cut 51 87 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_87_1 : PLift (rest 51 87 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_87 : Rows 51 87 88 := single (bind c_51_87_0.down c_51_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_100 : PLift (many 51 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_100 : Rows 51 100 101 := block c_51_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_102_0 : PLift (cut 51 102 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_102_1 : PLift (rest 51 102 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_102 : Rows 51 102 103 := single (bind c_51_102_0.down c_51_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_14 : PLift (many 52 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_14 : Rows 52 14 15 := block c_52_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_40_0 : PLift (cut 52 40 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_40_1 : PLift (rest 52 40 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_40 : Rows 52 40 41 := single (bind c_52_40_0.down c_52_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_64_0 : PLift (cut 52 64 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_64_1 : PLift (cut 52 64 10 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_64_2 : PLift (rest 52 64 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_64 : Rows 52 64 65 := single (bind c_52_64_0.down (bind c_52_64_1.down c_52_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_73_0 : PLift (cut 52 73 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_73_1 : PLift (cut 52 73 16 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_73_2 : PLift (rest 52 73 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_73 : Rows 52 73 74 := single (bind c_52_73_0.down (bind c_52_73_1.down c_52_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_109 : PLift (many 52 109 41 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_109 : Rows 52 109 150 := block c_52_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_2_0 : PLift (cut 53 2 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_2_1 : PLift (cut 53 2 10 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_2_2 : PLift (rest 53 2 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_2 : Rows 53 2 3 := single (bind c_53_2_0.down (bind c_53_2_1.down c_53_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_50_0 : PLift (cut 53 50 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_50_1 : PLift (rest 53 50 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_50 : Rows 53 50 51 := single (bind c_53_50_0.down c_53_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_58 : PLift (many 53 58 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_58 : Rows 53 58 59 := block c_53_58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_0 : PLift (cut 55 2 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_1 : PLift (cut 55 2 4 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_2 : PLift (cut 55 2 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_3 : PLift (cut 55 2 18 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_4 : PLift (cut 55 2 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_5 : PLift (cut 55 2 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_2_6 : PLift (rest 55 2 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_2 : Rows 55 2 3 := single (bind c_55_2_0.down (bind c_55_2_1.down (bind c_55_2_2.down (bind c_55_2_3.down (bind c_55_2_4.down (bind c_55_2_5.down c_55_2_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_0 : PLift (cut 55 12 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_1 : PLift (cut 55 12 1 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_2 : PLift (cut 55 12 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_3 : PLift (cut 55 12 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_4 : PLift (cut 55 12 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_5 : PLift (cut 55 12 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_6 : PLift (cut 55 12 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_7 : PLift (cut 55 12 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_8 : PLift (cut 55 12 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_9 : PLift (cut 55 12 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_10 : PLift (cut 55 12 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_11 : PLift (cut 55 12 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_12 : PLift (cut 55 12 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_12_13 : PLift (rest 55 12 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_12 : Rows 55 12 13 := single (bind c_55_12_0.down (bind c_55_12_1.down (bind c_55_12_2.down (bind c_55_12_3.down (bind c_55_12_4.down (bind c_55_12_5.down (bind c_55_12_6.down (bind c_55_12_7.down (bind c_55_12_8.down (bind c_55_12_9.down (bind c_55_12_10.down (bind c_55_12_11.down (bind c_55_12_12.down c_55_12_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_62_0 : PLift (cut 55 62 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_62_1 : PLift (cut 55 62 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_62_2 : PLift (rest 55 62 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_62 : Rows 55 62 63 := single (bind c_55_62_0.down (bind c_55_62_1.down c_55_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_71_0 : PLift (cut 55 71 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_71_1 : PLift (cut 55 71 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_71_2 : PLift (cut 55 71 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_71_3 : PLift (cut 55 71 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_71_4 : PLift (rest 55 71 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_71 : Rows 55 71 72 := single (bind c_55_71_0.down (bind c_55_71_1.down (bind c_55_71_2.down (bind c_55_71_3.down c_55_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_90_0 : PLift (cut 55 90 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_90_1 : PLift (cut 55 90 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_90_2 : PLift (cut 55 90 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_90_3 : PLift (rest 55 90 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_90 : Rows 55 90 91 := single (bind c_55_90_0.down (bind c_55_90_1.down (bind c_55_90_2.down c_55_90_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_91 : PLift (many 55 91 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_91 : Rows 55 91 93 := block c_55_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_105_0 : PLift (cut 55 105 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_105_1 : PLift (cut 55 105 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_105_2 : PLift (rest 55 105 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_105 : Rows 55 105 106 := single (bind c_55_105_0.down (bind c_55_105_1.down c_55_105_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_110_0 : PLift (cut 55 110 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_110_1 : PLift (rest 55 110 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_110 : Rows 55 110 111 := single (bind c_55_110_0.down c_55_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_111_0 : PLift (cut 55 111 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_111_1 : PLift (cut 55 111 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_111_2 : PLift (rest 55 111 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_111 : Rows 55 111 112 := single (bind c_55_111_0.down (bind c_55_111_1.down c_55_111_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_0 : PLift (cut 56 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_1 : PLift (cut 56 18 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_2 : PLift (cut 56 18 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_3 : PLift (cut 56 18 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_4 : PLift (cut 56 18 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_5 : PLift (cut 56 18 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_6 : PLift (cut 56 18 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_7 : PLift (cut 56 18 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_8 : PLift (cut 56 18 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_9 : PLift (cut 56 18 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_10 : PLift (cut 56 18 38 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_11 : PLift (cut 56 18 41 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_12 : PLift (cut 56 18 43 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_18_13 : PLift (rest 56 18 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_18 : Rows 56 18 19 := single (bind c_56_18_0.down (bind c_56_18_1.down (bind c_56_18_2.down (bind c_56_18_3.down (bind c_56_18_4.down (bind c_56_18_5.down (bind c_56_18_6.down (bind c_56_18_7.down (bind c_56_18_8.down (bind c_56_18_9.down (bind c_56_18_10.down (bind c_56_18_11.down (bind c_56_18_12.down c_56_18_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_0 : PLift (cut 56 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_1 : PLift (cut 56 24 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_2 : PLift (cut 56 24 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_3 : PLift (cut 56 24 20 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_4 : PLift (cut 56 24 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_5 : PLift (cut 56 24 35 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_24_6 : PLift (rest 56 24 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_24 : Rows 56 24 25 := single (bind c_56_24_0.down (bind c_56_24_1.down (bind c_56_24_2.down (bind c_56_24_3.down (bind c_56_24_4.down (bind c_56_24_5.down c_56_24_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_0 : PLift (cut 56 35 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_1 : PLift (cut 56 35 15 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_2 : PLift (cut 56 35 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_3 : PLift (cut 56 35 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_4 : PLift (cut 56 35 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_35_5 : PLift (rest 56 35 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_35 : Rows 56 35 36 := single (bind c_56_35_0.down (bind c_56_35_1.down (bind c_56_35_2.down (bind c_56_35_3.down (bind c_56_35_4.down c_56_35_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_66_0 : PLift (cut 56 66 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_66_1 : PLift (cut 56 66 9 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_66_2 : PLift (cut 56 66 20 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_66_3 : PLift (rest 56 66 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_66 : Rows 56 66 67 := single (bind c_56_66_0.down (bind c_56_66_1.down (bind c_56_66_2.down c_56_66_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_68_0 : PLift (cut 56 68 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_68_1 : PLift (cut 56 68 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_68_2 : PLift (cut 56 68 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_68_3 : PLift (rest 56 68 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_68 : Rows 56 68 69 := single (bind c_56_68_0.down (bind c_56_68_1.down (bind c_56_68_2.down c_56_68_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_76 : PLift (many 56 76 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_76 : Rows 56 76 78 := block c_56_76.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_80_0 : PLift (cut 56 80 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_80_1 : PLift (cut 56 80 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_80_2 : PLift (rest 56 80 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_80 : Rows 56 80 81 := single (bind c_56_80_0.down (bind c_56_80_1.down c_56_80_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_97_0 : PLift (cut 56 97 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_97_1 : PLift (rest 56 97 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_97 : Rows 56 97 98 := single (bind c_56_97_0.down c_56_97_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_98_0 : PLift (cut 56 98 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_98_1 : PLift (rest 56 98 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_98 : Rows 56 98 99 := single (bind c_56_98_0.down c_56_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_105_0 : PLift (cut 56 105 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_105_1 : PLift (rest 56 105 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_105 : Rows 56 105 106 := single (bind c_56_105_0.down c_56_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_113_0 : PLift (cut 56 113 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_113_1 : PLift (rest 56 113 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_113 : Rows 56 113 114 := single (bind c_56_113_0.down c_56_113_1.down)

end KThree.SupportBatch3
