import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_0 : PLift (cut 45 6 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_1 : PLift (cut 45 6 10 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_2 : PLift (cut 45 6 22 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_3 : PLift (cut 45 6 30 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_4 : PLift (cut 45 6 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_6_5 : PLift (rest 45 6 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_6 : Rows 45 6 7 := single (bind c_45_6_0.down (bind c_45_6_1.down (bind c_45_6_2.down (bind c_45_6_3.down (bind c_45_6_4.down c_45_6_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_23_0 : PLift (cut 45 23 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_23_1 : PLift (cut 45 23 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_23_2 : PLift (cut 45 23 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_23_3 : PLift (rest 45 23 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_23 : Rows 45 23 24 := single (bind c_45_23_0.down (bind c_45_23_1.down (bind c_45_23_2.down c_45_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_37 : PLift (many 45 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_37 : Rows 45 37 38 := block c_45_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_38 : PLift (many 45 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_38 : Rows 45 38 39 := block c_45_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_66_0 : PLift (cut 45 66 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_66_1 : PLift (cut 45 66 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_66_2 : PLift (cut 45 66 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_66_3 : PLift (cut 45 66 13 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_66_4 : PLift (rest 45 66 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_66 : Rows 45 66 67 := single (bind c_45_66_0.down (bind c_45_66_1.down (bind c_45_66_2.down (bind c_45_66_3.down c_45_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_68_0 : PLift (cut 45 68 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_68_1 : PLift (rest 45 68 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_68 : Rows 45 68 69 := single (bind c_45_68_0.down c_45_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_70 : PLift (many 45 70 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_70 : Rows 45 70 71 := block c_45_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_91 : PLift (many 45 91 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_91 : Rows 45 91 92 := block c_45_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_12_0 : PLift (cut 46 12 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_12_1 : PLift (cut 46 12 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_12_2 : PLift (cut 46 12 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_12_3 : PLift (cut 46 12 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_12_4 : PLift (rest 46 12 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_12 : Rows 46 12 13 := single (bind c_46_12_0.down (bind c_46_12_1.down (bind c_46_12_2.down (bind c_46_12_3.down c_46_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_40 : PLift (many 46 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_40 : Rows 46 40 42 := block c_46_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_49_0 : PLift (cut 46 49 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_49_1 : PLift (rest 46 49 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_49 : Rows 46 49 50 := single (bind c_46_49_0.down c_46_49_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_50_0 : PLift (cut 46 50 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_50_1 : PLift (rest 46 50 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_50 : Rows 46 50 51 := single (bind c_46_50_0.down c_46_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_0 : PLift (cut 46 70 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_1 : PLift (cut 46 70 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_2 : PLift (cut 46 70 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_3 : PLift (cut 46 70 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_4 : PLift (cut 46 70 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_70_5 : PLift (rest 46 70 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_70 : Rows 46 70 71 := single (bind c_46_70_0.down (bind c_46_70_1.down (bind c_46_70_2.down (bind c_46_70_3.down (bind c_46_70_4.down c_46_70_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_81 : PLift (many 46 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_81 : Rows 46 81 82 := block c_46_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_82 : PLift (many 46 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_82 : Rows 46 82 84 := block c_46_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_100 : PLift (many 46 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_100 : Rows 46 100 101 := block c_46_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_0 : PLift (cut 47 2 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_1 : PLift (cut 47 2 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_2 : PLift (cut 47 2 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_3 : PLift (cut 47 2 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_4 : PLift (cut 47 2 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_5 : PLift (cut 47 2 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_2_6 : PLift (rest 47 2 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_2 : Rows 47 2 3 := single (bind c_47_2_0.down (bind c_47_2_1.down (bind c_47_2_2.down (bind c_47_2_3.down (bind c_47_2_4.down (bind c_47_2_5.down c_47_2_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_0 : PLift (cut 47 16 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_1 : PLift (cut 47 16 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_2 : PLift (cut 47 16 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_3 : PLift (cut 47 16 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_4 : PLift (cut 47 16 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_5 : PLift (cut 47 16 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_6 : PLift (cut 47 16 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_7 : PLift (cut 47 16 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_8 : PLift (cut 47 16 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_9 : PLift (cut 47 16 30 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_10 : PLift (cut 47 16 31 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_11 : PLift (cut 47 16 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_12 : PLift (cut 47 16 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_13 : PLift (cut 47 16 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_16_14 : PLift (rest 47 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_16 : Rows 47 16 17 := single (bind c_47_16_0.down (bind c_47_16_1.down (bind c_47_16_2.down (bind c_47_16_3.down (bind c_47_16_4.down (bind c_47_16_5.down (bind c_47_16_6.down (bind c_47_16_7.down (bind c_47_16_8.down (bind c_47_16_9.down (bind c_47_16_10.down (bind c_47_16_11.down (bind c_47_16_12.down (bind c_47_16_13.down c_47_16_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_0 : PLift (cut 47 18 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_1 : PLift (cut 47 18 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_2 : PLift (cut 47 18 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_3 : PLift (cut 47 18 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_4 : PLift (cut 47 18 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_5 : PLift (cut 47 18 31 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_6 : PLift (cut 47 18 34 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_7 : PLift (cut 47 18 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_8 : PLift (cut 47 18 42 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_18_9 : PLift (rest 47 18 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_18 : Rows 47 18 19 := single (bind c_47_18_0.down (bind c_47_18_1.down (bind c_47_18_2.down (bind c_47_18_3.down (bind c_47_18_4.down (bind c_47_18_5.down (bind c_47_18_6.down (bind c_47_18_7.down (bind c_47_18_8.down c_47_18_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_38_0 : PLift (cut 47 38 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_38_1 : PLift (rest 47 38 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_38 : Rows 47 38 39 := single (bind c_47_38_0.down c_47_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_89_0 : PLift (cut 47 89 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_89_1 : PLift (cut 47 89 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_89_2 : PLift (rest 47 89 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_89 : Rows 47 89 90 := single (bind c_47_89_0.down (bind c_47_89_1.down c_47_89_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_104_0 : PLift (cut 47 104 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_104_1 : PLift (cut 47 104 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_104_2 : PLift (rest 47 104 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_104 : Rows 47 104 105 := single (bind c_47_104_0.down (bind c_47_104_1.down c_47_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_14 : PLift (many 48 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_14 : Rows 48 14 15 := block c_48_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_24_0 : PLift (cut 48 24 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_24_1 : PLift (cut 48 24 29 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_24_2 : PLift (rest 48 24 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_24 : Rows 48 24 25 := single (bind c_48_24_0.down (bind c_48_24_1.down c_48_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_0 : PLift (cut 48 34 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_1 : PLift (cut 48 34 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_2 : PLift (cut 48 34 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_3 : PLift (cut 48 34 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_4 : PLift (cut 48 34 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_5 : PLift (cut 48 34 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_6 : PLift (cut 48 34 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_7 : PLift (cut 48 34 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_8 : PLift (cut 48 34 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_9 : PLift (cut 48 34 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_10 : PLift (cut 48 34 32 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_11 : PLift (cut 48 34 33 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_12 : PLift (cut 48 34 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_13 : PLift (cut 48 34 39 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_34_14 : PLift (rest 48 34 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_34 : Rows 48 34 35 := single (bind c_48_34_0.down (bind c_48_34_1.down (bind c_48_34_2.down (bind c_48_34_3.down (bind c_48_34_4.down (bind c_48_34_5.down (bind c_48_34_6.down (bind c_48_34_7.down (bind c_48_34_8.down (bind c_48_34_9.down (bind c_48_34_10.down (bind c_48_34_11.down (bind c_48_34_12.down (bind c_48_34_13.down c_48_34_14.down))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_39 : PLift (many 48 39 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_39 : Rows 48 39 40 := block c_48_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_43_0 : PLift (cut 48 43 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_43_1 : PLift (cut 48 43 11 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_43_2 : PLift (rest 48 43 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_43 : Rows 48 43 44 := single (bind c_48_43_0.down (bind c_48_43_1.down c_48_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_61 : PLift (many 48 61 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_61 : Rows 48 61 62 := block c_48_61.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_64_0 : PLift (cut 48 64 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_64_1 : PLift (cut 48 64 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_64_2 : PLift (cut 48 64 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_64_3 : PLift (cut 48 64 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_64_4 : PLift (rest 48 64 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_64 : Rows 48 64 65 := single (bind c_48_64_0.down (bind c_48_64_1.down (bind c_48_64_2.down (bind c_48_64_3.down c_48_64_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_77 : PLift (many 48 77 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_77 : Rows 48 77 79 := block c_48_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_98_0 : PLift (cut 48 98 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_98_1 : PLift (rest 48 98 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_98 : Rows 48 98 99 := single (bind c_48_98_0.down c_48_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_99 : PLift (many 48 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_99 : Rows 48 99 100 := block c_48_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_13_0 : PLift (cut 49 13 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_13_1 : PLift (rest 49 13 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_13 : Rows 49 13 14 := single (bind c_49_13_0.down c_49_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_44_0 : PLift (cut 49 44 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_44_1 : PLift (rest 49 44 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_44 : Rows 49 44 45 := single (bind c_49_44_0.down c_49_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_0 : PLift (cut 49 50 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_1 : PLift (cut 49 50 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_2 : PLift (cut 49 50 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_3 : PLift (cut 49 50 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_4 : PLift (cut 49 50 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_5 : PLift (cut 49 50 14 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_50_6 : PLift (rest 49 50 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_50 : Rows 49 50 51 := single (bind c_49_50_0.down (bind c_49_50_1.down (bind c_49_50_2.down (bind c_49_50_3.down (bind c_49_50_4.down (bind c_49_50_5.down c_49_50_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_0 : PLift (cut 49 73 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_1 : PLift (cut 49 73 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_2 : PLift (cut 49 73 10 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_3 : PLift (cut 49 73 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_4 : PLift (cut 49 73 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_73_5 : PLift (rest 49 73 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_73 : Rows 49 73 74 := single (bind c_49_73_0.down (bind c_49_73_1.down (bind c_49_73_2.down (bind c_49_73_3.down (bind c_49_73_4.down c_49_73_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_78_0 : PLift (cut 49 78 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_78_1 : PLift (rest 49 78 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_78 : Rows 49 78 79 := single (bind c_49_78_0.down c_49_78_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_0_0 : PLift (cut 50 0 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_0_1 : PLift (rest 50 0 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_0 : Rows 50 0 1 := single (bind c_50_0_0.down c_50_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_51 : PLift (many 50 51 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_51 : Rows 50 51 52 := block c_50_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_53_0 : PLift (cut 50 53 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_53_1 : PLift (cut 50 53 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_53_2 : PLift (rest 50 53 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_53 : Rows 50 53 54 := single (bind c_50_53_0.down (bind c_50_53_1.down c_50_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_54_0 : PLift (cut 50 54 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_54_1 : PLift (rest 50 54 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_54 : Rows 50 54 55 := single (bind c_50_54_0.down c_50_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_55_0 : PLift (cut 50 55 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_55_1 : PLift (rest 50 55 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_55 : Rows 50 55 56 := single (bind c_50_55_0.down c_50_55_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_64_0 : PLift (cut 50 64 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_64_1 : PLift (cut 50 64 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_64_2 : PLift (cut 50 64 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_64_3 : PLift (rest 50 64 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_64 : Rows 50 64 65 := single (bind c_50_64_0.down (bind c_50_64_1.down (bind c_50_64_2.down c_50_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_68 : PLift (many 50 68 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_68 : Rows 50 68 73 := block c_50_68.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_73_0 : PLift (cut 50 73 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_73_1 : PLift (cut 50 73 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_73_2 : PLift (rest 50 73 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_73 : Rows 50 73 74 := single (bind c_50_73_0.down (bind c_50_73_1.down c_50_73_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_17_0 : PLift (cut 51 17 0 50 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_17_1 : PLift (rest 51 17 50 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_17 : Rows 51 17 18 := single (bind c_51_17_0.down c_51_17_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_20_0 : PLift (cut 51 20 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_20_1 : PLift (cut 51 20 26 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_20_2 : PLift (rest 51 20 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_20 : Rows 51 20 21 := single (bind c_51_20_0.down (bind c_51_20_1.down c_51_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_21_0 : PLift (cut 51 21 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_21_1 : PLift (cut 51 21 29 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_21_2 : PLift (rest 51 21 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_21 : Rows 51 21 22 := single (bind c_51_21_0.down (bind c_51_21_1.down c_51_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_36_0 : PLift (cut 51 36 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_36_1 : PLift (rest 51 36 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_36 : Rows 51 36 37 := single (bind c_51_36_0.down c_51_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_54_0 : PLift (cut 51 54 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_54_1 : PLift (rest 51 54 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_54 : Rows 51 54 55 := single (bind c_51_54_0.down c_51_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_61_0 : PLift (cut 51 61 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_61_1 : PLift (cut 51 61 13 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_61_2 : PLift (cut 51 61 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_61_3 : PLift (rest 51 61 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_61 : Rows 51 61 62 := single (bind c_51_61_0.down (bind c_51_61_1.down (bind c_51_61_2.down c_51_61_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_94_0 : PLift (cut 51 94 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_94_1 : PLift (rest 51 94 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_94 : Rows 51 94 95 := single (bind c_51_94_0.down c_51_94_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_6_0 : PLift (cut 52 6 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_6_1 : PLift (rest 52 6 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_6 : Rows 52 6 7 := single (bind c_52_6_0.down c_52_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_16_0 : PLift (cut 52 16 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_16_1 : PLift (cut 52 16 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_16_2 : PLift (cut 52 16 13 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_16_3 : PLift (cut 52 16 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_16_4 : PLift (rest 52 16 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_16 : Rows 52 16 17 := single (bind c_52_16_0.down (bind c_52_16_1.down (bind c_52_16_2.down (bind c_52_16_3.down c_52_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_47 : PLift (many 52 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_47 : Rows 52 47 48 := block c_52_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_53_0 : PLift (cut 52 53 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_53_1 : PLift (cut 52 53 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_53_2 : PLift (rest 52 53 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_53 : Rows 52 53 54 := single (bind c_52_53_0.down (bind c_52_53_1.down c_52_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_0 : PLift (cut 52 59 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_1 : PLift (cut 52 59 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_2 : PLift (cut 52 59 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_3 : PLift (cut 52 59 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_4 : PLift (cut 52 59 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_59_5 : PLift (rest 52 59 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_59 : Rows 52 59 60 := single (bind c_52_59_0.down (bind c_52_59_1.down (bind c_52_59_2.down (bind c_52_59_3.down (bind c_52_59_4.down c_52_59_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_62_0 : PLift (cut 52 62 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_62_1 : PLift (cut 52 62 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_62_2 : PLift (rest 52 62 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_62 : Rows 52 62 63 := single (bind c_52_62_0.down (bind c_52_62_1.down c_52_62_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_0 : PLift (cut 52 68 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_1 : PLift (cut 52 68 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_2 : PLift (cut 52 68 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_3 : PLift (cut 52 68 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_4 : PLift (cut 52 68 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_68_5 : PLift (rest 52 68 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_68 : Rows 52 68 69 := single (bind c_52_68_0.down (bind c_52_68_1.down (bind c_52_68_2.down (bind c_52_68_3.down (bind c_52_68_4.down c_52_68_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_10_0 : PLift (cut 53 10 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_10_1 : PLift (rest 53 10 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_10 : Rows 53 10 11 := single (bind c_53_10_0.down c_53_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_0 : PLift (cut 53 12 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_1 : PLift (cut 53 12 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_2 : PLift (cut 53 12 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_3 : PLift (cut 53 12 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_4 : PLift (cut 53 12 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_12_5 : PLift (rest 53 12 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_12 : Rows 53 12 13 := single (bind c_53_12_0.down (bind c_53_12_1.down (bind c_53_12_2.down (bind c_53_12_3.down (bind c_53_12_4.down c_53_12_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_57 : PLift (many 53 57 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_57 : Rows 53 57 58 := block c_53_57.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_66_0 : PLift (cut 53 66 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_66_1 : PLift (cut 53 66 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_66_2 : PLift (rest 53 66 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_66 : Rows 53 66 67 := single (bind c_53_66_0.down (bind c_53_66_1.down c_53_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_1_0 : PLift (cut 54 1 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_1_1 : PLift (cut 54 1 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_1_2 : PLift (cut 54 1 18 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_1_3 : PLift (rest 54 1 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_1 : Rows 54 1 2 := single (bind c_54_1_0.down (bind c_54_1_1.down (bind c_54_1_2.down c_54_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_11 : PLift (many 54 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_11 : Rows 54 11 12 := block c_54_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_48 : PLift (many 54 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_48 : Rows 54 48 49 := block c_54_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_63_0 : PLift (cut 54 63 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_63_1 : PLift (cut 54 63 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_63_2 : PLift (cut 54 63 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_63_3 : PLift (rest 54 63 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_63 : Rows 54 63 64 := single (bind c_54_63_0.down (bind c_54_63_1.down (bind c_54_63_2.down c_54_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_91_0 : PLift (cut 54 91 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_91_1 : PLift (rest 54 91 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_91 : Rows 54 91 92 := single (bind c_54_91_0.down c_54_91_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_95 : PLift (many 54 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_95 : Rows 54 95 96 := block c_54_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_6 : PLift (many 55 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_6 : Rows 55 6 7 := block c_55_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_8_0 : PLift (cut 55 8 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_8_1 : PLift (rest 55 8 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_8 : Rows 55 8 9 := single (bind c_55_8_0.down c_55_8_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_0 : PLift (cut 55 19 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_1 : PLift (cut 55 19 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_2 : PLift (cut 55 19 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_3 : PLift (cut 55 19 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_4 : PLift (cut 55 19 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_5 : PLift (cut 55 19 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_6 : PLift (cut 55 19 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_7 : PLift (cut 55 19 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_8 : PLift (cut 55 19 44 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_19_9 : PLift (rest 55 19 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_19 : Rows 55 19 20 := single (bind c_55_19_0.down (bind c_55_19_1.down (bind c_55_19_2.down (bind c_55_19_3.down (bind c_55_19_4.down (bind c_55_19_5.down (bind c_55_19_6.down (bind c_55_19_7.down (bind c_55_19_8.down c_55_19_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_0 : PLift (cut 55 23 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_1 : PLift (cut 55 23 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_2 : PLift (cut 55 23 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_3 : PLift (cut 55 23 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_4 : PLift (cut 55 23 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_5 : PLift (cut 55 23 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_6 : PLift (cut 55 23 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_7 : PLift (cut 55 23 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_23_8 : PLift (rest 55 23 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_23 : Rows 55 23 24 := single (bind c_55_23_0.down (bind c_55_23_1.down (bind c_55_23_2.down (bind c_55_23_3.down (bind c_55_23_4.down (bind c_55_23_5.down (bind c_55_23_6.down (bind c_55_23_7.down c_55_23_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_34_0 : PLift (cut 55 34 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_34_1 : PLift (cut 55 34 13 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_34_2 : PLift (rest 55 34 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_34 : Rows 55 34 35 := single (bind c_55_34_0.down (bind c_55_34_1.down c_55_34_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_0 : PLift (cut 55 50 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_1 : PLift (cut 55 50 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_2 : PLift (cut 55 50 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_3 : PLift (cut 55 50 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_4 : PLift (cut 55 50 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_50_5 : PLift (rest 55 50 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_50 : Rows 55 50 51 := single (bind c_55_50_0.down (bind c_55_50_1.down (bind c_55_50_2.down (bind c_55_50_3.down (bind c_55_50_4.down c_55_50_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_52_0 : PLift (cut 55 52 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_52_1 : PLift (cut 55 52 4 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_52_2 : PLift (cut 55 52 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_52_3 : PLift (cut 55 52 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_52_4 : PLift (rest 55 52 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_52 : Rows 55 52 53 := single (bind c_55_52_0.down (bind c_55_52_1.down (bind c_55_52_2.down (bind c_55_52_3.down c_55_52_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_73_0 : PLift (cut 55 73 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_73_1 : PLift (cut 55 73 9 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_73_2 : PLift (cut 55 73 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_73_3 : PLift (cut 55 73 25 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_73_4 : PLift (rest 55 73 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_73 : Rows 55 73 74 := single (bind c_55_73_0.down (bind c_55_73_1.down (bind c_55_73_2.down (bind c_55_73_3.down c_55_73_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_82_0 : PLift (cut 55 82 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_82_1 : PLift (cut 55 82 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_82_2 : PLift (rest 55 82 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_82 : Rows 55 82 83 := single (bind c_55_82_0.down (bind c_55_82_1.down c_55_82_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_107_0 : PLift (cut 55 107 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_107_1 : PLift (rest 55 107 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_107 : Rows 55 107 108 := single (bind c_55_107_0.down c_55_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_113_0 : PLift (cut 55 113 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_113_1 : PLift (cut 55 113 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_113_2 : PLift (rest 55 113 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_113 : Rows 55 113 114 := single (bind c_55_113_0.down (bind c_55_113_1.down c_55_113_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_0_0 : PLift (cut 56 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_0_1 : PLift (cut 56 0 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_0_2 : PLift (cut 56 0 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_0_3 : PLift (cut 56 0 23 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_0_4 : PLift (rest 56 0 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_0 : Rows 56 0 1 := single (bind c_56_0_0.down (bind c_56_0_1.down (bind c_56_0_2.down (bind c_56_0_3.down c_56_0_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_0 : PLift (cut 56 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_1 : PLift (cut 56 2 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_2 : PLift (cut 56 2 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_3 : PLift (cut 56 2 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_4 : PLift (cut 56 2 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_5 : PLift (cut 56 2 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_6 : PLift (cut 56 2 22 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_2_7 : PLift (rest 56 2 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_2 : Rows 56 2 3 := single (bind c_56_2_0.down (bind c_56_2_1.down (bind c_56_2_2.down (bind c_56_2_3.down (bind c_56_2_4.down (bind c_56_2_5.down (bind c_56_2_6.down c_56_2_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_3_0 : PLift (cut 56 3 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_3_1 : PLift (cut 56 3 18 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_3_2 : PLift (rest 56 3 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_3 : Rows 56 3 4 := single (bind c_56_3_0.down (bind c_56_3_1.down c_56_3_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_4_0 : PLift (cut 56 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_4_1 : PLift (cut 56 4 11 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_4_2 : PLift (cut 56 4 20 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_4_3 : PLift (cut 56 4 24 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_4_4 : PLift (rest 56 4 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_4 : Rows 56 4 5 := single (bind c_56_4_0.down (bind c_56_4_1.down (bind c_56_4_2.down (bind c_56_4_3.down c_56_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_0 : PLift (cut 56 19 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_1 : PLift (cut 56 19 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_2 : PLift (cut 56 19 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_3 : PLift (cut 56 19 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_4 : PLift (cut 56 19 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_5 : PLift (cut 56 19 26 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_6 : PLift (cut 56 19 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_7 : PLift (cut 56 19 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_8 : PLift (cut 56 19 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_9 : PLift (cut 56 19 39 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_19_10 : PLift (rest 56 19 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_19 : Rows 56 19 20 := single (bind c_56_19_0.down (bind c_56_19_1.down (bind c_56_19_2.down (bind c_56_19_3.down (bind c_56_19_4.down (bind c_56_19_5.down (bind c_56_19_6.down (bind c_56_19_7.down (bind c_56_19_8.down (bind c_56_19_9.down c_56_19_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_39_0 : PLift (cut 56 39 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_39_1 : PLift (cut 56 39 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_39_2 : PLift (rest 56 39 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_39 : Rows 56 39 40 := single (bind c_56_39_0.down (bind c_56_39_1.down c_56_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_0 : PLift (cut 56 47 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_1 : PLift (cut 56 47 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_2 : PLift (cut 56 47 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_3 : PLift (cut 56 47 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_4 : PLift (cut 56 47 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_5 : PLift (cut 56 47 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_47_6 : PLift (rest 56 47 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_47 : Rows 56 47 48 := single (bind c_56_47_0.down (bind c_56_47_1.down (bind c_56_47_2.down (bind c_56_47_3.down (bind c_56_47_4.down (bind c_56_47_5.down c_56_47_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_78 : PLift (many 56 78 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_78 : Rows 56 78 79 := block c_56_78.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_79_0 : PLift (cut 56 79 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_79_1 : PLift (cut 56 79 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_79_2 : PLift (cut 56 79 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_79_3 : PLift (cut 56 79 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_79_4 : PLift (rest 56 79 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_79 : Rows 56 79 80 := single (bind c_56_79_0.down (bind c_56_79_1.down (bind c_56_79_2.down (bind c_56_79_3.down c_56_79_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_104_0 : PLift (cut 56 104 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_104_1 : PLift (cut 56 104 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_104_2 : PLift (rest 56 104 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_104 : Rows 56 104 105 := single (bind c_56_104_0.down (bind c_56_104_1.down c_56_104_2.down))

end KThree.SupportBatch3
