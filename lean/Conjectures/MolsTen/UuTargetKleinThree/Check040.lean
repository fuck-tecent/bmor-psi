import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_4 : PLift (many 45 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_4 : Rows 45 4 5 := block c_45_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_12_0 : PLift (cut 45 12 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_12_1 : PLift (cut 45 12 15 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_12_2 : PLift (cut 45 12 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_12_3 : PLift (cut 45 12 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_12_4 : PLift (rest 45 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_12 : Rows 45 12 13 := single (bind c_45_12_0.down (bind c_45_12_1.down (bind c_45_12_2.down (bind c_45_12_3.down c_45_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_14_0 : PLift (cut 45 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_14_1 : PLift (cut 45 14 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_14_2 : PLift (cut 45 14 23 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_14_3 : PLift (rest 45 14 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_14 : Rows 45 14 15 := single (bind c_45_14_0.down (bind c_45_14_1.down (bind c_45_14_2.down c_45_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_16_0 : PLift (cut 45 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_16_1 : PLift (cut 45 16 25 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_16_2 : PLift (rest 45 16 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_16 : Rows 45 16 17 := single (bind c_45_16_0.down (bind c_45_16_1.down c_45_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_19_0 : PLift (cut 45 19 0 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_19_1 : PLift (rest 45 19 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_19 : Rows 45 19 20 := single (bind c_45_19_0.down c_45_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_26_0 : PLift (cut 45 26 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_26_1 : PLift (cut 45 26 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_26_2 : PLift (cut 45 26 28 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_26_3 : PLift (cut 45 26 38 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_26_4 : PLift (rest 45 26 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_26 : Rows 45 26 27 := single (bind c_45_26_0.down (bind c_45_26_1.down (bind c_45_26_2.down (bind c_45_26_3.down c_45_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_39_0 : PLift (cut 45 39 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_39_1 : PLift (rest 45 39 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_39 : Rows 45 39 40 := single (bind c_45_39_0.down c_45_39_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_43 : PLift (many 45 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_43 : Rows 45 43 44 := block c_45_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_56_0 : PLift (cut 45 56 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_56_1 : PLift (rest 45 56 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_56 : Rows 45 56 57 := single (bind c_45_56_0.down c_45_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_106 : PLift (many 45 106 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_106 : Rows 45 106 107 := block c_45_106.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_16_0 : PLift (cut 46 16 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_16_1 : PLift (rest 46 16 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_16 : Rows 46 16 17 := single (bind c_46_16_0.down c_46_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_32_0 : PLift (cut 46 32 0 30 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_32_1 : PLift (cut 46 32 30 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_32_2 : PLift (rest 46 32 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_32 : Rows 46 32 33 := single (bind c_46_32_0.down (bind c_46_32_1.down c_46_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_44_0 : PLift (cut 46 44 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_44_1 : PLift (rest 46 44 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_44 : Rows 46 44 45 := single (bind c_46_44_0.down c_46_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_52_0 : PLift (cut 46 52 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_52_1 : PLift (cut 46 52 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_52_2 : PLift (cut 46 52 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_52_3 : PLift (rest 46 52 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_52 : Rows 46 52 53 := single (bind c_46_52_0.down (bind c_46_52_1.down (bind c_46_52_2.down c_46_52_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_54_0 : PLift (cut 46 54 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_54_1 : PLift (cut 46 54 14 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_54_2 : PLift (rest 46 54 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_54 : Rows 46 54 55 := single (bind c_46_54_0.down (bind c_46_54_1.down c_46_54_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_59_0 : PLift (cut 46 59 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_59_1 : PLift (rest 46 59 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_59 : Rows 46 59 60 := single (bind c_46_59_0.down c_46_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_64_0 : PLift (cut 46 64 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_64_1 : PLift (cut 46 64 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_64_2 : PLift (cut 46 64 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_64_3 : PLift (rest 46 64 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_64 : Rows 46 64 65 := single (bind c_46_64_0.down (bind c_46_64_1.down (bind c_46_64_2.down c_46_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_74_0 : PLift (cut 46 74 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_74_1 : PLift (cut 46 74 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_74_2 : PLift (cut 46 74 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_74_3 : PLift (cut 46 74 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_74_4 : PLift (rest 46 74 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_74 : Rows 46 74 75 := single (bind c_46_74_0.down (bind c_46_74_1.down (bind c_46_74_2.down (bind c_46_74_3.down c_46_74_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_0 : PLift (cut 46 76 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_1 : PLift (cut 46 76 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_2 : PLift (cut 46 76 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_3 : PLift (cut 46 76 19 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_4 : PLift (cut 46 76 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_5 : PLift (cut 46 76 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_76_6 : PLift (rest 46 76 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_76 : Rows 46 76 77 := single (bind c_46_76_0.down (bind c_46_76_1.down (bind c_46_76_2.down (bind c_46_76_3.down (bind c_46_76_4.down (bind c_46_76_5.down c_46_76_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_92 : PLift (many 46 92 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_92 : Rows 46 92 93 := block c_46_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_7 : PLift (many 47 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_7 : Rows 47 7 8 := block c_47_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_0 : PLift (cut 47 8 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_1 : PLift (cut 47 8 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_2 : PLift (cut 47 8 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_3 : PLift (cut 47 8 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_4 : PLift (cut 47 8 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_5 : PLift (cut 47 8 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_6 : PLift (cut 47 8 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_7 : PLift (cut 47 8 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_8 : PLift (cut 47 8 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_8_9 : PLift (rest 47 8 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_8 : Rows 47 8 9 := single (bind c_47_8_0.down (bind c_47_8_1.down (bind c_47_8_2.down (bind c_47_8_3.down (bind c_47_8_4.down (bind c_47_8_5.down (bind c_47_8_6.down (bind c_47_8_7.down (bind c_47_8_8.down c_47_8_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_0 : PLift (cut 47 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_1 : PLift (cut 47 29 4 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_2 : PLift (cut 47 29 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_3 : PLift (cut 47 29 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_4 : PLift (cut 47 29 31 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_5 : PLift (cut 47 29 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_6 : PLift (cut 47 29 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_7 : PLift (cut 47 29 42 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_8 : PLift (cut 47 29 46 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_29_9 : PLift (rest 47 29 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_29 : Rows 47 29 30 := single (bind c_47_29_0.down (bind c_47_29_1.down (bind c_47_29_2.down (bind c_47_29_3.down (bind c_47_29_4.down (bind c_47_29_5.down (bind c_47_29_6.down (bind c_47_29_7.down (bind c_47_29_8.down c_47_29_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_0 : PLift (cut 47 33 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_1 : PLift (cut 47 33 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_2 : PLift (cut 47 33 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_3 : PLift (cut 47 33 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_4 : PLift (cut 47 33 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_5 : PLift (cut 47 33 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_6 : PLift (cut 47 33 29 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_7 : PLift (cut 47 33 35 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_8 : PLift (cut 47 33 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_9 : PLift (cut 47 33 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_10 : PLift (cut 47 33 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_11 : PLift (cut 47 33 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_33_12 : PLift (rest 47 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_33 : Rows 47 33 34 := single (bind c_47_33_0.down (bind c_47_33_1.down (bind c_47_33_2.down (bind c_47_33_3.down (bind c_47_33_4.down (bind c_47_33_5.down (bind c_47_33_6.down (bind c_47_33_7.down (bind c_47_33_8.down (bind c_47_33_9.down (bind c_47_33_10.down (bind c_47_33_11.down c_47_33_12.down))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_48_0 : PLift (cut 47 48 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_48_1 : PLift (cut 47 48 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_48_2 : PLift (cut 47 48 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_48_3 : PLift (cut 47 48 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_48_4 : PLift (rest 47 48 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_48 : Rows 47 48 49 := single (bind c_47_48_0.down (bind c_47_48_1.down (bind c_47_48_2.down (bind c_47_48_3.down c_47_48_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_79_0 : PLift (cut 47 79 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_79_1 : PLift (cut 47 79 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_79_2 : PLift (cut 47 79 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_79_3 : PLift (rest 47 79 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_79 : Rows 47 79 80 := single (bind c_47_79_0.down (bind c_47_79_1.down (bind c_47_79_2.down c_47_79_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_82_0 : PLift (cut 47 82 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_82_1 : PLift (cut 47 82 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_82_2 : PLift (rest 47 82 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_82 : Rows 47 82 83 := single (bind c_47_82_0.down (bind c_47_82_1.down c_47_82_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_87_0 : PLift (cut 47 87 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_87_1 : PLift (cut 47 87 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_87_2 : PLift (cut 47 87 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_87_3 : PLift (rest 47 87 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_87 : Rows 47 87 88 := single (bind c_47_87_0.down (bind c_47_87_1.down (bind c_47_87_2.down c_47_87_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_96_0 : PLift (cut 47 96 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_96_1 : PLift (rest 47 96 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_96 : Rows 47 96 97 := single (bind c_47_96_0.down c_47_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_106_0 : PLift (cut 47 106 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_106_1 : PLift (cut 47 106 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_106_2 : PLift (rest 47 106 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_106 : Rows 47 106 107 := single (bind c_47_106_0.down (bind c_47_106_1.down c_47_106_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_110_0 : PLift (cut 47 110 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_110_1 : PLift (rest 47 110 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_110 : Rows 47 110 111 := single (bind c_47_110_0.down c_47_110_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_0 : PLift (cut 48 9 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_1 : PLift (cut 48 9 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_2 : PLift (cut 48 9 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_3 : PLift (cut 48 9 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_4 : PLift (cut 48 9 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_5 : PLift (cut 48 9 24 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_6 : PLift (cut 48 9 31 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_9_7 : PLift (rest 48 9 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_9 : Rows 48 9 10 := single (bind c_48_9_0.down (bind c_48_9_1.down (bind c_48_9_2.down (bind c_48_9_3.down (bind c_48_9_4.down (bind c_48_9_5.down (bind c_48_9_6.down c_48_9_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_0 : PLift (cut 48 32 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_1 : PLift (cut 48 32 2 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_2 : PLift (cut 48 32 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_3 : PLift (cut 48 32 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_4 : PLift (cut 48 32 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_5 : PLift (cut 48 32 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_6 : PLift (cut 48 32 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_7 : PLift (cut 48 32 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_8 : PLift (cut 48 32 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_9 : PLift (cut 48 32 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_10 : PLift (cut 48 32 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_11 : PLift (cut 48 32 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_12 : PLift (cut 48 32 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_13 : PLift (cut 48 32 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_14 : PLift (cut 48 32 30 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_15 : PLift (cut 48 32 36 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_16 : PLift (cut 48 32 40 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_17 : PLift (cut 48 32 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_32_18 : PLift (rest 48 32 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_32 : Rows 48 32 33 := single (bind c_48_32_0.down (bind c_48_32_1.down (bind c_48_32_2.down (bind c_48_32_3.down (bind c_48_32_4.down (bind c_48_32_5.down (bind c_48_32_6.down (bind c_48_32_7.down (bind c_48_32_8.down (bind c_48_32_9.down (bind c_48_32_10.down (bind c_48_32_11.down (bind c_48_32_12.down (bind c_48_32_13.down (bind c_48_32_14.down (bind c_48_32_15.down (bind c_48_32_16.down (bind c_48_32_17.down c_48_32_18.down))))))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_66 : PLift (many 48 66 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_48_66 : Rows 48 66 67 := block c_48_66.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_91_0 : PLift (cut 48 91 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_91_1 : PLift (cut 48 91 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_91_2 : PLift (rest 48 91 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_91 : Rows 48 91 92 := single (bind c_48_91_0.down (bind c_48_91_1.down c_48_91_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_110_0 : PLift (cut 48 110 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_110_1 : PLift (cut 48 110 4 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_110_2 : PLift (rest 48 110 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_110 : Rows 48 110 111 := single (bind c_48_110_0.down (bind c_48_110_1.down c_48_110_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_1_0 : PLift (cut 49 1 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_1_1 : PLift (rest 49 1 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_1 : Rows 49 1 2 := single (bind c_49_1_0.down c_49_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_36 : PLift (many 49 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_36 : Rows 49 36 37 := block c_49_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_38_0 : PLift (cut 49 38 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_38_1 : PLift (cut 49 38 12 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_38_2 : PLift (rest 49 38 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_38 : Rows 49 38 39 := single (bind c_49_38_0.down (bind c_49_38_1.down c_49_38_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_59_0 : PLift (cut 49 59 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_59_1 : PLift (rest 49 59 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_59 : Rows 49 59 60 := single (bind c_49_59_0.down c_49_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_68_0 : PLift (cut 49 68 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_68_1 : PLift (cut 49 68 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_68_2 : PLift (cut 49 68 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_68_3 : PLift (cut 49 68 14 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_68_4 : PLift (rest 49 68 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_68 : Rows 49 68 69 := single (bind c_49_68_0.down (bind c_49_68_1.down (bind c_49_68_2.down (bind c_49_68_3.down c_49_68_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_81 : PLift (many 49 81 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_81 : Rows 49 81 84 := block c_49_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_106_0 : PLift (cut 49 106 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_106_1 : PLift (rest 49 106 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_106 : Rows 49 106 107 := single (bind c_49_106_0.down c_49_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_111_0 : PLift (cut 49 111 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_111_1 : PLift (rest 49 111 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_111 : Rows 49 111 112 := single (bind c_49_111_0.down c_49_111_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_112_0 : PLift (cut 49 112 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_112_1 : PLift (rest 49 112 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_112 : Rows 49 112 113 := single (bind c_49_112_0.down c_49_112_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_14_0 : PLift (cut 50 14 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_14_1 : PLift (rest 50 14 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_14 : Rows 50 14 15 := single (bind c_50_14_0.down c_50_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_16 : PLift (many 50 16 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_16 : Rows 50 16 17 := block c_50_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_18 : PLift (many 50 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_18 : Rows 50 18 19 := block c_50_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_1 : PLift (many 51 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_1 : Rows 51 1 2 := block c_51_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_52_0 : PLift (cut 51 52 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_52_1 : PLift (rest 51 52 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_52 : Rows 51 52 53 := single (bind c_51_52_0.down c_51_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_66_0 : PLift (cut 51 66 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_66_1 : PLift (rest 51 66 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_66 : Rows 51 66 67 := single (bind c_51_66_0.down c_51_66_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_0 : PLift (cut 51 67 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_1 : PLift (cut 51 67 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_2 : PLift (cut 51 67 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_3 : PLift (cut 51 67 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_4 : PLift (cut 51 67 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_5 : PLift (cut 51 67 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_67_6 : PLift (rest 51 67 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_67 : Rows 51 67 68 := single (bind c_51_67_0.down (bind c_51_67_1.down (bind c_51_67_2.down (bind c_51_67_3.down (bind c_51_67_4.down (bind c_51_67_5.down c_51_67_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_82 : PLift (many 51 82 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_82 : Rows 51 82 84 := block c_51_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_13_0 : PLift (cut 52 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_13_1 : PLift (cut 52 13 5 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_13_2 : PLift (rest 52 13 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_13 : Rows 52 13 14 := single (bind c_52_13_0.down (bind c_52_13_1.down c_52_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_15 : PLift (many 52 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_15 : Rows 52 15 16 := block c_52_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_25_0 : PLift (cut 52 25 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_25_1 : PLift (cut 52 25 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_25_2 : PLift (cut 52 25 15 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_25_3 : PLift (rest 52 25 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_25 : Rows 52 25 26 := single (bind c_52_25_0.down (bind c_52_25_1.down (bind c_52_25_2.down c_52_25_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_30_0 : PLift (cut 52 30 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_30_1 : PLift (cut 52 30 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_30_2 : PLift (cut 52 30 29 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_30_3 : PLift (rest 52 30 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_30 : Rows 52 30 31 := single (bind c_52_30_0.down (bind c_52_30_1.down (bind c_52_30_2.down c_52_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_44_0 : PLift (cut 52 44 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_44_1 : PLift (rest 52 44 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_44 : Rows 52 44 45 := single (bind c_52_44_0.down c_52_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_46_0 : PLift (cut 52 46 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_46_1 : PLift (rest 52 46 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_46 : Rows 52 46 47 := single (bind c_52_46_0.down c_52_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_50_0 : PLift (cut 52 50 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_50_1 : PLift (cut 52 50 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_50_2 : PLift (rest 52 50 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_50 : Rows 52 50 51 := single (bind c_52_50_0.down (bind c_52_50_1.down c_52_50_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_81 : PLift (many 52 81 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_81 : Rows 52 81 84 := block c_52_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_108 : PLift (many 52 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_108 : Rows 52 108 109 := block c_52_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_0 : PLift (cut 53 16 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_1 : PLift (cut 53 16 11 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_2 : PLift (cut 53 16 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_3 : PLift (cut 53 16 19 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_4 : PLift (cut 53 16 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_16_5 : PLift (rest 53 16 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_16 : Rows 53 16 17 := single (bind c_53_16_0.down (bind c_53_16_1.down (bind c_53_16_2.down (bind c_53_16_3.down (bind c_53_16_4.down c_53_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_0 : PLift (cut 53 17 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_1 : PLift (cut 53 17 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_2 : PLift (cut 53 17 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_3 : PLift (cut 53 17 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_4 : PLift (cut 53 17 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_5 : PLift (cut 53 17 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_17_6 : PLift (rest 53 17 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_17 : Rows 53 17 18 := single (bind c_53_17_0.down (bind c_53_17_1.down (bind c_53_17_2.down (bind c_53_17_3.down (bind c_53_17_4.down (bind c_53_17_5.down c_53_17_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_18_0 : PLift (cut 53 18 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_18_1 : PLift (cut 53 18 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_18_2 : PLift (rest 53 18 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_18 : Rows 53 18 19 := single (bind c_53_18_0.down (bind c_53_18_1.down c_53_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_30 : PLift (many 53 30 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_30 : Rows 53 30 32 := block c_53_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_35_0 : PLift (cut 53 35 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_35_1 : PLift (rest 53 35 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_35 : Rows 53 35 36 := single (bind c_53_35_0.down c_53_35_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_36 : PLift (many 53 36 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_36 : Rows 53 36 37 := block c_53_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_0 : PLift (cut 54 13 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_1 : PLift (cut 54 13 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_2 : PLift (cut 54 13 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_3 : PLift (cut 54 13 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_4 : PLift (cut 54 13 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_5 : PLift (cut 54 13 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_13_6 : PLift (rest 54 13 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_13 : Rows 54 13 14 := single (bind c_54_13_0.down (bind c_54_13_1.down (bind c_54_13_2.down (bind c_54_13_3.down (bind c_54_13_4.down (bind c_54_13_5.down c_54_13_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_35 : PLift (many 54 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_35 : Rows 54 35 36 := block c_54_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_50_0 : PLift (cut 54 50 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_50_1 : PLift (rest 54 50 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_50 : Rows 54 50 51 := single (bind c_54_50_0.down c_54_50_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_58_0 : PLift (cut 54 58 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_58_1 : PLift (cut 54 58 14 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_58_2 : PLift (rest 54 58 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_58 : Rows 54 58 59 := single (bind c_54_58_0.down (bind c_54_58_1.down c_54_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_101 : PLift (many 54 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_101 : Rows 54 101 102 := block c_54_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_105 : PLift (many 54 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_105 : Rows 54 105 106 := block c_54_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_107 : PLift (many 54 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_107 : Rows 54 107 108 := block c_54_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_1 : PLift (many 55 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_1 : Rows 55 1 2 := block c_55_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_0 : PLift (cut 55 14 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_1 : PLift (cut 55 14 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_2 : PLift (cut 55 14 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_3 : PLift (cut 55 14 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_4 : PLift (cut 55 14 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_5 : PLift (cut 55 14 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_6 : PLift (cut 55 14 33 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_7 : PLift (cut 55 14 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_8 : PLift (cut 55 14 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_14_9 : PLift (rest 55 14 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_14 : Rows 55 14 15 := single (bind c_55_14_0.down (bind c_55_14_1.down (bind c_55_14_2.down (bind c_55_14_3.down (bind c_55_14_4.down (bind c_55_14_5.down (bind c_55_14_6.down (bind c_55_14_7.down (bind c_55_14_8.down c_55_14_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_0 : PLift (cut 55 25 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_1 : PLift (cut 55 25 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_2 : PLift (cut 55 25 16 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_3 : PLift (cut 55 25 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_4 : PLift (cut 55 25 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_5 : PLift (cut 55 25 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_25_6 : PLift (rest 55 25 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_25 : Rows 55 25 26 := single (bind c_55_25_0.down (bind c_55_25_1.down (bind c_55_25_2.down (bind c_55_25_3.down (bind c_55_25_4.down (bind c_55_25_5.down c_55_25_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_39_0 : PLift (cut 55 39 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_39_1 : PLift (cut 55 39 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_39_2 : PLift (cut 55 39 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_39_3 : PLift (cut 55 39 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_39_4 : PLift (rest 55 39 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_39 : Rows 55 39 40 := single (bind c_55_39_0.down (bind c_55_39_1.down (bind c_55_39_2.down (bind c_55_39_3.down c_55_39_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_0 : PLift (cut 55 49 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_1 : PLift (cut 55 49 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_2 : PLift (cut 55 49 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_3 : PLift (cut 55 49 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_4 : PLift (cut 55 49 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_49_5 : PLift (rest 55 49 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_49 : Rows 55 49 50 := single (bind c_55_49_0.down (bind c_55_49_1.down (bind c_55_49_2.down (bind c_55_49_3.down (bind c_55_49_4.down c_55_49_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_64 : PLift (many 55 64 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_64 : Rows 55 64 65 := block c_55_64.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_0 : PLift (cut 55 74 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_1 : PLift (cut 55 74 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_2 : PLift (cut 55 74 5 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_3 : PLift (cut 55 74 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_4 : PLift (cut 55 74 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_5 : PLift (cut 55 74 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_74_6 : PLift (rest 55 74 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_74 : Rows 55 74 75 := single (bind c_55_74_0.down (bind c_55_74_1.down (bind c_55_74_2.down (bind c_55_74_3.down (bind c_55_74_4.down (bind c_55_74_5.down c_55_74_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_79_0 : PLift (cut 55 79 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_79_1 : PLift (cut 55 79 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_79_2 : PLift (rest 55 79 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_79 : Rows 55 79 80 := single (bind c_55_79_0.down (bind c_55_79_1.down c_55_79_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_83_0 : PLift (cut 55 83 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_83_1 : PLift (cut 55 83 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_83_2 : PLift (cut 55 83 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_83_3 : PLift (rest 55 83 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_83 : Rows 55 83 84 := single (bind c_55_83_0.down (bind c_55_83_1.down (bind c_55_83_2.down c_55_83_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_0 : PLift (cut 55 86 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_1 : PLift (cut 55 86 3 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_2 : PLift (cut 55 86 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_3 : PLift (cut 55 86 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_4 : PLift (cut 55 86 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_86_5 : PLift (rest 55 86 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_86 : Rows 55 86 87 := single (bind c_55_86_0.down (bind c_55_86_1.down (bind c_55_86_2.down (bind c_55_86_3.down (bind c_55_86_4.down c_55_86_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_101_0 : PLift (cut 55 101 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_101_1 : PLift (rest 55 101 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_101 : Rows 55 101 102 := single (bind c_55_101_0.down c_55_101_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_6_0 : PLift (cut 56 6 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_6_1 : PLift (rest 56 6 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_6 : Rows 56 6 7 := single (bind c_56_6_0.down c_56_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_9_0 : PLift (cut 56 9 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_9_1 : PLift (cut 56 9 5 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_9_2 : PLift (cut 56 9 16 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_9_3 : PLift (cut 56 9 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_9_4 : PLift (rest 56 9 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_9 : Rows 56 9 10 := single (bind c_56_9_0.down (bind c_56_9_1.down (bind c_56_9_2.down (bind c_56_9_3.down c_56_9_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_70_0 : PLift (cut 56 70 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_70_1 : PLift (cut 56 70 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_70_2 : PLift (cut 56 70 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_70_3 : PLift (cut 56 70 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_70_4 : PLift (rest 56 70 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_70 : Rows 56 70 71 := single (bind c_56_70_0.down (bind c_56_70_1.down (bind c_56_70_2.down (bind c_56_70_3.down c_56_70_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_81_0 : PLift (cut 56 81 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_81_1 : PLift (rest 56 81 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_81 : Rows 56 81 82 := single (bind c_56_81_0.down c_56_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_0 : PLift (cut 56 89 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_1 : PLift (cut 56 89 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_2 : PLift (cut 56 89 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_3 : PLift (cut 56 89 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_4 : PLift (cut 56 89 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_5 : PLift (cut 56 89 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_89_6 : PLift (rest 56 89 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_89 : Rows 56 89 90 := single (bind c_56_89_0.down (bind c_56_89_1.down (bind c_56_89_2.down (bind c_56_89_3.down (bind c_56_89_4.down (bind c_56_89_5.down c_56_89_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_108_0 : PLift (cut 56 108 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_108_1 : PLift (cut 56 108 8 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_108_2 : PLift (rest 56 108 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_108 : Rows 56 108 109 := single (bind c_56_108_0.down (bind c_56_108_1.down c_56_108_2.down))

end KThree.SupportBatch3
