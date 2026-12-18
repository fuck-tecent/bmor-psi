import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_11_0 : PLift (cut 57 11 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_11_1 : PLift (rest 57 11 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_11 : Rows 57 11 12 := single (bind c_57_11_0.down c_57_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_12_0 : PLift (cut 57 12 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_12_1 : PLift (cut 57 12 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_12_2 : PLift (cut 57 12 32 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_12_3 : PLift (rest 57 12 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_12 : Rows 57 12 13 := single (bind c_57_12_0.down (bind c_57_12_1.down (bind c_57_12_2.down c_57_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_0 : PLift (cut 57 22 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_1 : PLift (cut 57 22 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_2 : PLift (cut 57 22 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_3 : PLift (cut 57 22 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_4 : PLift (cut 57 22 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_5 : PLift (cut 57 22 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_6 : PLift (cut 57 22 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_7 : PLift (cut 57 22 28 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_8 : PLift (cut 57 22 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_9 : PLift (cut 57 22 40 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_22_10 : PLift (rest 57 22 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_22 : Rows 57 22 23 := single (bind c_57_22_0.down (bind c_57_22_1.down (bind c_57_22_2.down (bind c_57_22_3.down (bind c_57_22_4.down (bind c_57_22_5.down (bind c_57_22_6.down (bind c_57_22_7.down (bind c_57_22_8.down (bind c_57_22_9.down c_57_22_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_32_0 : PLift (cut 57 32 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_32_1 : PLift (rest 57 32 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_32 : Rows 57 32 33 := single (bind c_57_32_0.down c_57_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_44 : PLift (many 57 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_57_44 : Rows 57 44 45 := block c_57_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_62_0 : PLift (cut 57 62 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_62_1 : PLift (rest 57 62 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_62 : Rows 57 62 63 := single (bind c_57_62_0.down c_57_62_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_67_0 : PLift (cut 57 67 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_67_1 : PLift (rest 57 67 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_67 : Rows 57 67 68 := single (bind c_57_67_0.down c_57_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_77_0 : PLift (cut 57 77 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_77_1 : PLift (rest 57 77 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_77 : Rows 57 77 78 := single (bind c_57_77_0.down c_57_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_88_0 : PLift (cut 57 88 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_57_88_1 : PLift (rest 57 88 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_57_88 : Rows 57 88 89 := single (bind c_57_88_0.down c_57_88_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_5 : PLift (many 58 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_5 : Rows 58 5 6 := block c_58_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_6_0 : PLift (cut 58 6 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_6_1 : PLift (rest 58 6 38 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_6 : Rows 58 6 7 := single (bind c_58_6_0.down c_58_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_8_0 : PLift (cut 58 8 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_8_1 : PLift (cut 58 8 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_8_2 : PLift (cut 58 8 21 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_8_3 : PLift (rest 58 8 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_8 : Rows 58 8 9 := single (bind c_58_8_0.down (bind c_58_8_1.down (bind c_58_8_2.down c_58_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_16_0 : PLift (cut 58 16 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_16_1 : PLift (cut 58 16 36 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_16_2 : PLift (rest 58 16 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_16 : Rows 58 16 17 := single (bind c_58_16_0.down (bind c_58_16_1.down c_58_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_36_0 : PLift (cut 58 36 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_36_1 : PLift (cut 58 36 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_36_2 : PLift (rest 58 36 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_36 : Rows 58 36 37 := single (bind c_58_36_0.down (bind c_58_36_1.down c_58_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_44 : PLift (many 58 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_44 : Rows 58 44 45 := block c_58_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_49_0 : PLift (cut 58 49 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_49_1 : PLift (cut 58 49 9 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_49_2 : PLift (rest 58 49 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_49 : Rows 58 49 50 := single (bind c_58_49_0.down (bind c_58_49_1.down c_58_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_64_0 : PLift (cut 58 64 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_64_1 : PLift (cut 58 64 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_64_2 : PLift (cut 58 64 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_64_3 : PLift (cut 58 64 14 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_64_4 : PLift (rest 58 64 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_64 : Rows 58 64 65 := single (bind c_58_64_0.down (bind c_58_64_1.down (bind c_58_64_2.down (bind c_58_64_3.down c_58_64_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_95_0 : PLift (cut 58 95 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_95_1 : PLift (rest 58 95 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_58_95 : Rows 58 95 96 := single (bind c_58_95_0.down c_58_95_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_58_107 : PLift (many 58 107 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_58_107 : Rows 58 107 108 := block c_58_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_0_0 : PLift (cut 59 0 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_0_1 : PLift (rest 59 0 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_0 : Rows 59 0 1 := single (bind c_59_0_0.down c_59_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_9 : PLift (many 59 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_59_9 : Rows 59 9 10 := block c_59_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_25_0 : PLift (cut 59 25 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_25_1 : PLift (cut 59 25 25 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_25_2 : PLift (cut 59 25 30 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_25_3 : PLift (cut 59 25 34 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_25_4 : PLift (rest 59 25 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_25 : Rows 59 25 26 := single (bind c_59_25_0.down (bind c_59_25_1.down (bind c_59_25_2.down (bind c_59_25_3.down c_59_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_58_0 : PLift (cut 59 58 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_58_1 : PLift (rest 59 58 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_58 : Rows 59 58 59 := single (bind c_59_58_0.down c_59_58_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_66_0 : PLift (cut 59 66 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_66_1 : PLift (cut 59 66 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_66_2 : PLift (cut 59 66 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_66_3 : PLift (cut 59 66 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_59_66_4 : PLift (rest 59 66 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_59_66 : Rows 59 66 67 := single (bind c_59_66_0.down (bind c_59_66_1.down (bind c_59_66_2.down (bind c_59_66_3.down c_59_66_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_12_0 : PLift (cut 60 12 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_12_1 : PLift (rest 60 12 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_12 : Rows 60 12 13 := single (bind c_60_12_0.down c_60_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_14_0 : PLift (cut 60 14 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_14_1 : PLift (cut 60 14 10 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_14_2 : PLift (cut 60 14 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_14_3 : PLift (rest 60 14 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_14 : Rows 60 14 15 := single (bind c_60_14_0.down (bind c_60_14_1.down (bind c_60_14_2.down c_60_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_19 : PLift (many 60 19 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_60_19 : Rows 60 19 20 := block c_60_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_0 : PLift (cut 60 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_1 : PLift (cut 60 32 8 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_2 : PLift (cut 60 32 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_3 : PLift (cut 60 32 27 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_4 : PLift (cut 60 32 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_5 : PLift (cut 60 32 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_32_6 : PLift (rest 60 32 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_32 : Rows 60 32 33 := single (bind c_60_32_0.down (bind c_60_32_1.down (bind c_60_32_2.down (bind c_60_32_3.down (bind c_60_32_4.down (bind c_60_32_5.down c_60_32_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_39_0 : PLift (cut 60 39 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_39_1 : PLift (cut 60 39 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_39_2 : PLift (rest 60 39 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_39 : Rows 60 39 40 := single (bind c_60_39_0.down (bind c_60_39_1.down c_60_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_42_0 : PLift (cut 60 42 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_42_1 : PLift (rest 60 42 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_42 : Rows 60 42 43 := single (bind c_60_42_0.down c_60_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_45_0 : PLift (cut 60 45 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_45_1 : PLift (cut 60 45 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_45_2 : PLift (cut 60 45 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_45_3 : PLift (rest 60 45 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_45 : Rows 60 45 46 := single (bind c_60_45_0.down (bind c_60_45_1.down (bind c_60_45_2.down c_60_45_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_51_0 : PLift (cut 60 51 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_51_1 : PLift (cut 60 51 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_51_2 : PLift (cut 60 51 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_51_3 : PLift (rest 60 51 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_51 : Rows 60 51 52 := single (bind c_60_51_0.down (bind c_60_51_1.down (bind c_60_51_2.down c_60_51_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_54_0 : PLift (cut 60 54 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_54_1 : PLift (rest 60 54 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_54 : Rows 60 54 55 := single (bind c_60_54_0.down c_60_54_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_0 : PLift (cut 60 66 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_1 : PLift (cut 60 66 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_2 : PLift (cut 60 66 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_3 : PLift (cut 60 66 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_4 : PLift (cut 60 66 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_5 : PLift (cut 60 66 19 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_60_66_6 : PLift (rest 60 66 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_60_66 : Rows 60 66 67 := single (bind c_60_66_0.down (bind c_60_66_1.down (bind c_60_66_2.down (bind c_60_66_3.down (bind c_60_66_4.down (bind c_60_66_5.down c_60_66_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_18_0 : PLift (cut 61 18 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_18_1 : PLift (cut 61 18 15 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_18_2 : PLift (cut 61 18 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_18_3 : PLift (cut 61 18 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_18_4 : PLift (rest 61 18 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_18 : Rows 61 18 19 := single (bind c_61_18_0.down (bind c_61_18_1.down (bind c_61_18_2.down (bind c_61_18_3.down c_61_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_19_0 : PLift (cut 61 19 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_19_1 : PLift (rest 61 19 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_19 : Rows 61 19 20 := single (bind c_61_19_0.down c_61_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_35_0 : PLift (cut 61 35 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_35_1 : PLift (cut 61 35 21 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_35_2 : PLift (cut 61 35 34 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_35_3 : PLift (rest 61 35 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_35 : Rows 61 35 36 := single (bind c_61_35_0.down (bind c_61_35_1.down (bind c_61_35_2.down c_61_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_56_0 : PLift (cut 61 56 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_56_1 : PLift (rest 61 56 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_56 : Rows 61 56 57 := single (bind c_61_56_0.down c_61_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_0 : PLift (cut 61 59 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_1 : PLift (cut 61 59 4 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_2 : PLift (cut 61 59 10 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_3 : PLift (cut 61 59 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_4 : PLift (cut 61 59 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_5 : PLift (cut 61 59 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_59_6 : PLift (rest 61 59 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_59 : Rows 61 59 60 := single (bind c_61_59_0.down (bind c_61_59_1.down (bind c_61_59_2.down (bind c_61_59_3.down (bind c_61_59_4.down (bind c_61_59_5.down c_61_59_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_0 : PLift (cut 61 60 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_1 : PLift (cut 61 60 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_2 : PLift (cut 61 60 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_3 : PLift (cut 61 60 14 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_4 : PLift (cut 61 60 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_5 : PLift (cut 61 60 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_60_6 : PLift (rest 61 60 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_60 : Rows 61 60 61 := single (bind c_61_60_0.down (bind c_61_60_1.down (bind c_61_60_2.down (bind c_61_60_3.down (bind c_61_60_4.down (bind c_61_60_5.down c_61_60_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_0 : PLift (cut 61 70 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_1 : PLift (cut 61 70 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_2 : PLift (cut 61 70 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_3 : PLift (cut 61 70 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_4 : PLift (cut 61 70 29 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_70_5 : PLift (rest 61 70 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_70 : Rows 61 70 71 := single (bind c_61_70_0.down (bind c_61_70_1.down (bind c_61_70_2.down (bind c_61_70_3.down (bind c_61_70_4.down c_61_70_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_76_0 : PLift (cut 61 76 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_76_1 : PLift (cut 61 76 15 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_76_2 : PLift (rest 61 76 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_76 : Rows 61 76 77 := single (bind c_61_76_0.down (bind c_61_76_1.down c_61_76_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_87_0 : PLift (cut 61 87 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_87_1 : PLift (cut 61 87 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_87_2 : PLift (rest 61 87 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_61_87 : Rows 61 87 88 := single (bind c_61_87_0.down (bind c_61_87_1.down c_61_87_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_92 : PLift (many 61 92 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_92 : Rows 61 92 95 := block c_61_92.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_95 : PLift (many 61 95 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_95 : Rows 61 95 97 := block c_61_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_61_105 : PLift (many 61 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_61_105 : Rows 61 105 106 := block c_61_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_8_0 : PLift (cut 62 8 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_8_1 : PLift (cut 62 8 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_8_2 : PLift (rest 62 8 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_8 : Rows 62 8 9 := single (bind c_62_8_0.down (bind c_62_8_1.down c_62_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_21_0 : PLift (cut 62 21 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_21_1 : PLift (rest 62 21 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_21 : Rows 62 21 22 := single (bind c_62_21_0.down c_62_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_29_0 : PLift (cut 62 29 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_29_1 : PLift (cut 62 29 18 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_62_29_2 : PLift (rest 62 29 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_62_29 : Rows 62 29 30 := single (bind c_62_29_0.down (bind c_62_29_1.down c_62_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_3_0 : PLift (cut 63 3 0 33 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_3_1 : PLift (rest 63 3 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_3 : Rows 63 3 4 := single (bind c_63_3_0.down c_63_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_4_0 : PLift (cut 63 4 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_4_1 : PLift (rest 63 4 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_4 : Rows 63 4 5 := single (bind c_63_4_0.down c_63_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_5 : PLift (many 63 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_5 : Rows 63 5 6 := block c_63_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_21_0 : PLift (cut 63 21 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_21_1 : PLift (cut 63 21 27 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_21_2 : PLift (rest 63 21 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_21 : Rows 63 21 22 := single (bind c_63_21_0.down (bind c_63_21_1.down c_63_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_29_0 : PLift (cut 63 29 0 36 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_29_1 : PLift (cut 63 29 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_29_2 : PLift (rest 63 29 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_29 : Rows 63 29 30 := single (bind c_63_29_0.down (bind c_63_29_1.down c_63_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_49_0 : PLift (cut 63 49 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_49_1 : PLift (cut 63 49 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_49_2 : PLift (cut 63 49 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_49_3 : PLift (rest 63 49 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_49 : Rows 63 49 50 := single (bind c_63_49_0.down (bind c_63_49_1.down (bind c_63_49_2.down c_63_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_58_0 : PLift (cut 63 58 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_58_1 : PLift (cut 63 58 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_58_2 : PLift (rest 63 58 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_63_58 : Rows 63 58 59 := single (bind c_63_58_0.down (bind c_63_58_1.down c_63_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_80 : PLift (many 63 80 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_80 : Rows 63 80 82 := block c_63_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_82 : PLift (many 63 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_82 : Rows 63 82 83 := block c_63_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_63_105 : PLift (many 63 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_63_105 : Rows 63 105 106 := block c_63_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_4_0 : PLift (cut 64 4 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_4_1 : PLift (rest 64 4 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_4 : Rows 64 4 5 := single (bind c_64_4_0.down c_64_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_35_0 : PLift (cut 64 35 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_35_1 : PLift (cut 64 35 15 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_35_2 : PLift (cut 64 35 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_35_3 : PLift (rest 64 35 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_35 : Rows 64 35 36 := single (bind c_64_35_0.down (bind c_64_35_1.down (bind c_64_35_2.down c_64_35_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_44_0 : PLift (cut 64 44 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_44_1 : PLift (cut 64 44 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_44_2 : PLift (cut 64 44 18 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_44_3 : PLift (rest 64 44 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_44 : Rows 64 44 45 := single (bind c_64_44_0.down (bind c_64_44_1.down (bind c_64_44_2.down c_64_44_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_47 : PLift (many 64 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_64_47 : Rows 64 47 48 := block c_64_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_98_0 : PLift (cut 64 98 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_64_98_1 : PLift (rest 64 98 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_64_98 : Rows 64 98 99 := single (bind c_64_98_0.down c_64_98_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_6_0 : PLift (cut 65 6 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_6_1 : PLift (cut 65 6 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_6_2 : PLift (rest 65 6 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_6 : Rows 65 6 7 := single (bind c_65_6_0.down (bind c_65_6_1.down c_65_6_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_0 : PLift (cut 65 21 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_1 : PLift (cut 65 21 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_2 : PLift (cut 65 21 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_3 : PLift (cut 65 21 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_4 : PLift (cut 65 21 28 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_5 : PLift (cut 65 21 35 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_21_6 : PLift (rest 65 21 36 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_21 : Rows 65 21 22 := single (bind c_65_21_0.down (bind c_65_21_1.down (bind c_65_21_2.down (bind c_65_21_3.down (bind c_65_21_4.down (bind c_65_21_5.down c_65_21_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_64_0 : PLift (cut 65 64 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_64_1 : PLift (cut 65 64 15 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_64_2 : PLift (rest 65 64 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_64 : Rows 65 64 65 := single (bind c_65_64_0.down (bind c_65_64_1.down c_65_64_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_72 : PLift (many 65 72 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_72 : Rows 65 72 73 := block c_65_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_75_0 : PLift (cut 65 75 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_75_1 : PLift (cut 65 75 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_75_2 : PLift (rest 65 75 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_75 : Rows 65 75 76 := single (bind c_65_75_0.down (bind c_65_75_1.down c_65_75_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_79 : PLift (many 65 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_65_79 : Rows 65 79 80 := block c_65_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_87_0 : PLift (cut 65 87 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_87_1 : PLift (rest 65 87 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_87 : Rows 65 87 88 := single (bind c_65_87_0.down c_65_87_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_104_0 : PLift (cut 65 104 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_104_1 : PLift (cut 65 104 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_65_104_2 : PLift (rest 65 104 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_65_104 : Rows 65 104 105 := single (bind c_65_104_0.down (bind c_65_104_1.down c_65_104_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_34_0 : PLift (cut 66 34 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_34_1 : PLift (cut 66 34 21 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_34_2 : PLift (cut 66 34 29 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_34_3 : PLift (rest 66 34 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_34 : Rows 66 34 35 := single (bind c_66_34_0.down (bind c_66_34_1.down (bind c_66_34_2.down c_66_34_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_44_0 : PLift (cut 66 44 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_44_1 : PLift (rest 66 44 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_44 : Rows 66 44 45 := single (bind c_66_44_0.down c_66_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_51_0 : PLift (cut 66 51 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_51_1 : PLift (rest 66 51 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_66_51 : Rows 66 51 52 := single (bind c_66_51_0.down c_66_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_80 : PLift (many 66 80 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_80 : Rows 66 80 84 := block c_66_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_66_98 : PLift (many 66 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_66_98 : Rows 66 98 99 := block c_66_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_30_0 : PLift (cut 67 30 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_30_1 : PLift (cut 67 30 20 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_30_2 : PLift (cut 67 30 34 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_30_3 : PLift (rest 67 30 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_30 : Rows 67 30 31 := single (bind c_67_30_0.down (bind c_67_30_1.down (bind c_67_30_2.down c_67_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_63_0 : PLift (cut 67 63 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_63_1 : PLift (cut 67 63 18 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_63_2 : PLift (rest 67 63 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_67_63 : Rows 67 63 64 := single (bind c_67_63_0.down (bind c_67_63_1.down c_67_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_81 : PLift (many 67 81 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_81 : Rows 67 81 82 := block c_67_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_96 : PLift (many 67 96 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_96 : Rows 67 96 97 := block c_67_96.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_67_99 : PLift (many 67 99 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_67_99 : Rows 67 99 100 := block c_67_99.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_33_0 : PLift (cut 68 33 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_33_1 : PLift (rest 68 33 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_33 : Rows 68 33 34 := single (bind c_68_33_0.down c_68_33_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_35_0 : PLift (cut 68 35 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_35_1 : PLift (cut 68 35 27 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_35_2 : PLift (rest 68 35 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_35 : Rows 68 35 36 := single (bind c_68_35_0.down (bind c_68_35_1.down c_68_35_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_41 : PLift (many 68 41 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_68_41 : Rows 68 41 42 := block c_68_41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_67_0 : PLift (cut 68 67 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_67_1 : PLift (cut 68 67 12 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_67_2 : PLift (cut 68 67 19 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_67_3 : PLift (rest 68 67 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_67 : Rows 68 67 68 := single (bind c_68_67_0.down (bind c_68_67_1.down (bind c_68_67_2.down c_68_67_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_69_0 : PLift (cut 68 69 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_69_1 : PLift (cut 68 69 26 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_69_2 : PLift (rest 68 69 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_69 : Rows 68 69 70 := single (bind c_68_69_0.down (bind c_68_69_1.down c_68_69_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_81_0 : PLift (cut 68 81 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_81_1 : PLift (rest 68 81 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_81 : Rows 68 81 82 := single (bind c_68_81_0.down c_68_81_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_95_0 : PLift (cut 68 95 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_68_95_1 : PLift (rest 68 95 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_68_95 : Rows 68 95 96 := single (bind c_68_95_0.down c_68_95_1.down)

end KThree.SupportBatch3
