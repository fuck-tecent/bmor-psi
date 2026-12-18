import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_2 : PLift (many 119 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_119_2 : Rows 119 2 3 := block c_119_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_30 : PLift (many 119 30 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_119_30 : Rows 119 30 32 := block c_119_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_38 : PLift (many 119 38 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_119_38 : Rows 119 38 40 := block c_119_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_63_0 : PLift (cut 119 63 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_63_1 : PLift (cut 119 63 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_63_2 : PLift (cut 119 63 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_63_3 : PLift (rest 119 63 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_63 : Rows 119 63 64 := single (bind c_119_63_0.down (bind c_119_63_1.down (bind c_119_63_2.down c_119_63_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_67_0 : PLift (cut 119 67 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_67_1 : PLift (rest 119 67 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_67 : Rows 119 67 68 := single (bind c_119_67_0.down c_119_67_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_12_0 : PLift (cut 120 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_12_1 : PLift (cut 120 12 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_12_2 : PLift (cut 120 12 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_12_3 : PLift (cut 120 12 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_12_4 : PLift (rest 120 12 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_120_12 : Rows 120 12 13 := single (bind c_120_12_0.down (bind c_120_12_1.down (bind c_120_12_2.down (bind c_120_12_3.down c_120_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_4_0 : PLift (cut 121 4 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_4_1 : PLift (rest 121 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_4 : Rows 121 4 5 := single (bind c_121_4_0.down c_121_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_25 : PLift (many 121 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_121_25 : Rows 121 25 26 := block c_121_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_45_0 : PLift (cut 121 45 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_45_1 : PLift (rest 121 45 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_45 : Rows 121 45 46 := single (bind c_121_45_0.down c_121_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_8_0 : PLift (cut 122 8 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_8_1 : PLift (cut 122 8 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_8_2 : PLift (rest 122 8 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_8 : Rows 122 8 9 := single (bind c_122_8_0.down (bind c_122_8_1.down c_122_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_32_0 : PLift (cut 122 32 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_32_1 : PLift (rest 122 32 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_32 : Rows 122 32 33 := single (bind c_122_32_0.down c_122_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_48 : PLift (many 122 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_48 : Rows 122 48 49 := block c_122_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_9_0 : PLift (cut 123 9 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_9_1 : PLift (cut 123 9 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_9_2 : PLift (rest 123 9 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_9 : Rows 123 9 10 := single (bind c_123_9_0.down (bind c_123_9_1.down c_123_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_25_0 : PLift (cut 123 25 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_25_1 : PLift (cut 123 25 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_25_2 : PLift (cut 123 25 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_25_3 : PLift (cut 123 25 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_25_4 : PLift (rest 123 25 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_25 : Rows 123 25 26 := single (bind c_123_25_0.down (bind c_123_25_1.down (bind c_123_25_2.down (bind c_123_25_3.down c_123_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_29 : PLift (many 123 29 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_123_29 : Rows 123 29 30 := block c_123_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_51_0 : PLift (cut 123 51 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_51_1 : PLift (rest 123 51 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_51 : Rows 123 51 52 := single (bind c_123_51_0.down c_123_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_10 : PLift (many 124 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_124_10 : Rows 124 10 11 := block c_124_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_18_0 : PLift (cut 124 18 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_18_1 : PLift (cut 124 18 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_18_2 : PLift (rest 124 18 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_124_18 : Rows 124 18 19 := single (bind c_124_18_0.down (bind c_124_18_1.down c_124_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_22_0 : PLift (cut 124 22 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_22_1 : PLift (cut 124 22 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_22_2 : PLift (rest 124 22 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_124_22 : Rows 124 22 23 := single (bind c_124_22_0.down (bind c_124_22_1.down c_124_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_33 : PLift (many 124 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_124_33 : Rows 124 33 34 := block c_124_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_42 : PLift (many 124 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_124_42 : Rows 124 42 43 := block c_124_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_33 : PLift (many 125 33 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_125_33 : Rows 125 33 35 := block c_125_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_42_0 : PLift (cut 125 42 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_42_1 : PLift (cut 125 42 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_42_2 : PLift (rest 125 42 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_42 : Rows 125 42 43 := single (bind c_125_42_0.down (bind c_125_42_1.down c_125_42_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_0 : PLift (cut 126 10 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_1 : PLift (cut 126 10 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_2 : PLift (cut 126 10 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_3 : PLift (cut 126 10 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_4 : PLift (cut 126 10 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_5 : PLift (cut 126 10 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_6 : PLift (cut 126 10 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_10_7 : PLift (rest 126 10 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_126_10 : Rows 126 10 11 := single (bind c_126_10_0.down (bind c_126_10_1.down (bind c_126_10_2.down (bind c_126_10_3.down (bind c_126_10_4.down (bind c_126_10_5.down (bind c_126_10_6.down c_126_10_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_28 : PLift (many 126 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_126_28 : Rows 126 28 29 := block c_126_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_2_0 : PLift (cut 127 2 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_2_1 : PLift (rest 127 2 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_2 : Rows 127 2 3 := single (bind c_127_2_0.down c_127_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_7_0 : PLift (cut 127 7 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_7_1 : PLift (cut 127 7 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_7_2 : PLift (rest 127 7 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_7 : Rows 127 7 8 := single (bind c_127_7_0.down (bind c_127_7_1.down c_127_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_10_0 : PLift (cut 127 10 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_10_1 : PLift (cut 127 10 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_10_2 : PLift (cut 127 10 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_10_3 : PLift (cut 127 10 7 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_10_4 : PLift (rest 127 10 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_10 : Rows 127 10 11 := single (bind c_127_10_0.down (bind c_127_10_1.down (bind c_127_10_2.down (bind c_127_10_3.down c_127_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_0 : PLift (cut 127 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_1 : PLift (cut 127 19 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_2 : PLift (cut 127 19 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_3 : PLift (cut 127 19 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_4 : PLift (cut 127 19 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_5 : PLift (cut 127 19 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_19_6 : PLift (rest 127 19 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_19 : Rows 127 19 20 := single (bind c_127_19_0.down (bind c_127_19_1.down (bind c_127_19_2.down (bind c_127_19_3.down (bind c_127_19_4.down (bind c_127_19_5.down c_127_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_32_0 : PLift (cut 127 32 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_32_1 : PLift (rest 127 32 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_32 : Rows 127 32 33 := single (bind c_127_32_0.down c_127_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_10 : PLift (many 128 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_10 : Rows 128 10 11 := block c_128_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_11_0 : PLift (cut 128 11 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_11_1 : PLift (cut 128 11 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_11_2 : PLift (cut 128 11 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_11_3 : PLift (rest 128 11 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_11 : Rows 128 11 12 := single (bind c_128_11_0.down (bind c_128_11_1.down (bind c_128_11_2.down c_128_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_14_0 : PLift (cut 128 14 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_14_1 : PLift (cut 128 14 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_14_2 : PLift (rest 128 14 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_14 : Rows 128 14 15 := single (bind c_128_14_0.down (bind c_128_14_1.down c_128_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_34_0 : PLift (cut 128 34 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_34_1 : PLift (rest 128 34 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_34 : Rows 128 34 35 := single (bind c_128_34_0.down c_128_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_42_0 : PLift (cut 128 42 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_42_1 : PLift (rest 128 42 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_42 : Rows 128 42 43 := single (bind c_128_42_0.down c_128_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_48 : PLift (many 128 48 26 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_48 : Rows 128 48 74 := block c_128_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_9_0 : PLift (cut 129 9 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_9_1 : PLift (cut 129 9 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_9_2 : PLift (rest 129 9 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_129_9 : Rows 129 9 10 := single (bind c_129_9_0.down (bind c_129_9_1.down c_129_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_43 : PLift (many 129 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_129_43 : Rows 129 43 44 := block c_129_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_0_0 : PLift (cut 130 0 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_0_1 : PLift (rest 130 0 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_0 : Rows 130 0 1 := single (bind c_130_0_0.down c_130_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_18_0 : PLift (cut 130 18 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_18_1 : PLift (cut 130 18 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_18_2 : PLift (rest 130 18 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_18 : Rows 130 18 19 := single (bind c_130_18_0.down (bind c_130_18_1.down c_130_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_33 : PLift (many 130 33 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_130_33 : Rows 130 33 35 := block c_130_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_32 : PLift (many 131 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_131_32 : Rows 131 32 33 := block c_131_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_36_0 : PLift (cut 131 36 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_36_1 : PLift (cut 131 36 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_36_2 : PLift (rest 131 36 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_131_36 : Rows 131 36 37 := single (bind c_131_36_0.down (bind c_131_36_1.down c_131_36_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_28_0 : PLift (cut 132 28 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_28_1 : PLift (cut 132 28 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_28_2 : PLift (rest 132 28 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_132_28 : Rows 132 28 29 := single (bind c_132_28_0.down (bind c_132_28_1.down c_132_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_45_0 : PLift (cut 132 45 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_45_1 : PLift (rest 132 45 2 = true) := ⟨completed (by decide +kernel)⟩
theorem r_132_45 : Rows 132 45 46 := single (bind c_132_45_0.down c_132_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_10_0 : PLift (cut 133 10 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_10_1 : PLift (cut 133 10 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_10_2 : PLift (cut 133 10 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_10_3 : PLift (rest 133 10 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_10 : Rows 133 10 11 := single (bind c_133_10_0.down (bind c_133_10_1.down (bind c_133_10_2.down c_133_10_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_13_0 : PLift (cut 133 13 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_13_1 : PLift (cut 133 13 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_13_2 : PLift (cut 133 13 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_13_3 : PLift (cut 133 13 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_13_4 : PLift (rest 133 13 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_13 : Rows 133 13 14 := single (bind c_133_13_0.down (bind c_133_13_1.down (bind c_133_13_2.down (bind c_133_13_3.down c_133_13_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_2_0 : PLift (cut 134 2 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_2_1 : PLift (cut 134 2 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_2_2 : PLift (cut 134 2 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_2_3 : PLift (rest 134 2 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_134_2 : Rows 134 2 3 := single (bind c_134_2_0.down (bind c_134_2_1.down (bind c_134_2_2.down c_134_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_21_0 : PLift (cut 134 21 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_21_1 : PLift (cut 134 21 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_21_2 : PLift (rest 134 21 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_134_21 : Rows 134 21 22 := single (bind c_134_21_0.down (bind c_134_21_1.down c_134_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_26 : PLift (many 134 26 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_134_26 : Rows 134 26 28 := block c_134_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_40 : PLift (many 134 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_134_40 : Rows 134 40 41 := block c_134_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_5 : PLift (many 135 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_135_5 : Rows 135 5 6 := block c_135_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_6_0 : PLift (cut 135 6 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_6_1 : PLift (rest 135 6 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_135_6 : Rows 135 6 7 := single (bind c_135_6_0.down c_135_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_2 : PLift (many 136 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_136_2 : Rows 136 2 3 := block c_136_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_7_0 : PLift (cut 136 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_7_1 : PLift (rest 136 7 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_136_7 : Rows 136 7 8 := single (bind c_136_7_0.down c_136_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_8 : PLift (many 136 8 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_136_8 : Rows 136 8 11 := block c_136_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_12 : PLift (many 136 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_136_12 : Rows 136 12 13 := block c_136_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_20_0 : PLift (cut 136 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_20_1 : PLift (cut 136 20 8 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_20_2 : PLift (rest 136 20 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_136_20 : Rows 136 20 21 := single (bind c_136_20_0.down (bind c_136_20_1.down c_136_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_0 : PLift (cut 137 9 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_1 : PLift (cut 137 9 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_2 : PLift (cut 137 9 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_3 : PLift (cut 137 9 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_4 : PLift (cut 137 9 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_9_5 : PLift (rest 137 9 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_9 : Rows 137 9 10 := single (bind c_137_9_0.down (bind c_137_9_1.down (bind c_137_9_2.down (bind c_137_9_3.down (bind c_137_9_4.down c_137_9_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_14_0 : PLift (cut 137 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_14_1 : PLift (cut 137 14 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_14_2 : PLift (rest 137 14 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_14 : Rows 137 14 15 := single (bind c_137_14_0.down (bind c_137_14_1.down c_137_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_23_0 : PLift (cut 137 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_23_1 : PLift (cut 137 23 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_23_2 : PLift (cut 137 23 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_23_3 : PLift (rest 137 23 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_23 : Rows 137 23 24 := single (bind c_137_23_0.down (bind c_137_23_1.down (bind c_137_23_2.down c_137_23_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_44_0 : PLift (cut 137 44 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_44_1 : PLift (rest 137 44 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_44 : Rows 137 44 45 := single (bind c_137_44_0.down c_137_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_1_0 : PLift (cut 138 1 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_1_1 : PLift (cut 138 1 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_1_2 : PLift (cut 138 1 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_1_3 : PLift (rest 138 1 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_1 : Rows 138 1 2 := single (bind c_138_1_0.down (bind c_138_1_1.down (bind c_138_1_2.down c_138_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_6_0 : PLift (cut 138 6 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_6_1 : PLift (rest 138 6 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_6 : Rows 138 6 7 := single (bind c_138_6_0.down c_138_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_10_0 : PLift (cut 138 10 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_10_1 : PLift (cut 138 10 1 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_10_2 : PLift (cut 138 10 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_10_3 : PLift (cut 138 10 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_10_4 : PLift (rest 138 10 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_10 : Rows 138 10 11 := single (bind c_138_10_0.down (bind c_138_10_1.down (bind c_138_10_2.down (bind c_138_10_3.down c_138_10_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_41_0 : PLift (cut 138 41 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_41_1 : PLift (cut 138 41 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_41_2 : PLift (cut 138 41 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_41_3 : PLift (cut 138 41 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_41_4 : PLift (rest 138 41 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_41 : Rows 138 41 42 := single (bind c_138_41_0.down (bind c_138_41_1.down (bind c_138_41_2.down (bind c_138_41_3.down c_138_41_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_1_0 : PLift (cut 139 1 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_1_1 : PLift (rest 139 1 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_1 : Rows 139 1 2 := single (bind c_139_1_0.down c_139_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_13_0 : PLift (cut 139 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_13_1 : PLift (cut 139 13 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_13_2 : PLift (rest 139 13 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_13 : Rows 139 13 14 := single (bind c_139_13_0.down (bind c_139_13_1.down c_139_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_16_0 : PLift (cut 139 16 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_16_1 : PLift (cut 139 16 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_16_2 : PLift (cut 139 16 11 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_16_3 : PLift (cut 139 16 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_16_4 : PLift (rest 139 16 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_16 : Rows 139 16 17 := single (bind c_139_16_0.down (bind c_139_16_1.down (bind c_139_16_2.down (bind c_139_16_3.down c_139_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_20_0 : PLift (cut 139 20 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_20_1 : PLift (rest 139 20 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_20 : Rows 139 20 21 := single (bind c_139_20_0.down c_139_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_40 : PLift (many 139 40 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_139_40 : Rows 139 40 41 := block c_139_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_43_0 : PLift (cut 140 43 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_43_1 : PLift (rest 140 43 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_43 : Rows 140 43 44 := single (bind c_140_43_0.down c_140_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_46_0 : PLift (cut 140 46 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_46_1 : PLift (rest 140 46 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_46 : Rows 140 46 47 := single (bind c_140_46_0.down c_140_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_2_0 : PLift (cut 141 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_2_1 : PLift (rest 141 2 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_141_2 : Rows 141 2 3 := single (bind c_141_2_0.down c_141_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_8 : PLift (many 141 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_141_8 : Rows 141 8 9 := block c_141_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_47 : PLift (many 141 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_141_47 : Rows 141 47 48 := block c_141_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_10_0 : PLift (cut 142 10 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_10_1 : PLift (rest 142 10 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_10 : Rows 142 10 11 := single (bind c_142_10_0.down c_142_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_14_0 : PLift (cut 142 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_14_1 : PLift (cut 142 14 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_14_2 : PLift (cut 142 14 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_14_3 : PLift (rest 142 14 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_14 : Rows 142 14 15 := single (bind c_142_14_0.down (bind c_142_14_1.down (bind c_142_14_2.down c_142_14_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_19_0 : PLift (cut 142 19 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_19_1 : PLift (cut 142 19 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_19_2 : PLift (rest 142 19 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_19 : Rows 142 19 20 := single (bind c_142_19_0.down (bind c_142_19_1.down c_142_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_22_0 : PLift (cut 142 22 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_22_1 : PLift (cut 142 22 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_22_2 : PLift (rest 142 22 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_22 : Rows 142 22 23 := single (bind c_142_22_0.down (bind c_142_22_1.down c_142_22_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_43_0 : PLift (cut 142 43 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_43_1 : PLift (rest 142 43 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_43 : Rows 142 43 44 := single (bind c_142_43_0.down c_142_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_145_4 : PLift (many 145 4 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_145_4 : Rows 145 4 6 := block c_145_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_145_15_0 : PLift (cut 145 15 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_145_15_1 : PLift (rest 145 15 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_145_15 : Rows 145 15 16 := single (bind c_145_15_0.down c_145_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_146_14 : PLift (many 146 14 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_146_14 : Rows 146 14 16 := block c_146_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_0 : PLift (many 148 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_0 : Rows 148 0 1 := block c_148_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_8 : PLift (many 149 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_149_8 : Rows 149 8 9 := block c_149_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_4_0 : PLift (cut 150 4 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_4_1 : PLift (cut 150 4 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_4_2 : PLift (cut 150 4 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_4_3 : PLift (rest 150 4 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_150_4 : Rows 150 4 5 := single (bind c_150_4_0.down (bind c_150_4_1.down (bind c_150_4_2.down c_150_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_151_19 : PLift (many 151 19 22 = true) := ⟨batched (by decide +kernel)⟩
theorem r_151_19 : Rows 151 19 41 := block c_151_19.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_154_20 : PLift (many 154 20 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_154_20 : Rows 154 20 22 := block c_154_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_155_2 : PLift (many 155 2 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_155_2 : Rows 155 2 4 := block c_155_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_155_20 : PLift (many 155 20 27 = true) := ⟨batched (by decide +kernel)⟩
theorem r_155_20 : Rows 155 20 47 := block c_155_20.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_22_0 : PLift (cut 157 22 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_22_1 : PLift (rest 157 22 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_157_22 : Rows 157 22 23 := single (bind c_157_22_0.down c_157_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_159_5_0 : PLift (cut 159 5 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_159_5_1 : PLift (rest 159 5 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_159_5 : Rows 159 5 6 := single (bind c_159_5_0.down c_159_5_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_159_18_0 : PLift (cut 159 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_159_18_1 : PLift (rest 159 18 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_159_18 : Rows 159 18 19 := single (bind c_159_18_0.down c_159_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_1_0 : PLift (cut 160 1 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_1_1 : PLift (cut 160 1 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_1_2 : PLift (rest 160 1 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_160_1 : Rows 160 1 2 := single (bind c_160_1_0.down (bind c_160_1_1.down c_160_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_7 : PLift (many 160 7 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_160_7 : Rows 160 7 11 := block c_160_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_161_0 : PLift (many 161 0 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_161_0 : Rows 161 0 36 := block c_161_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_3 : PLift (many 168 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_168_3 : Rows 168 3 4 := block c_168_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_4 : PLift (many 168 4 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_168_4 : Rows 168 4 6 := block c_168_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_11 : PLift (many 168 11 22 = true) := ⟨batched (by decide +kernel)⟩
theorem r_168_11 : Rows 168 11 33 := block c_168_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_169_0 : PLift (many 169 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_169_0 : Rows 169 0 2 := block c_169_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_169_6 : PLift (many 169 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_169_6 : Rows 169 6 8 := block c_169_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_169_12_0 : PLift (cut 169 12 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_169_12_1 : PLift (rest 169 12 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_169_12 : Rows 169 12 13 := single (bind c_169_12_0.down c_169_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_170_4 : PLift (many 170 4 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_170_4 : Rows 170 4 7 := block c_170_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_175_9 : PLift (many 175 9 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_175_9 : Rows 175 9 12 := block c_175_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_175_14 : PLift (many 175 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_175_14 : Rows 175 14 15 := block c_175_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_2_0 : PLift (cut 180 2 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_2_1 : PLift (cut 180 2 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_2_2 : PLift (rest 180 2 2 = true) := ⟨completed (by decide +kernel)⟩
theorem r_180_2 : Rows 180 2 3 := single (bind c_180_2_0.down (bind c_180_2_1.down c_180_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_8 : PLift (many 180 8 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_180_8 : Rows 180 8 10 := block c_180_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_8 : PLift (many 181 8 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_181_8 : Rows 181 8 11 := block c_181_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_18 : PLift (many 181 18 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_181_18 : Rows 181 18 20 := block c_181_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_22 : PLift (many 181 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_181_22 : Rows 181 22 23 := block c_181_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_183_4 : PLift (many 183 4 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_183_4 : Rows 183 4 6 := block c_183_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_4_0 : PLift (cut 184 4 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_4_1 : PLift (rest 184 4 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_4 : Rows 184 4 5 := single (bind c_184_4_0.down c_184_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_15 : PLift (many 184 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_184_15 : Rows 184 15 16 := block c_184_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_186_0 : PLift (many 186 0 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_186_0 : Rows 186 0 6 := block c_186_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_6 : PLift (many 188 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_188_6 : Rows 188 6 7 := block c_188_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_189_0 : PLift (many 189 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_189_0 : Rows 189 0 3 := block c_189_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_3 : PLift (many 192 3 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_192_3 : Rows 192 3 5 := block c_192_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_8 : PLift (many 192 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_192_8 : Rows 192 8 9 := block c_192_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_19_0 : PLift (cut 192 19 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_19_1 : PLift (cut 192 19 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_19_2 : PLift (rest 192 19 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_192_19 : Rows 192 19 20 := single (bind c_192_19_0.down (bind c_192_19_1.down c_192_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_20_0 : PLift (cut 192 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_20_1 : PLift (rest 192 20 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_192_20 : Rows 192 20 21 := single (bind c_192_20_0.down c_192_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_193_0 : PLift (many 193 0 22 = true) := ⟨batched (by decide +kernel)⟩
theorem r_193_0 : Rows 193 0 22 := block c_193_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_197_0 : PLift (many 197 0 10 = true) := ⟨batched (by decide +kernel)⟩
theorem r_197_0 : Rows 197 0 10 := block c_197_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_207_0 : PLift (many 207 0 6 = true) := ⟨batched (by decide +kernel)⟩
theorem r_207_0 : Rows 207 0 6 := block c_207_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_216_0 : PLift (many 216 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_216_0 : Rows 216 0 2 := block c_216_0.down

end KThree.SupportBatch3
