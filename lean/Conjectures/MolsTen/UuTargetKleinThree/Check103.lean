import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_41_0 : PLift (cut 119 41 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_41_1 : PLift (rest 119 41 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_41 : Rows 119 41 42 := single (bind c_119_41_0.down c_119_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_58_0 : PLift (cut 119 58 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_58_1 : PLift (cut 119 58 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_58_2 : PLift (rest 119 58 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_58 : Rows 119 58 59 := single (bind c_119_58_0.down (bind c_119_58_1.down c_119_58_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_32 : PLift (many 120 32 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_120_32 : Rows 120 32 34 := block c_120_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_24_0 : PLift (cut 121 24 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_24_1 : PLift (cut 121 24 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_24_2 : PLift (rest 121 24 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_24 : Rows 121 24 25 := single (bind c_121_24_0.down (bind c_121_24_1.down c_121_24_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_28 : PLift (many 121 28 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_121_28 : Rows 121 28 29 := block c_121_28.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_11_0 : PLift (cut 122 11 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_11_1 : PLift (cut 122 11 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_11_2 : PLift (cut 122 11 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_11_3 : PLift (rest 122 11 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_11 : Rows 122 11 12 := single (bind c_122_11_0.down (bind c_122_11_1.down (bind c_122_11_2.down c_122_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_13 : PLift (many 122 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_13 : Rows 122 13 14 := block c_122_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_25 : PLift (many 122 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_25 : Rows 122 25 26 := block c_122_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_38_0 : PLift (cut 122 38 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_38_1 : PLift (rest 122 38 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_38 : Rows 122 38 39 := single (bind c_122_38_0.down c_122_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_12_0 : PLift (cut 123 12 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_12_1 : PLift (cut 123 12 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_12_2 : PLift (cut 123 12 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_12_3 : PLift (rest 123 12 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_12 : Rows 123 12 13 := single (bind c_123_12_0.down (bind c_123_12_1.down (bind c_123_12_2.down c_123_12_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_0 : PLift (cut 123 14 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_1 : PLift (cut 123 14 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_2 : PLift (cut 123 14 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_3 : PLift (cut 123 14 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_4 : PLift (cut 123 14 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_14_5 : PLift (rest 123 14 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_14 : Rows 123 14 15 := single (bind c_123_14_0.down (bind c_123_14_1.down (bind c_123_14_2.down (bind c_123_14_3.down (bind c_123_14_4.down c_123_14_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_38_0 : PLift (cut 123 38 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_38_1 : PLift (rest 123 38 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_38 : Rows 123 38 39 := single (bind c_123_38_0.down c_123_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_43_0 : PLift (cut 123 43 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_43_1 : PLift (cut 123 43 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_43_2 : PLift (rest 123 43 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_43 : Rows 123 43 44 := single (bind c_123_43_0.down (bind c_123_43_1.down c_123_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_49_0 : PLift (cut 123 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_49_1 : PLift (cut 123 49 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_49_2 : PLift (cut 123 49 6 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_49_3 : PLift (rest 123 49 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_49 : Rows 123 49 50 := single (bind c_123_49_0.down (bind c_123_49_1.down (bind c_123_49_2.down c_123_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_6 : PLift (many 124 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_124_6 : Rows 124 6 8 := block c_124_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_13_0 : PLift (cut 124 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_13_1 : PLift (rest 124 13 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_124_13 : Rows 124 13 14 := single (bind c_124_13_0.down c_124_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_32 : PLift (many 124 32 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_124_32 : Rows 124 32 33 := block c_124_32.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_9_0 : PLift (cut 125 9 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_9_1 : PLift (cut 125 9 9 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_9_2 : PLift (rest 125 9 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_9 : Rows 125 9 10 := single (bind c_125_9_0.down (bind c_125_9_1.down c_125_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_14_0 : PLift (cut 125 14 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_14_1 : PLift (rest 125 14 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_14 : Rows 125 14 15 := single (bind c_125_14_0.down c_125_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_16_0 : PLift (cut 125 16 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_16_1 : PLift (cut 125 16 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_16_2 : PLift (cut 125 16 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_16_3 : PLift (rest 125 16 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_16 : Rows 125 16 17 := single (bind c_125_16_0.down (bind c_125_16_1.down (bind c_125_16_2.down c_125_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_25_0 : PLift (cut 125 25 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_25_1 : PLift (cut 125 25 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_25_2 : PLift (cut 125 25 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_25_3 : PLift (cut 125 25 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_25_4 : PLift (rest 125 25 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_25 : Rows 125 25 26 := single (bind c_125_25_0.down (bind c_125_25_1.down (bind c_125_25_2.down (bind c_125_25_3.down c_125_25_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_26 : PLift (many 125 26 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_125_26 : Rows 125 26 27 := block c_125_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_27_0 : PLift (cut 125 27 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_27_1 : PLift (rest 125 27 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_27 : Rows 125 27 28 := single (bind c_125_27_0.down c_125_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_30_0 : PLift (cut 125 30 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_30_1 : PLift (rest 125 30 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_30 : Rows 125 30 31 := single (bind c_125_30_0.down c_125_30_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_38_0 : PLift (cut 125 38 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_38_1 : PLift (rest 125 38 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_38 : Rows 125 38 39 := single (bind c_125_38_0.down c_125_38_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_46 : PLift (many 125 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_125_46 : Rows 125 46 47 := block c_125_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_51_0 : PLift (cut 125 51 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_51_1 : PLift (cut 125 51 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_51_2 : PLift (rest 125 51 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_51 : Rows 125 51 52 := single (bind c_125_51_0.down (bind c_125_51_1.down c_125_51_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_1_0 : PLift (cut 126 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_1_1 : PLift (rest 126 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_126_1 : Rows 126 1 2 := single (bind c_126_1_0.down c_126_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_37 : PLift (many 126 37 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_126_37 : Rows 126 37 38 := block c_126_37.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_50 : PLift (many 126 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_126_50 : Rows 126 50 51 := block c_126_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_16_0 : PLift (cut 127 16 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_16_1 : PLift (cut 127 16 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_16_2 : PLift (cut 127 16 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_16_3 : PLift (cut 127 16 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_16_4 : PLift (rest 127 16 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_16 : Rows 127 16 17 := single (bind c_127_16_0.down (bind c_127_16_1.down (bind c_127_16_2.down (bind c_127_16_3.down c_127_16_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_35 : PLift (many 127 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_127_35 : Rows 127 35 36 := block c_127_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_41_0 : PLift (cut 127 41 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_41_1 : PLift (rest 127 41 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_41 : Rows 127 41 42 := single (bind c_127_41_0.down c_127_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_51_0 : PLift (cut 127 51 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_51_1 : PLift (cut 127 51 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_51_2 : PLift (cut 127 51 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_51_3 : PLift (cut 127 51 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_51_4 : PLift (rest 127 51 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_51 : Rows 127 51 52 := single (bind c_127_51_0.down (bind c_127_51_1.down (bind c_127_51_2.down (bind c_127_51_3.down c_127_51_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_1 : PLift (many 128 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_1 : Rows 128 1 2 := block c_128_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_4_0 : PLift (cut 128 4 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_4_1 : PLift (rest 128 4 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_4 : Rows 128 4 5 := single (bind c_128_4_0.down c_128_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_5 : PLift (many 128 5 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_5 : Rows 128 5 7 := block c_128_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_18_0 : PLift (cut 128 18 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_18_1 : PLift (rest 128 18 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_18 : Rows 128 18 19 := single (bind c_128_18_0.down c_128_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_19_0 : PLift (cut 128 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_19_1 : PLift (rest 128 19 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_19 : Rows 128 19 20 := single (bind c_128_19_0.down c_128_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_30 : PLift (many 128 30 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_30 : Rows 128 30 32 := block c_128_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_38 : PLift (many 128 38 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_38 : Rows 128 38 39 := block c_128_38.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_41_0 : PLift (cut 128 41 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_41_1 : PLift (rest 128 41 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_41 : Rows 128 41 42 := single (bind c_128_41_0.down c_128_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_44 : PLift (many 128 44 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_128_44 : Rows 128 44 45 := block c_128_44.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_7 : PLift (many 129 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_129_7 : Rows 129 7 8 := block c_129_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_13_0 : PLift (cut 129 13 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_13_1 : PLift (rest 129 13 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_129_13 : Rows 129 13 14 := single (bind c_129_13_0.down c_129_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_18 : PLift (many 129 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_129_18 : Rows 129 18 19 := block c_129_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_45 : PLift (many 129 45 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_129_45 : Rows 129 45 46 := block c_129_45.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_6_0 : PLift (cut 130 6 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_6_1 : PLift (rest 130 6 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_6 : Rows 130 6 7 := single (bind c_130_6_0.down c_130_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_8_0 : PLift (cut 130 8 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_8_1 : PLift (cut 130 8 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_8_2 : PLift (cut 130 8 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_8_3 : PLift (rest 130 8 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_8 : Rows 130 8 9 := single (bind c_130_8_0.down (bind c_130_8_1.down (bind c_130_8_2.down c_130_8_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_0 : PLift (cut 130 14 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_1 : PLift (cut 130 14 3 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_2 : PLift (cut 130 14 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_3 : PLift (cut 130 14 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_4 : PLift (cut 130 14 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_14_5 : PLift (rest 130 14 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_14 : Rows 130 14 15 := single (bind c_130_14_0.down (bind c_130_14_1.down (bind c_130_14_2.down (bind c_130_14_3.down (bind c_130_14_4.down c_130_14_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_20_0 : PLift (cut 130 20 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_20_1 : PLift (cut 130 20 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_20_2 : PLift (cut 130 20 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_20_3 : PLift (rest 130 20 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_20 : Rows 130 20 21 := single (bind c_130_20_0.down (bind c_130_20_1.down (bind c_130_20_2.down c_130_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_17_0 : PLift (cut 131 17 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_17_1 : PLift (cut 131 17 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_17_2 : PLift (rest 131 17 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_131_17 : Rows 131 17 18 := single (bind c_131_17_0.down (bind c_131_17_1.down c_131_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_42 : PLift (many 131 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_131_42 : Rows 131 42 43 := block c_131_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_43 : PLift (many 131 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_131_43 : Rows 131 43 44 := block c_131_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_44_0 : PLift (cut 131 44 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_44_1 : PLift (rest 131 44 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_131_44 : Rows 131 44 45 := single (bind c_131_44_0.down c_131_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_23_0 : PLift (cut 132 23 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_23_1 : PLift (cut 132 23 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_23_2 : PLift (cut 132 23 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_23_3 : PLift (cut 132 23 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_23_4 : PLift (rest 132 23 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_132_23 : Rows 132 23 24 := single (bind c_132_23_0.down (bind c_132_23_1.down (bind c_132_23_2.down (bind c_132_23_3.down c_132_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_55 : PLift (many 132 55 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_132_55 : Rows 132 55 58 := block c_132_55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_0 : PLift (cut 133 7 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_1 : PLift (cut 133 7 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_2 : PLift (cut 133 7 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_3 : PLift (cut 133 7 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_4 : PLift (cut 133 7 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_7_5 : PLift (rest 133 7 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_7 : Rows 133 7 8 := single (bind c_133_7_0.down (bind c_133_7_1.down (bind c_133_7_2.down (bind c_133_7_3.down (bind c_133_7_4.down c_133_7_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_29_0 : PLift (cut 133 29 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_29_1 : PLift (cut 133 29 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_29_2 : PLift (cut 133 29 6 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_29_3 : PLift (rest 133 29 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_29 : Rows 133 29 30 := single (bind c_133_29_0.down (bind c_133_29_1.down (bind c_133_29_2.down c_133_29_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_39 : PLift (many 133 39 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_133_39 : Rows 133 39 42 := block c_133_39.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_1_0 : PLift (cut 134 1 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_1_1 : PLift (rest 134 1 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_134_1 : Rows 134 1 2 := single (bind c_134_1_0.down c_134_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_25 : PLift (many 134 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_134_25 : Rows 134 25 26 := block c_134_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_11_0 : PLift (cut 136 11 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_11_1 : PLift (rest 136 11 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_136_11 : Rows 136 11 12 := single (bind c_136_11_0.down c_136_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_136_15 : PLift (many 136 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_136_15 : Rows 136 15 16 := block c_136_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_1_0 : PLift (cut 137 1 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_1_1 : PLift (cut 137 1 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_1_2 : PLift (rest 137 1 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_1 : Rows 137 1 2 := single (bind c_137_1_0.down (bind c_137_1_1.down c_137_1_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_0 : PLift (cut 137 3 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_1 : PLift (cut 137 3 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_2 : PLift (cut 137 3 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_3 : PLift (cut 137 3 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_4 : PLift (cut 137 3 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_5 : PLift (cut 137 3 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_3_6 : PLift (rest 137 3 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_3 : Rows 137 3 4 := single (bind c_137_3_0.down (bind c_137_3_1.down (bind c_137_3_2.down (bind c_137_3_3.down (bind c_137_3_4.down (bind c_137_3_5.down c_137_3_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_29_0 : PLift (cut 137 29 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_29_1 : PLift (cut 137 29 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_29_2 : PLift (rest 137 29 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_137_29 : Rows 137 29 30 := single (bind c_137_29_0.down (bind c_137_29_1.down c_137_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_2_0 : PLift (cut 138 2 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_2_1 : PLift (rest 138 2 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_2 : Rows 138 2 3 := single (bind c_138_2_0.down c_138_2_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_0 : PLift (cut 138 9 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_1 : PLift (cut 138 9 1 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_2 : PLift (cut 138 9 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_3 : PLift (cut 138 9 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_4 : PLift (cut 138 9 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_5 : PLift (cut 138 9 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_9_6 : PLift (rest 138 9 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_9 : Rows 138 9 10 := single (bind c_138_9_0.down (bind c_138_9_1.down (bind c_138_9_2.down (bind c_138_9_3.down (bind c_138_9_4.down (bind c_138_9_5.down c_138_9_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_19_0 : PLift (cut 138 19 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_19_1 : PLift (cut 138 19 5 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_19_2 : PLift (rest 138 19 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_19 : Rows 138 19 20 := single (bind c_138_19_0.down (bind c_138_19_1.down c_138_19_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_45_0 : PLift (cut 138 45 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_45_1 : PLift (rest 138 45 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_45 : Rows 138 45 46 := single (bind c_138_45_0.down c_138_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_46 : PLift (many 138 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_138_46 : Rows 138 46 47 := block c_138_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_15_0 : PLift (cut 139 15 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_15_1 : PLift (cut 139 15 15 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_15_2 : PLift (rest 139 15 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_15 : Rows 139 15 16 := single (bind c_139_15_0.down (bind c_139_15_1.down c_139_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_19_0 : PLift (cut 139 19 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_19_1 : PLift (cut 139 19 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_19_2 : PLift (cut 139 19 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_19_3 : PLift (cut 139 19 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_19_4 : PLift (rest 139 19 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_19 : Rows 139 19 20 := single (bind c_139_19_0.down (bind c_139_19_1.down (bind c_139_19_2.down (bind c_139_19_3.down c_139_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_3_0 : PLift (cut 140 3 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_3_1 : PLift (cut 140 3 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_3_2 : PLift (cut 140 3 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_3_3 : PLift (rest 140 3 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_3 : Rows 140 3 4 := single (bind c_140_3_0.down (bind c_140_3_1.down (bind c_140_3_2.down c_140_3_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_5_0 : PLift (cut 140 5 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_5_1 : PLift (cut 140 5 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_5_2 : PLift (rest 140 5 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_5 : Rows 140 5 6 := single (bind c_140_5_0.down (bind c_140_5_1.down c_140_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_13_0 : PLift (cut 140 13 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_13_1 : PLift (rest 140 13 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_13 : Rows 140 13 14 := single (bind c_140_13_0.down c_140_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_30 : PLift (many 140 30 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_140_30 : Rows 140 30 31 := block c_140_30.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_14_0 : PLift (cut 141 14 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_14_1 : PLift (rest 141 14 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_141_14 : Rows 141 14 15 := single (bind c_141_14_0.down c_141_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_25 : PLift (many 141 25 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_141_25 : Rows 141 25 27 := block c_141_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_33 : PLift (many 141 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_141_33 : Rows 141 33 34 := block c_141_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_16_0 : PLift (cut 142 16 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_16_1 : PLift (cut 142 16 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_16_2 : PLift (rest 142 16 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_16 : Rows 142 16 17 := single (bind c_142_16_0.down (bind c_142_16_1.down c_142_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_27_0 : PLift (cut 142 27 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_27_1 : PLift (rest 142 27 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_27 : Rows 142 27 28 := single (bind c_142_27_0.down c_142_27_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_34_0 : PLift (cut 142 34 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_34_1 : PLift (rest 142 34 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_34 : Rows 142 34 35 := single (bind c_142_34_0.down c_142_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_35 : PLift (many 142 35 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_142_35 : Rows 142 35 36 := block c_142_35.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_47 : PLift (many 142 47 26 = true) := ⟨batched (by decide +kernel)⟩
theorem r_142_47 : Rows 142 47 73 := block c_142_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_146_9 : PLift (many 146 9 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_146_9 : Rows 146 9 13 := block c_146_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_147_4 : PLift (many 147 4 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_147_4 : Rows 147 4 6 := block c_147_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_2 : PLift (many 148 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_2 : Rows 148 2 3 := block c_148_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_4 : PLift (many 148 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_4 : Rows 148 4 5 := block c_148_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_12 : PLift (many 149 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_149_12 : Rows 149 12 13 := block c_149_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_15 : PLift (many 149 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_149_15 : Rows 149 15 16 := block c_149_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_7 : PLift (many 150 7 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_150_7 : Rows 150 7 10 := block c_150_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_10_0 : PLift (cut 150 10 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_10_1 : PLift (rest 150 10 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_150_10 : Rows 150 10 11 := single (bind c_150_10_0.down c_150_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_18_0 : PLift (cut 150 18 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_18_1 : PLift (rest 150 18 1 = true) := ⟨completed (by decide +kernel)⟩
theorem r_150_18 : Rows 150 18 19 := single (bind c_150_18_0.down c_150_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_153_5 : PLift (many 153 5 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_153_5 : Rows 153 5 7 := block c_153_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_154_13 : PLift (many 154 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_154_13 : Rows 154 13 14 := block c_154_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_155_12 : PLift (many 155 12 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_155_12 : Rows 155 12 15 := block c_155_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_156_20_0 : PLift (cut 156 20 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_156_20_1 : PLift (rest 156 20 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_156_20 : Rows 156 20 21 := single (bind c_156_20_0.down c_156_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_156_21 : PLift (many 156 21 20 = true) := ⟨batched (by decide +kernel)⟩
theorem r_156_21 : Rows 156 21 41 := block c_156_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_158_15 : PLift (many 158 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_158_15 : Rows 158 15 16 := block c_158_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_158_19_0 : PLift (cut 158 19 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_158_19_1 : PLift (rest 158 19 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_158_19 : Rows 158 19 20 := single (bind c_158_19_0.down c_158_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_16_0 : PLift (cut 160 16 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_16_1 : PLift (rest 160 16 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_160_16 : Rows 160 16 17 := single (bind c_160_16_0.down c_160_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_20_0 : PLift (cut 160 20 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_20_1 : PLift (cut 160 20 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_160_20_2 : PLift (rest 160 20 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_160_20 : Rows 160 20 21 := single (bind c_160_20_0.down (bind c_160_20_1.down c_160_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_167_3 : PLift (many 167 3 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_167_3 : Rows 167 3 7 := block c_167_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_6_0 : PLift (cut 168 6 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_6_1 : PLift (rest 168 6 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_168_6 : Rows 168 6 7 := single (bind c_168_6_0.down c_168_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_177_0 : PLift (many 177 0 7 = true) := ⟨batched (by decide +kernel)⟩
theorem r_177_0 : Rows 177 0 7 := block c_177_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_178_9 : PLift (many 178 9 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_178_9 : Rows 178 9 11 := block c_178_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_178_12 : PLift (many 178 12 19 = true) := ⟨batched (by decide +kernel)⟩
theorem r_178_12 : Rows 178 12 31 := block c_178_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_179_24 : PLift (many 179 24 28 = true) := ⟨batched (by decide +kernel)⟩
theorem r_179_24 : Rows 179 24 52 := block c_179_24.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_12 : PLift (many 181 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_181_12 : Rows 181 12 13 := block c_181_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_21_0 : PLift (cut 181 21 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_21_1 : PLift (cut 181 21 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_21_2 : PLift (cut 181 21 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_181_21_3 : PLift (rest 181 21 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_181_21 : Rows 181 21 22 := single (bind c_181_21_0.down (bind c_181_21_1.down (bind c_181_21_2.down c_181_21_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_182_15 : PLift (many 182 15 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_182_15 : Rows 182 15 19 := block c_182_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_182_21 : PLift (many 182 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_182_21 : Rows 182 21 22 := block c_182_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_183_9 : PLift (many 183 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_183_9 : Rows 183 9 10 := block c_183_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_13_0 : PLift (cut 184 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_13_1 : PLift (rest 184 13 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_13 : Rows 184 13 14 := single (bind c_184_13_0.down c_184_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_23_0 : PLift (cut 184 23 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_23_1 : PLift (rest 184 23 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_23 : Rows 184 23 24 := single (bind c_184_23_0.down c_184_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_21_0 : PLift (cut 188 21 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_21_1 : PLift (cut 188 21 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_21_2 : PLift (rest 188 21 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_188_21 : Rows 188 21 22 := single (bind c_188_21_0.down (bind c_188_21_1.down c_188_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_7 : PLift (many 192 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_192_7 : Rows 192 7 8 := block c_192_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_10 : PLift (many 192 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_192_10 : Rows 192 10 11 := block c_192_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_14 : PLift (many 192 14 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_192_14 : Rows 192 14 18 := block c_192_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_208_0 : PLift (many 208 0 11 = true) := ⟨batched (by decide +kernel)⟩
theorem r_208_0 : Rows 208 0 11 := block c_208_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_220_0 : PLift (many 220 0 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_220_0 : Rows 220 0 8 := block c_220_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_221_0 : PLift (many 221 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_221_0 : Rows 221 0 1 := block c_221_0.down

end KThree.SupportBatch3
