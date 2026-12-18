import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_15 : PLift (many 119 15 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_119_15 : Rows 119 15 16 := block c_119_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_21_0 : PLift (cut 119 21 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_21_1 : PLift (cut 119 21 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_21_2 : PLift (rest 119 21 20 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_21 : Rows 119 21 22 := single (bind c_119_21_0.down (bind c_119_21_1.down c_119_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_32_0 : PLift (cut 119 32 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_32_1 : PLift (cut 119 32 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_119_32_2 : PLift (rest 119 32 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_119_32 : Rows 119 32 33 := single (bind c_119_32_0.down (bind c_119_32_1.down c_119_32_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_0 : PLift (many 120 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_120_0 : Rows 120 0 1 := block c_120_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_6_0 : PLift (cut 120 6 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_6_1 : PLift (cut 120 6 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_6_2 : PLift (cut 120 6 13 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_6_3 : PLift (rest 120 6 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_120_6 : Rows 120 6 7 := single (bind c_120_6_0.down (bind c_120_6_1.down (bind c_120_6_2.down c_120_6_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_15 : PLift (many 120 15 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_120_15 : Rows 120 15 17 := block c_120_15.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_18_0 : PLift (cut 120 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_18_1 : PLift (rest 120 18 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_120_18 : Rows 120 18 19 := single (bind c_120_18_0.down c_120_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_23_0 : PLift (cut 120 23 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_23_1 : PLift (cut 120 23 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_23_2 : PLift (cut 120 23 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_23_3 : PLift (cut 120 23 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_120_23_4 : PLift (rest 120 23 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_120_23 : Rows 120 23 24 := single (bind c_120_23_0.down (bind c_120_23_1.down (bind c_120_23_2.down (bind c_120_23_3.down c_120_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_5 : PLift (many 121 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_121_5 : Rows 121 5 6 := block c_121_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_8_0 : PLift (cut 121 8 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_8_1 : PLift (cut 121 8 7 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_8_2 : PLift (rest 121 8 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_8 : Rows 121 8 9 := single (bind c_121_8_0.down (bind c_121_8_1.down c_121_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_0 : PLift (cut 121 19 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_1 : PLift (cut 121 19 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_2 : PLift (cut 121 19 23 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_3 : PLift (cut 121 19 25 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_4 : PLift (cut 121 19 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_19_5 : PLift (rest 121 19 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_19 : Rows 121 19 20 := single (bind c_121_19_0.down (bind c_121_19_1.down (bind c_121_19_2.down (bind c_121_19_3.down (bind c_121_19_4.down c_121_19_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_20_0 : PLift (cut 121 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_20_1 : PLift (cut 121 20 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_20_2 : PLift (rest 121 20 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_20 : Rows 121 20 21 := single (bind c_121_20_0.down (bind c_121_20_1.down c_121_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_22_0 : PLift (cut 121 22 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_22_1 : PLift (rest 121 22 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_22 : Rows 121 22 23 := single (bind c_121_22_0.down c_121_22_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_23_0 : PLift (cut 121 23 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_23_1 : PLift (cut 121 23 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_23_2 : PLift (cut 121 23 3 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_23_3 : PLift (cut 121 23 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_23_4 : PLift (rest 121 23 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_23 : Rows 121 23 24 := single (bind c_121_23_0.down (bind c_121_23_1.down (bind c_121_23_2.down (bind c_121_23_3.down c_121_23_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_40_0 : PLift (cut 121 40 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_121_40_1 : PLift (rest 121 40 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_121_40 : Rows 121 40 41 := single (bind c_121_40_0.down c_121_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_0_0 : PLift (cut 122 0 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_0_1 : PLift (rest 122 0 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_0 : Rows 122 0 1 := single (bind c_122_0_0.down c_122_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_23 : PLift (many 122 23 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_23 : Rows 122 23 24 := block c_122_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_33 : PLift (many 122 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_33 : Rows 122 33 34 := block c_122_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_36 : PLift (many 122 36 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_122_36 : Rows 122 36 38 := block c_122_36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_49_0 : PLift (cut 122 49 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_49_1 : PLift (cut 122 49 7 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_122_49_2 : PLift (rest 122 49 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_122_49 : Rows 122 49 50 := single (bind c_122_49_0.down (bind c_122_49_1.down c_122_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_13_0 : PLift (cut 123 13 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_13_1 : PLift (cut 123 13 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_13_2 : PLift (rest 123 13 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_13 : Rows 123 13 14 := single (bind c_123_13_0.down (bind c_123_13_1.down c_123_13_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_24_0 : PLift (cut 123 24 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_24_1 : PLift (cut 123 24 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_24_2 : PLift (cut 123 24 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_24_3 : PLift (rest 123 24 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_24 : Rows 123 24 25 := single (bind c_123_24_0.down (bind c_123_24_1.down (bind c_123_24_2.down c_123_24_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_42_0 : PLift (cut 123 42 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_42_1 : PLift (rest 123 42 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_42 : Rows 123 42 43 := single (bind c_123_42_0.down c_123_42_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_45_0 : PLift (cut 123 45 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_123_45_1 : PLift (rest 123 45 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_123_45 : Rows 123 45 46 := single (bind c_123_45_0.down c_123_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_44_0 : PLift (cut 124 44 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_124_44_1 : PLift (rest 124 44 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_124_44 : Rows 124 44 45 := single (bind c_124_44_0.down c_124_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_7_0 : PLift (cut 125 7 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_7_1 : PLift (cut 125 7 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_7_2 : PLift (rest 125 7 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_7 : Rows 125 7 8 := single (bind c_125_7_0.down (bind c_125_7_1.down c_125_7_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_13_0 : PLift (cut 125 13 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_13_1 : PLift (rest 125 13 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_13 : Rows 125 13 14 := single (bind c_125_13_0.down c_125_13_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_15_0 : PLift (cut 125 15 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_15_1 : PLift (cut 125 15 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_15_2 : PLift (rest 125 15 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_15 : Rows 125 15 16 := single (bind c_125_15_0.down (bind c_125_15_1.down c_125_15_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_20_0 : PLift (cut 125 20 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_20_1 : PLift (cut 125 20 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_20_2 : PLift (cut 125 20 14 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_20_3 : PLift (rest 125 20 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_20 : Rows 125 20 21 := single (bind c_125_20_0.down (bind c_125_20_1.down (bind c_125_20_2.down c_125_20_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_21_0 : PLift (cut 125 21 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_21_1 : PLift (rest 125 21 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_21 : Rows 125 21 22 := single (bind c_125_21_0.down c_125_21_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_43 : PLift (many 125 43 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_125_43 : Rows 125 43 45 := block c_125_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_47_0 : PLift (cut 125 47 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_47_1 : PLift (rest 125 47 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_125_47 : Rows 125 47 48 := single (bind c_125_47_0.down c_125_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_125_49 : PLift (many 125 49 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_125_49 : Rows 125 49 50 := block c_125_49.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_0 : PLift (cut 126 6 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_1 : PLift (cut 126 6 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_2 : PLift (cut 126 6 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_3 : PLift (cut 126 6 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_4 : PLift (cut 126 6 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_5 : PLift (cut 126 6 11 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_6_6 : PLift (rest 126 6 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_126_6 : Rows 126 6 7 := single (bind c_126_6_0.down (bind c_126_6_1.down (bind c_126_6_2.down (bind c_126_6_3.down (bind c_126_6_4.down (bind c_126_6_5.down c_126_6_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_48_0 : PLift (cut 126 48 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_48_1 : PLift (cut 126 48 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_48_2 : PLift (rest 126 48 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_126_48 : Rows 126 48 49 := single (bind c_126_48_0.down (bind c_126_48_1.down c_126_48_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_52_0 : PLift (cut 126 52 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_126_52_1 : PLift (rest 126 52 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_126_52 : Rows 126 52 53 := single (bind c_126_52_0.down c_126_52_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_4_0 : PLift (cut 127 4 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_4_1 : PLift (rest 127 4 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_4 : Rows 127 4 5 := single (bind c_127_4_0.down c_127_4_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_37_0 : PLift (cut 127 37 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_127_37_1 : PLift (rest 127 37 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_127_37 : Rows 127 37 38 := single (bind c_127_37_0.down c_127_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_0_0 : PLift (cut 128 0 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_0_1 : PLift (cut 128 0 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_0_2 : PLift (rest 128 0 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_0 : Rows 128 0 1 := single (bind c_128_0_0.down (bind c_128_0_1.down c_128_0_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_37_0 : PLift (cut 128 37 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_37_1 : PLift (rest 128 37 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_37 : Rows 128 37 38 := single (bind c_128_37_0.down c_128_37_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_47_0 : PLift (cut 128 47 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_128_47_1 : PLift (rest 128 47 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_128_47 : Rows 128 47 48 := single (bind c_128_47_0.down c_128_47_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_4_0 : PLift (cut 129 4 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_4_1 : PLift (cut 129 4 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_4_2 : PLift (cut 129 4 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_4_3 : PLift (cut 129 4 4 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_4_4 : PLift (rest 129 4 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_129_4 : Rows 129 4 5 := single (bind c_129_4_0.down (bind c_129_4_1.down (bind c_129_4_2.down (bind c_129_4_3.down c_129_4_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_129_40 : PLift (many 129 40 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_129_40 : Rows 129 40 42 := block c_129_40.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_1 : PLift (many 130 1 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_130_1 : Rows 130 1 2 := block c_130_1.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_10 : PLift (many 130 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_130_10 : Rows 130 10 11 := block c_130_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_31_0 : PLift (cut 130 31 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_31_1 : PLift (rest 130 31 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_31 : Rows 130 31 32 := single (bind c_130_31_0.down c_130_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_32_0 : PLift (cut 130 32 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_32_1 : PLift (cut 130 32 4 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_32_2 : PLift (cut 130 32 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_130_32_3 : PLift (rest 130 32 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_130_32 : Rows 130 32 33 := single (bind c_130_32_0.down (bind c_130_32_1.down (bind c_130_32_2.down c_130_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_7_0 : PLift (cut 131 7 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_7_1 : PLift (cut 131 7 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_7_2 : PLift (cut 131 7 2 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_7_3 : PLift (rest 131 7 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_131_7 : Rows 131 7 8 := single (bind c_131_7_0.down (bind c_131_7_1.down (bind c_131_7_2.down c_131_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_21_0 : PLift (cut 131 21 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_21_1 : PLift (cut 131 21 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_21_2 : PLift (cut 131 21 6 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_21_3 : PLift (cut 131 21 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_21_4 : PLift (rest 131 21 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_131_21 : Rows 131 21 22 := single (bind c_131_21_0.down (bind c_131_21_1.down (bind c_131_21_2.down (bind c_131_21_3.down c_131_21_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_26 : PLift (many 131 26 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_131_26 : Rows 131 26 28 := block c_131_26.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_131_33 : PLift (many 131 33 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_131_33 : Rows 131 33 34 := block c_131_33.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_8_0 : PLift (cut 132 8 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_8_1 : PLift (cut 132 8 6 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_8_2 : PLift (rest 132 8 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_132_8 : Rows 132 8 9 := single (bind c_132_8_0.down (bind c_132_8_1.down c_132_8_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_0 : PLift (cut 132 29 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_1 : PLift (cut 132 29 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_2 : PLift (cut 132 29 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_3 : PLift (cut 132 29 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_4 : PLift (cut 132 29 12 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_5 : PLift (cut 132 29 17 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_6 : PLift (cut 132 29 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_29_7 : PLift (rest 132 29 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_132_29 : Rows 132 29 30 := single (bind c_132_29_0.down (bind c_132_29_1.down (bind c_132_29_2.down (bind c_132_29_3.down (bind c_132_29_4.down (bind c_132_29_5.down (bind c_132_29_6.down c_132_29_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_132_60 : PLift (many 132 60 9 = true) := ⟨batched (by decide +kernel)⟩
theorem r_132_60 : Rows 132 60 69 := block c_132_60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_4_0 : PLift (cut 133 4 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_4_1 : PLift (cut 133 4 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_4_2 : PLift (cut 133 4 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_4_3 : PLift (rest 133 4 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_4 : Rows 133 4 5 := single (bind c_133_4_0.down (bind c_133_4_1.down (bind c_133_4_2.down c_133_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_0 : PLift (cut 133 5 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_1 : PLift (cut 133 5 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_2 : PLift (cut 133 5 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_3 : PLift (cut 133 5 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_4 : PLift (cut 133 5 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_5_5 : PLift (rest 133 5 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_5 : Rows 133 5 6 := single (bind c_133_5_0.down (bind c_133_5_1.down (bind c_133_5_2.down (bind c_133_5_3.down (bind c_133_5_4.down c_133_5_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_45_0 : PLift (cut 133 45 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_45_1 : PLift (rest 133 45 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_133_45 : Rows 133 45 46 := single (bind c_133_45_0.down c_133_45_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_133_46 : PLift (many 133 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_133_46 : Rows 133 46 47 := block c_133_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_10_0 : PLift (cut 134 10 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_10_1 : PLift (cut 134 10 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_10_2 : PLift (rest 134 10 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_134_10 : Rows 134 10 11 := single (bind c_134_10_0.down (bind c_134_10_1.down c_134_10_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_14_0 : PLift (cut 134 14 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_134_14_1 : PLift (rest 134 14 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_134_14 : Rows 134 14 15 := single (bind c_134_14_0.down c_134_14_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_7_0 : PLift (cut 135 7 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_7_1 : PLift (rest 135 7 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_135_7 : Rows 135 7 8 := single (bind c_135_7_0.down c_135_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_11 : PLift (many 135 11 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_135_11 : Rows 135 11 13 := block c_135_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_16_0 : PLift (cut 135 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_16_1 : PLift (cut 135 16 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_16_2 : PLift (cut 135 16 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_135_16_3 : PLift (rest 135 16 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_135_16 : Rows 135 16 17 := single (bind c_135_16_0.down (bind c_135_16_1.down (bind c_135_16_2.down c_135_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_13 : PLift (many 137 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_137_13 : Rows 137 13 14 := block c_137_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_137_27 : PLift (many 137 27 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_137_27 : Rows 137 27 28 := block c_137_27.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_4_0 : PLift (cut 138 4 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_4_1 : PLift (cut 138 4 3 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_4_2 : PLift (rest 138 4 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_4 : Rows 138 4 5 := single (bind c_138_4_0.down (bind c_138_4_1.down c_138_4_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_7_0 : PLift (cut 138 7 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_7_1 : PLift (cut 138 7 1 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_7_2 : PLift (cut 138 7 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_7_3 : PLift (rest 138 7 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_7 : Rows 138 7 8 := single (bind c_138_7_0.down (bind c_138_7_1.down (bind c_138_7_2.down c_138_7_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_11_0 : PLift (cut 138 11 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_11_1 : PLift (cut 138 11 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_11_2 : PLift (cut 138 11 5 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_11_3 : PLift (rest 138 11 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_138_11 : Rows 138 11 12 := single (bind c_138_11_0.down (bind c_138_11_1.down (bind c_138_11_2.down c_138_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_138_48 : PLift (many 138 48 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_138_48 : Rows 138 48 50 := block c_138_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_43_0 : PLift (cut 139 43 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_43_1 : PLift (rest 139 43 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_139_43 : Rows 139 43 44 := single (bind c_139_43_0.down c_139_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_139_46 : PLift (many 139 46 27 = true) := ⟨batched (by decide +kernel)⟩
theorem r_139_46 : Rows 139 46 73 := block c_139_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_2 : PLift (many 140 2 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_140_2 : Rows 140 2 3 := block c_140_2.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_11_0 : PLift (cut 140 11 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_11_1 : PLift (cut 140 11 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_11_2 : PLift (rest 140 11 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_11 : Rows 140 11 12 := single (bind c_140_11_0.down (bind c_140_11_1.down c_140_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_26_0 : PLift (cut 140 26 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_140_26_1 : PLift (rest 140 26 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_140_26 : Rows 140 26 27 := single (bind c_140_26_0.down c_140_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_12_0 : PLift (cut 141 12 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_12_1 : PLift (rest 141 12 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_141_12 : Rows 141 12 13 := single (bind c_141_12_0.down c_141_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_141_43 : PLift (many 141 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_141_43 : Rows 141 43 44 := block c_141_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_4_0 : PLift (cut 142 4 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_4_1 : PLift (cut 142 4 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_4_2 : PLift (cut 142 4 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_4_3 : PLift (rest 142 4 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_142_4 : Rows 142 4 5 := single (bind c_142_4_0.down (bind c_142_4_1.down (bind c_142_4_2.down c_142_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_9 : PLift (many 142 9 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_142_9 : Rows 142 9 10 := block c_142_9.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_142_29 : PLift (many 142 29 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_142_29 : Rows 142 29 31 := block c_142_29.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_7 : PLift (many 148 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_7 : Rows 148 7 8 := block c_148_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_8 : PLift (many 148 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_8 : Rows 148 8 9 := block c_148_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_13 : PLift (many 148 13 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_13 : Rows 148 13 14 := block c_148_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_148_14 : PLift (many 148 14 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_148_14 : Rows 148 14 15 := block c_148_14.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_5_0 : PLift (cut 149 5 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_5_1 : PLift (cut 149 5 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_5_2 : PLift (rest 149 5 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_149_5 : Rows 149 5 6 := single (bind c_149_5_0.down (bind c_149_5_1.down c_149_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_18_0 : PLift (cut 149 18 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_149_18_1 : PLift (rest 149 18 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_149_18 : Rows 149 18 19 := single (bind c_149_18_0.down c_149_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_6_0 : PLift (cut 150 6 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_150_6_1 : PLift (rest 150 6 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_150_6 : Rows 150 6 7 := single (bind c_150_6_0.down c_150_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_151_16 : PLift (many 151 16 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_151_16 : Rows 151 16 18 := block c_151_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_151_18 : PLift (many 151 18 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_151_18 : Rows 151 18 19 := block c_151_18.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_152_16 : PLift (many 152 16 27 = true) := ⟨batched (by decide +kernel)⟩
theorem r_152_16 : Rows 152 16 43 := block c_152_16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_153_7_0 : PLift (cut 153 7 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_153_7_1 : PLift (rest 153 7 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_153_7 : Rows 153 7 8 := single (bind c_153_7_0.down c_153_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_153_13 : PLift (many 153 13 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_153_13 : Rows 153 13 17 := block c_153_13.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_156_4 : PLift (many 156 4 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_156_4 : Rows 156 4 7 := block c_156_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_4 : PLift (many 157 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_157_4 : Rows 157 4 5 := block c_157_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_16_0 : PLift (cut 157 16 0 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_16_1 : PLift (cut 157 16 1 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_16_2 : PLift (cut 157 16 2 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_16_3 : PLift (rest 157 16 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_157_16 : Rows 157 16 17 := single (bind c_157_16_0.down (bind c_157_16_1.down (bind c_157_16_2.down c_157_16_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_157_23 : PLift (many 157 23 22 = true) := ⟨batched (by decide +kernel)⟩
theorem r_157_23 : Rows 157 23 45 := block c_157_23.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_158_18_0 : PLift (cut 158 18 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_158_18_1 : PLift (rest 158 18 3 = true) := ⟨completed (by decide +kernel)⟩
theorem r_158_18 : Rows 158 18 19 := single (bind c_158_18_0.down c_158_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_164_7 : PLift (many 164 7 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_164_7 : Rows 164 7 12 := block c_164_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_165_11 : PLift (many 165 11 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_165_11 : Rows 165 11 14 := block c_165_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_166_7 : PLift (many 166 7 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_166_7 : Rows 166 7 9 := block c_166_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_167_0 : PLift (many 167 0 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_167_0 : Rows 167 0 3 := block c_167_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_168_7 : PLift (many 168 7 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_168_7 : Rows 168 7 8 := block c_168_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_171_0 : PLift (many 171 0 9 = true) := ⟨batched (by decide +kernel)⟩
theorem r_171_0 : Rows 171 0 9 := block c_171_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_173_12 : PLift (many 173 12 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_173_12 : Rows 173 12 13 := block c_173_12.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_174_8 : PLift (many 174 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_174_8 : Rows 174 8 9 := block c_174_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_175_15_0 : PLift (cut 175 15 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_175_15_1 : PLift (rest 175 15 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_175_15 : Rows 175 15 16 := single (bind c_175_15_0.down c_175_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_176_0 : PLift (many 176 0 5 = true) := ⟨batched (by decide +kernel)⟩
theorem r_176_0 : Rows 176 0 5 := block c_176_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_176_5 : PLift (many 176 5 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_176_5 : Rows 176 5 7 := block c_176_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_179_17 : PLift (many 179 17 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_179_17 : Rows 179 17 21 := block c_179_17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_179_21 : PLift (many 179 21 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_179_21 : Rows 179 21 23 := block c_179_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_0 : PLift (many 180 0 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_180_0 : Rows 180 0 2 := block c_180_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_180_3 : PLift (many 180 3 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_180_3 : Rows 180 3 5 := block c_180_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_182_22 : PLift (many 182 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_182_22 : Rows 182 22 23 := block c_182_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_10 : PLift (many 184 10 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_184_10 : Rows 184 10 11 := block c_184_10.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_16_0 : PLift (cut 184 16 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_16_1 : PLift (rest 184 16 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_16 : Rows 184 16 17 := single (bind c_184_16_0.down c_184_16_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_18_0 : PLift (cut 184 18 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_18_1 : PLift (rest 184 18 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_18 : Rows 184 18 19 := single (bind c_184_18_0.down c_184_18_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_24_0 : PLift (cut 184 24 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_24_1 : PLift (rest 184 24 5 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_24 : Rows 184 24 25 := single (bind c_184_24_0.down c_184_24_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_25_0 : PLift (cut 184 25 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_184_25_1 : PLift (rest 184 25 4 = true) := ⟨completed (by decide +kernel)⟩
theorem r_184_25 : Rows 184 25 26 := single (bind c_184_25_0.down c_184_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_185_0 : PLift (many 185 0 10 = true) := ⟨batched (by decide +kernel)⟩
theorem r_185_0 : Rows 185 0 10 := block c_185_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_186_7 : PLift (many 186 7 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_186_7 : Rows 186 7 9 := block c_186_7.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_15_0 : PLift (cut 188 15 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_15_1 : PLift (rest 188 15 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_188_15 : Rows 188 15 16 := single (bind c_188_15_0.down c_188_15_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_188_22 : PLift (many 188 22 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_188_22 : Rows 188 22 23 := block c_188_22.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_189_4 : PLift (many 189 4 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_189_4 : Rows 189 4 5 := block c_189_4.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_12_0 : PLift (cut 192 12 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_192_12_1 : PLift (rest 192 12 2 = true) := ⟨completed (by decide +kernel)⟩
theorem r_192_12 : Rows 192 12 13 := single (bind c_192_12_0.down c_192_12_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_194_0 : PLift (many 194 0 8 = true) := ⟨batched (by decide +kernel)⟩
theorem r_194_0 : Rows 194 0 8 := block c_194_0.down

end KThree.SupportBatch3
