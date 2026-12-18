import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_11_0 : PLift (cut 34 11 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_11_1 : PLift (rest 34 11 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_11 : Rows 34 11 12 := single (bind c_34_11_0.down c_34_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_25 : PLift (many 34 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_25 : Rows 34 25 26 := block c_34_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_39_0 : PLift (cut 34 39 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_39_1 : PLift (cut 34 39 18 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_39_2 : PLift (cut 34 39 37 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_39_3 : PLift (rest 34 39 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_39 : Rows 34 39 40 := single (bind c_34_39_0.down (bind c_34_39_1.down (bind c_34_39_2.down c_34_39_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_85 : PLift (many 34 85 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_85 : Rows 34 85 87 := block c_34_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_108_0 : PLift (cut 34 108 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_108_1 : PLift (rest 34 108 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_108 : Rows 34 108 109 := single (bind c_34_108_0.down c_34_108_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_2_0 : PLift (cut 35 2 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_2_1 : PLift (cut 35 2 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_2_2 : PLift (cut 35 2 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_2_3 : PLift (rest 35 2 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_2 : Rows 35 2 3 := single (bind c_35_2_0.down (bind c_35_2_1.down (bind c_35_2_2.down c_35_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_5_0 : PLift (cut 35 5 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_5_1 : PLift (cut 35 5 6 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_5_2 : PLift (rest 35 5 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_5 : Rows 35 5 6 := single (bind c_35_5_0.down (bind c_35_5_1.down c_35_5_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_10_0 : PLift (cut 35 10 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_10_1 : PLift (rest 35 10 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_10 : Rows 35 10 11 := single (bind c_35_10_0.down c_35_10_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_0 : PLift (cut 35 24 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_1 : PLift (cut 35 24 4 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_2 : PLift (cut 35 24 11 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_3 : PLift (cut 35 24 19 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_4 : PLift (cut 35 24 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_24_5 : PLift (rest 35 24 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_24 : Rows 35 24 25 := single (bind c_35_24_0.down (bind c_35_24_1.down (bind c_35_24_2.down (bind c_35_24_3.down (bind c_35_24_4.down c_35_24_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_61_0 : PLift (cut 35 61 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_61_1 : PLift (cut 35 61 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_61_2 : PLift (rest 35 61 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_61 : Rows 35 61 62 := single (bind c_35_61_0.down (bind c_35_61_1.down c_35_61_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_63_0 : PLift (cut 35 63 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_63_1 : PLift (cut 35 63 12 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_63_2 : PLift (cut 35 63 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_63_3 : PLift (cut 35 63 27 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_63_4 : PLift (rest 35 63 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_63 : Rows 35 63 64 := single (bind c_35_63_0.down (bind c_35_63_1.down (bind c_35_63_2.down (bind c_35_63_3.down c_35_63_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_65_0 : PLift (cut 35 65 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_65_1 : PLift (rest 35 65 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_65 : Rows 35 65 66 := single (bind c_35_65_0.down c_35_65_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_104 : PLift (many 35 104 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_104 : Rows 35 104 105 := block c_35_104.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_0 : PLift (cut 36 39 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_1 : PLift (cut 36 39 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_2 : PLift (cut 36 39 9 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_3 : PLift (cut 36 39 18 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_4 : PLift (cut 36 39 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_5 : PLift (cut 36 39 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_39_6 : PLift (rest 36 39 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_39 : Rows 36 39 40 := single (bind c_36_39_0.down (bind c_36_39_1.down (bind c_36_39_2.down (bind c_36_39_3.down (bind c_36_39_4.down (bind c_36_39_5.down c_36_39_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_40_0 : PLift (cut 36 40 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_40_1 : PLift (cut 36 40 7 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_40_2 : PLift (rest 36 40 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_40 : Rows 36 40 41 := single (bind c_36_40_0.down (bind c_36_40_1.down c_36_40_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_42 : PLift (many 36 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_42 : Rows 36 42 43 := block c_36_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_63_0 : PLift (cut 36 63 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_63_1 : PLift (cut 36 63 12 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_63_2 : PLift (rest 36 63 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_63 : Rows 36 63 64 := single (bind c_36_63_0.down (bind c_36_63_1.down c_36_63_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_64_0 : PLift (cut 36 64 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_64_1 : PLift (cut 36 64 5 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_64_2 : PLift (cut 36 64 11 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_64_3 : PLift (rest 36 64 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_64 : Rows 36 64 65 := single (bind c_36_64_0.down (bind c_36_64_1.down (bind c_36_64_2.down c_36_64_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_4_0 : PLift (cut 37 4 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_4_1 : PLift (cut 37 4 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_4_2 : PLift (cut 37 4 11 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_4_3 : PLift (rest 37 4 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_4 : Rows 37 4 5 := single (bind c_37_4_0.down (bind c_37_4_1.down (bind c_37_4_2.down c_37_4_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_6 : PLift (many 37 6 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_6 : Rows 37 6 7 := block c_37_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_0 : PLift (cut 37 16 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_1 : PLift (cut 37 16 8 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_2 : PLift (cut 37 16 10 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_3 : PLift (cut 37 16 16 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_4 : PLift (cut 37 16 24 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_5 : PLift (cut 37 16 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_6 : PLift (cut 37 16 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_16_7 : PLift (rest 37 16 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_16 : Rows 37 16 17 := single (bind c_37_16_0.down (bind c_37_16_1.down (bind c_37_16_2.down (bind c_37_16_3.down (bind c_37_16_4.down (bind c_37_16_5.down (bind c_37_16_6.down c_37_16_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_30_0 : PLift (cut 37 30 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_30_1 : PLift (cut 37 30 6 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_30_2 : PLift (cut 37 30 15 32 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_30_3 : PLift (rest 37 30 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_30 : Rows 37 30 31 := single (bind c_37_30_0.down (bind c_37_30_1.down (bind c_37_30_2.down c_37_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_41_0 : PLift (cut 37 41 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_41_1 : PLift (cut 37 41 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_41_2 : PLift (cut 37 41 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_41_3 : PLift (cut 37 41 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_41_4 : PLift (rest 37 41 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_41 : Rows 37 41 42 := single (bind c_37_41_0.down (bind c_37_41_1.down (bind c_37_41_2.down (bind c_37_41_3.down c_37_41_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_44_0 : PLift (cut 37 44 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_44_1 : PLift (rest 37 44 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_44 : Rows 37 44 45 := single (bind c_37_44_0.down c_37_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_47 : PLift (many 37 47 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_47 : Rows 37 47 48 := block c_37_47.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_0 : PLift (cut 37 59 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_1 : PLift (cut 37 59 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_2 : PLift (cut 37 59 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_3 : PLift (cut 37 59 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_4 : PLift (cut 37 59 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_59_5 : PLift (rest 37 59 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_59 : Rows 37 59 60 := single (bind c_37_59_0.down (bind c_37_59_1.down (bind c_37_59_2.down (bind c_37_59_3.down (bind c_37_59_4.down c_37_59_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_0 : PLift (cut 37 75 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_1 : PLift (cut 37 75 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_2 : PLift (cut 37 75 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_3 : PLift (cut 37 75 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_4 : PLift (cut 37 75 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_5 : PLift (cut 37 75 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_6 : PLift (cut 37 75 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_7 : PLift (cut 37 75 15 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_8 : PLift (cut 37 75 16 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_9 : PLift (cut 37 75 17 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_10 : PLift (cut 37 75 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_11 : PLift (cut 37 75 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_12 : PLift (cut 37 75 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_75_13 : PLift (rest 37 75 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_75 : Rows 37 75 76 := single (bind c_37_75_0.down (bind c_37_75_1.down (bind c_37_75_2.down (bind c_37_75_3.down (bind c_37_75_4.down (bind c_37_75_5.down (bind c_37_75_6.down (bind c_37_75_7.down (bind c_37_75_8.down (bind c_37_75_9.down (bind c_37_75_10.down (bind c_37_75_11.down (bind c_37_75_12.down c_37_75_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_107_0 : PLift (cut 37 107 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_107_1 : PLift (rest 37 107 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_107 : Rows 37 107 108 := single (bind c_37_107_0.down c_37_107_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_111_0 : PLift (cut 37 111 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_111_1 : PLift (cut 37 111 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_111_2 : PLift (rest 37 111 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_111 : Rows 37 111 112 := single (bind c_37_111_0.down (bind c_37_111_1.down c_37_111_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_0 : PLift (cut 38 7 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_1 : PLift (cut 38 7 8 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_2 : PLift (cut 38 7 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_3 : PLift (cut 38 7 14 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_4 : PLift (cut 38 7 25 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_7_5 : PLift (rest 38 7 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_7 : Rows 38 7 8 := single (bind c_38_7_0.down (bind c_38_7_1.down (bind c_38_7_2.down (bind c_38_7_3.down (bind c_38_7_4.down c_38_7_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_42 : PLift (many 38 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_42 : Rows 38 42 43 := block c_38_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_0 : PLift (cut 38 48 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_1 : PLift (cut 38 48 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_2 : PLift (cut 38 48 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_3 : PLift (cut 38 48 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_4 : PLift (cut 38 48 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_5 : PLift (cut 38 48 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_6 : PLift (cut 38 48 13 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_7 : PLift (cut 38 48 14 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_8 : PLift (cut 38 48 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_48_9 : PLift (rest 38 48 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_48 : Rows 38 48 49 := single (bind c_38_48_0.down (bind c_38_48_1.down (bind c_38_48_2.down (bind c_38_48_3.down (bind c_38_48_4.down (bind c_38_48_5.down (bind c_38_48_6.down (bind c_38_48_7.down (bind c_38_48_8.down c_38_48_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_0 : PLift (cut 38 52 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_1 : PLift (cut 38 52 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_2 : PLift (cut 38 52 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_3 : PLift (cut 38 52 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_4 : PLift (cut 38 52 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_5 : PLift (cut 38 52 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_6 : PLift (cut 38 52 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_52_7 : PLift (rest 38 52 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_52 : Rows 38 52 53 := single (bind c_38_52_0.down (bind c_38_52_1.down (bind c_38_52_2.down (bind c_38_52_3.down (bind c_38_52_4.down (bind c_38_52_5.down (bind c_38_52_6.down c_38_52_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_0 : PLift (cut 38 64 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_1 : PLift (cut 38 64 9 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_2 : PLift (cut 38 64 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_3 : PLift (cut 38 64 12 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_4 : PLift (cut 38 64 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_5 : PLift (cut 38 64 22 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_6 : PLift (cut 38 64 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_64_7 : PLift (rest 38 64 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_64 : Rows 38 64 65 := single (bind c_38_64_0.down (bind c_38_64_1.down (bind c_38_64_2.down (bind c_38_64_3.down (bind c_38_64_4.down (bind c_38_64_5.down (bind c_38_64_6.down c_38_64_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_79_0 : PLift (cut 38 79 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_79_1 : PLift (cut 38 79 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_79_2 : PLift (cut 38 79 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_79_3 : PLift (cut 38 79 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_79_4 : PLift (rest 38 79 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_79 : Rows 38 79 80 := single (bind c_38_79_0.down (bind c_38_79_1.down (bind c_38_79_2.down (bind c_38_79_3.down c_38_79_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_89_0 : PLift (cut 38 89 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_89_1 : PLift (cut 38 89 7 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_89_2 : PLift (cut 38 89 10 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_89_3 : PLift (rest 38 89 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_89 : Rows 38 89 90 := single (bind c_38_89_0.down (bind c_38_89_1.down (bind c_38_89_2.down c_38_89_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_101_0 : PLift (cut 38 101 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_101_1 : PLift (cut 38 101 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_101_2 : PLift (rest 38 101 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_101 : Rows 38 101 102 := single (bind c_38_101_0.down (bind c_38_101_1.down c_38_101_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_103_0 : PLift (cut 38 103 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_103_1 : PLift (rest 38 103 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_103 : Rows 38 103 104 := single (bind c_38_103_0.down c_38_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_104_0 : PLift (cut 38 104 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_104_1 : PLift (rest 38 104 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_104 : Rows 38 104 105 := single (bind c_38_104_0.down c_38_104_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_111 : PLift (many 38 111 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_111 : Rows 38 111 112 := block c_38_111.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_114 : PLift (many 38 114 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_38_114 : Rows 38 114 152 := block c_38_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_2_0 : PLift (cut 39 2 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_2_1 : PLift (cut 39 2 24 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_2_2 : PLift (rest 39 2 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_2 : Rows 39 2 3 := single (bind c_39_2_0.down (bind c_39_2_1.down c_39_2_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_0 : PLift (cut 39 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_1 : PLift (cut 39 19 9 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_2 : PLift (cut 39 19 21 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_3 : PLift (cut 39 19 25 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_4 : PLift (cut 39 19 31 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_5 : PLift (cut 39 19 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_19_6 : PLift (rest 39 19 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_19 : Rows 39 19 20 := single (bind c_39_19_0.down (bind c_39_19_1.down (bind c_39_19_2.down (bind c_39_19_3.down (bind c_39_19_4.down (bind c_39_19_5.down c_39_19_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_34_0 : PLift (cut 39 34 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_34_1 : PLift (rest 39 34 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_34 : Rows 39 34 35 := single (bind c_39_34_0.down c_39_34_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_58_0 : PLift (cut 39 58 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_58_1 : PLift (cut 39 58 13 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_58_2 : PLift (cut 39 58 20 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_58_3 : PLift (cut 39 58 29 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_58_4 : PLift (rest 39 58 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_58 : Rows 39 58 59 := single (bind c_39_58_0.down (bind c_39_58_1.down (bind c_39_58_2.down (bind c_39_58_3.down c_39_58_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_100_0 : PLift (cut 39 100 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_100_1 : PLift (rest 39 100 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_100 : Rows 39 100 101 := single (bind c_39_100_0.down c_39_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_0 : PLift (cut 40 23 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_1 : PLift (cut 40 23 11 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_2 : PLift (cut 40 23 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_3 : PLift (cut 40 23 28 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_4 : PLift (cut 40 23 37 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_23_5 : PLift (rest 40 23 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_23 : Rows 40 23 24 := single (bind c_40_23_0.down (bind c_40_23_1.down (bind c_40_23_2.down (bind c_40_23_3.down (bind c_40_23_4.down c_40_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_50 : PLift (many 40 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_50 : Rows 40 50 51 := block c_40_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_53 : PLift (many 40 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_53 : Rows 40 53 54 := block c_40_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_69_0 : PLift (cut 40 69 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_69_1 : PLift (rest 40 69 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_69 : Rows 40 69 70 := single (bind c_40_69_0.down c_40_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_82 : PLift (many 40 82 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_82 : Rows 40 82 83 := block c_40_82.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_110_0 : PLift (cut 40 110 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_110_1 : PLift (cut 40 110 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_110_2 : PLift (cut 40 110 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_110_3 : PLift (rest 40 110 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_110 : Rows 40 110 111 := single (bind c_40_110_0.down (bind c_40_110_1.down (bind c_40_110_2.down c_40_110_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_114_0 : PLift (cut 40 114 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_114_1 : PLift (rest 40 114 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_114 : Rows 40 114 115 := single (bind c_40_114_0.down c_40_114_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_0 : PLift (many 41 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_0 : Rows 41 0 1 := block c_41_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_1_0 : PLift (cut 41 1 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_1_1 : PLift (rest 41 1 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_1 : Rows 41 1 2 := single (bind c_41_1_0.down c_41_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_12_0 : PLift (cut 41 12 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_12_1 : PLift (cut 41 12 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_12_2 : PLift (cut 41 12 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_12_3 : PLift (cut 41 12 16 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_12_4 : PLift (rest 41 12 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_12 : Rows 41 12 13 := single (bind c_41_12_0.down (bind c_41_12_1.down (bind c_41_12_2.down (bind c_41_12_3.down c_41_12_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_16_0 : PLift (cut 41 16 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_16_1 : PLift (cut 41 16 25 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_16_2 : PLift (rest 41 16 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_16 : Rows 41 16 17 := single (bind c_41_16_0.down (bind c_41_16_1.down c_41_16_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_28_0 : PLift (cut 41 28 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_28_1 : PLift (cut 41 28 26 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_28_2 : PLift (rest 41 28 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_28 : Rows 41 28 29 := single (bind c_41_28_0.down (bind c_41_28_1.down c_41_28_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_30_0 : PLift (cut 41 30 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_30_1 : PLift (cut 41 30 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_30_2 : PLift (cut 41 30 27 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_30_3 : PLift (cut 41 30 35 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_30_4 : PLift (rest 41 30 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_30 : Rows 41 30 31 := single (bind c_41_30_0.down (bind c_41_30_1.down (bind c_41_30_2.down (bind c_41_30_3.down c_41_30_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_44_0 : PLift (cut 41 44 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_44_1 : PLift (rest 41 44 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_44 : Rows 41 44 45 := single (bind c_41_44_0.down c_41_44_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_50 : PLift (many 41 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_50 : Rows 41 50 51 := block c_41_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_80 : PLift (many 41 80 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_80 : Rows 41 80 81 := block c_41_80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_96_0 : PLift (cut 41 96 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_96_1 : PLift (rest 41 96 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_96 : Rows 41 96 97 := single (bind c_41_96_0.down c_41_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_105 : PLift (many 41 105 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_105 : Rows 41 105 107 := block c_41_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_114 : PLift (many 41 114 36 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_114 : Rows 41 114 150 := block c_41_114.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_1_0 : PLift (cut 42 1 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_1_1 : PLift (rest 42 1 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_1 : Rows 42 1 2 := single (bind c_42_1_0.down c_42_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_6 : PLift (many 42 6 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_6 : Rows 42 6 8 := block c_42_6.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_0 : PLift (cut 42 16 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_1 : PLift (cut 42 16 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_2 : PLift (cut 42 16 16 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_3 : PLift (cut 42 16 28 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_4 : PLift (cut 42 16 30 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_16_5 : PLift (rest 42 16 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_16 : Rows 42 16 17 := single (bind c_42_16_0.down (bind c_42_16_1.down (bind c_42_16_2.down (bind c_42_16_3.down (bind c_42_16_4.down c_42_16_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_29_0 : PLift (cut 42 29 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_29_1 : PLift (cut 42 29 24 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_29_2 : PLift (rest 42 29 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_29 : Rows 42 29 30 := single (bind c_42_29_0.down (bind c_42_29_1.down c_42_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_41_0 : PLift (cut 42 41 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_41_1 : PLift (rest 42 41 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_41 : Rows 42 41 42 := single (bind c_42_41_0.down c_42_41_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_56_0 : PLift (cut 42 56 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_56_1 : PLift (cut 42 56 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_56_2 : PLift (cut 42 56 26 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_56_3 : PLift (rest 42 56 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_56 : Rows 42 56 57 := single (bind c_42_56_0.down (bind c_42_56_1.down (bind c_42_56_2.down c_42_56_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_0 : PLift (cut 42 73 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_1 : PLift (cut 42 73 8 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_2 : PLift (cut 42 73 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_3 : PLift (cut 42 73 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_4 : PLift (cut 42 73 26 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_73_5 : PLift (rest 42 73 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_73 : Rows 42 73 74 := single (bind c_42_73_0.down (bind c_42_73_1.down (bind c_42_73_2.down (bind c_42_73_3.down (bind c_42_73_4.down c_42_73_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_88 : PLift (many 42 88 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_88 : Rows 42 88 89 := block c_42_88.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_11_0 : PLift (cut 43 11 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_11_1 : PLift (cut 43 11 8 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_11_2 : PLift (cut 43 11 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_11_3 : PLift (rest 43 11 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_11 : Rows 43 11 12 := single (bind c_43_11_0.down (bind c_43_11_1.down (bind c_43_11_2.down c_43_11_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_21_0 : PLift (cut 43 21 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_21_1 : PLift (cut 43 21 22 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_21_2 : PLift (rest 43 21 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_21 : Rows 43 21 22 := single (bind c_43_21_0.down (bind c_43_21_1.down c_43_21_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_23_0 : PLift (cut 43 23 0 46 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_23_1 : PLift (rest 43 23 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_23 : Rows 43 23 24 := single (bind c_43_23_0.down c_43_23_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_89 : PLift (many 43 89 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_89 : Rows 43 89 90 := block c_43_89.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_105 : PLift (many 43 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_105 : Rows 43 105 106 := block c_43_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_9_0 : PLift (cut 44 9 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_9_1 : PLift (cut 44 9 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_9_2 : PLift (rest 44 9 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_9 : Rows 44 9 10 := single (bind c_44_9_0.down (bind c_44_9_1.down c_44_9_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_11_0 : PLift (cut 44 11 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_11_1 : PLift (rest 44 11 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_11 : Rows 44 11 12 := single (bind c_44_11_0.down c_44_11_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_0 : PLift (cut 44 13 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_1 : PLift (cut 44 13 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_2 : PLift (cut 44 13 9 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_3 : PLift (cut 44 13 10 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_4 : PLift (cut 44 13 23 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_13_5 : PLift (rest 44 13 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_13 : Rows 44 13 14 := single (bind c_44_13_0.down (bind c_44_13_1.down (bind c_44_13_2.down (bind c_44_13_3.down (bind c_44_13_4.down c_44_13_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_14_0 : PLift (cut 44 14 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_14_1 : PLift (cut 44 14 15 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_14_2 : PLift (rest 44 14 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_14 : Rows 44 14 15 := single (bind c_44_14_0.down (bind c_44_14_1.down c_44_14_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_18_0 : PLift (cut 44 18 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_18_1 : PLift (cut 44 18 14 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_18_2 : PLift (cut 44 18 26 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_18_3 : PLift (cut 44 18 35 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_18_4 : PLift (rest 44 18 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_18 : Rows 44 18 19 := single (bind c_44_18_0.down (bind c_44_18_1.down (bind c_44_18_2.down (bind c_44_18_3.down c_44_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_37_0 : PLift (cut 44 37 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_37_1 : PLift (cut 44 37 9 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_37_2 : PLift (rest 44 37 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_37 : Rows 44 37 38 := single (bind c_44_37_0.down (bind c_44_37_1.down c_44_37_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_58_0 : PLift (cut 44 58 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_58_1 : PLift (rest 44 58 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_58 : Rows 44 58 59 := single (bind c_44_58_0.down c_44_58_1.down)

end KThree.SupportBatch3
