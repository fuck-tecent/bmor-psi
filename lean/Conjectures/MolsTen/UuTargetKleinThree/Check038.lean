import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_3_0 : PLift (cut 34 3 0 39 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_3_1 : PLift (rest 34 3 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_3 : Rows 34 3 4 := single (bind c_34_3_0.down c_34_3_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_26_0 : PLift (cut 34 26 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_26_1 : PLift (cut 34 26 23 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_26_2 : PLift (cut 34 26 30 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_26_3 : PLift (cut 34 26 44 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_26_4 : PLift (rest 34 26 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_26 : Rows 34 26 27 := single (bind c_34_26_0.down (bind c_34_26_1.down (bind c_34_26_2.down (bind c_34_26_3.down c_34_26_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_30_0 : PLift (cut 34 30 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_30_1 : PLift (cut 34 30 19 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_30_2 : PLift (cut 34 30 37 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_30_3 : PLift (rest 34 30 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_30 : Rows 34 30 31 := single (bind c_34_30_0.down (bind c_34_30_1.down (bind c_34_30_2.down c_34_30_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_31_0 : PLift (cut 34 31 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_31_1 : PLift (rest 34 31 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_31 : Rows 34 31 32 := single (bind c_34_31_0.down c_34_31_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_36_0 : PLift (cut 34 36 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_36_1 : PLift (cut 34 36 21 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_36_2 : PLift (cut 34 36 28 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_36_3 : PLift (cut 34 36 39 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_36_4 : PLift (rest 34 36 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_34_36 : Rows 34 36 37 := single (bind c_34_36_0.down (bind c_34_36_1.down (bind c_34_36_2.down (bind c_34_36_3.down c_34_36_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_34_98 : PLift (many 34 98 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_34_98 : Rows 34 98 99 := block c_34_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_0_0 : PLift (cut 35 0 0 27 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_0_1 : PLift (rest 35 0 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_0 : Rows 35 0 1 := single (bind c_35_0_0.down c_35_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_11_0 : PLift (cut 35 11 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_11_1 : PLift (cut 35 11 11 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_11_2 : PLift (rest 35 11 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_11 : Rows 35 11 12 := single (bind c_35_11_0.down (bind c_35_11_1.down c_35_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_20_0 : PLift (cut 35 20 0 38 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_20_1 : PLift (cut 35 20 38 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_20_2 : PLift (rest 35 20 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_20 : Rows 35 20 21 := single (bind c_35_20_0.down (bind c_35_20_1.down c_35_20_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_22_0 : PLift (cut 35 22 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_22_1 : PLift (cut 35 22 16 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_22_2 : PLift (cut 35 22 31 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_22_3 : PLift (cut 35 22 37 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_22_4 : PLift (rest 35 22 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_22 : Rows 35 22 23 := single (bind c_35_22_0.down (bind c_35_22_1.down (bind c_35_22_2.down (bind c_35_22_3.down c_35_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_37_0 : PLift (cut 35 37 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_37_1 : PLift (cut 35 37 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_37_2 : PLift (cut 35 37 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_37_3 : PLift (cut 35 37 31 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_37_4 : PLift (rest 35 37 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_37 : Rows 35 37 38 := single (bind c_35_37_0.down (bind c_35_37_1.down (bind c_35_37_2.down (bind c_35_37_3.down c_35_37_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_39_0 : PLift (cut 35 39 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_39_1 : PLift (cut 35 39 25 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_39_2 : PLift (rest 35 39 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_39 : Rows 35 39 40 := single (bind c_35_39_0.down (bind c_35_39_1.down c_35_39_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_43_0 : PLift (cut 35 43 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_43_1 : PLift (cut 35 43 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_43_2 : PLift (rest 35 43 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_43 : Rows 35 43 44 := single (bind c_35_43_0.down (bind c_35_43_1.down c_35_43_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_51_0 : PLift (cut 35 51 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_51_1 : PLift (rest 35 51 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_51 : Rows 35 51 52 := single (bind c_35_51_0.down c_35_51_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_74_0 : PLift (cut 35 74 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_74_1 : PLift (rest 35 74 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_74 : Rows 35 74 75 := single (bind c_35_74_0.down c_35_74_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_98 : PLift (many 35 98 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_98 : Rows 35 98 100 := block c_35_98.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_106_0 : PLift (cut 35 106 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_106_1 : PLift (rest 35 106 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_35_106 : Rows 35 106 107 := single (bind c_35_106_0.down c_35_106_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_35_109 : PLift (many 35 109 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_35_109 : Rows 35 109 110 := block c_35_109.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_27_0 : PLift (cut 36 27 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_27_1 : PLift (cut 36 27 15 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_27_2 : PLift (cut 36 27 19 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_27_3 : PLift (cut 36 27 23 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_27_4 : PLift (rest 36 27 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_27 : Rows 36 27 28 := single (bind c_36_27_0.down (bind c_36_27_1.down (bind c_36_27_2.down (bind c_36_27_3.down c_36_27_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_46 : PLift (many 36 46 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_46 : Rows 36 46 47 := block c_36_46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_53_0 : PLift (cut 36 53 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_53_1 : PLift (cut 36 53 4 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_53_2 : PLift (cut 36 53 6 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_53_3 : PLift (rest 36 53 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_53 : Rows 36 53 54 := single (bind c_36_53_0.down (bind c_36_53_1.down (bind c_36_53_2.down c_36_53_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_55_0 : PLift (cut 36 55 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_55_1 : PLift (cut 36 55 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_55_2 : PLift (cut 36 55 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_55_3 : PLift (rest 36 55 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_55 : Rows 36 55 56 := single (bind c_36_55_0.down (bind c_36_55_1.down (bind c_36_55_2.down c_36_55_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_0 : PLift (cut 36 72 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_1 : PLift (cut 36 72 4 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_2 : PLift (cut 36 72 7 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_3 : PLift (cut 36 72 11 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_4 : PLift (cut 36 72 13 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_5 : PLift (cut 36 72 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_72_6 : PLift (rest 36 72 25 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_72 : Rows 36 72 73 := single (bind c_36_72_0.down (bind c_36_72_1.down (bind c_36_72_2.down (bind c_36_72_3.down (bind c_36_72_4.down (bind c_36_72_5.down c_36_72_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_77_0 : PLift (cut 36 77 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_77_1 : PLift (cut 36 77 10 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_77_2 : PLift (cut 36 77 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_77_3 : PLift (rest 36 77 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_36_77 : Rows 36 77 78 := single (bind c_36_77_0.down (bind c_36_77_1.down (bind c_36_77_2.down c_36_77_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_36_110 : PLift (many 36 110 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_36_110 : Rows 36 110 111 := block c_36_110.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_25 : PLift (many 37 25 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_25 : Rows 37 25 26 := block c_37_25.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_32_0 : PLift (cut 37 32 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_32_1 : PLift (cut 37 32 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_32_2 : PLift (cut 37 32 6 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_32_3 : PLift (rest 37 32 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_32 : Rows 37 32 33 := single (bind c_37_32_0.down (bind c_37_32_1.down (bind c_37_32_2.down c_37_32_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_43 : PLift (many 37 43 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_43 : Rows 37 43 44 := block c_37_43.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_0 : PLift (cut 37 49 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_1 : PLift (cut 37 49 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_2 : PLift (cut 37 49 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_3 : PLift (cut 37 49 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_4 : PLift (cut 37 49 13 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_5 : PLift (cut 37 49 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_6 : PLift (cut 37 49 19 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_7 : PLift (cut 37 49 21 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_49_8 : PLift (rest 37 49 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_49 : Rows 37 49 50 := single (bind c_37_49_0.down (bind c_37_49_1.down (bind c_37_49_2.down (bind c_37_49_3.down (bind c_37_49_4.down (bind c_37_49_5.down (bind c_37_49_6.down (bind c_37_49_7.down c_37_49_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_0 : PLift (cut 37 60 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_1 : PLift (cut 37 60 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_2 : PLift (cut 37 60 12 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_3 : PLift (cut 37 60 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_4 : PLift (cut 37 60 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_5 : PLift (cut 37 60 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_6 : PLift (cut 37 60 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_7 : PLift (cut 37 60 27 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_60_8 : PLift (rest 37 60 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_60 : Rows 37 60 61 := single (bind c_37_60_0.down (bind c_37_60_1.down (bind c_37_60_2.down (bind c_37_60_3.down (bind c_37_60_4.down (bind c_37_60_5.down (bind c_37_60_6.down (bind c_37_60_7.down c_37_60_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_61_0 : PLift (cut 37 61 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_61_1 : PLift (rest 37 61 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_61 : Rows 37 61 62 := single (bind c_37_61_0.down c_37_61_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_0 : PLift (cut 37 69 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_1 : PLift (cut 37 69 2 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_2 : PLift (cut 37 69 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_3 : PLift (cut 37 69 5 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_4 : PLift (cut 37 69 9 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_5 : PLift (cut 37 69 14 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_6 : PLift (cut 37 69 18 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_7 : PLift (cut 37 69 20 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_8 : PLift (cut 37 69 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_69_9 : PLift (rest 37 69 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_69 : Rows 37 69 70 := single (bind c_37_69_0.down (bind c_37_69_1.down (bind c_37_69_2.down (bind c_37_69_3.down (bind c_37_69_4.down (bind c_37_69_5.down (bind c_37_69_6.down (bind c_37_69_7.down (bind c_37_69_8.down c_37_69_9.down)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_77 : PLift (many 37 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_77 : Rows 37 77 78 := block c_37_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_85 : PLift (many 37 85 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_37_85 : Rows 37 85 86 := block c_37_85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_89_0 : PLift (cut 37 89 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_89_1 : PLift (rest 37 89 6 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_89 : Rows 37 89 90 := single (bind c_37_89_0.down c_37_89_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_102_0 : PLift (cut 37 102 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_102_1 : PLift (rest 37 102 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_102 : Rows 37 102 103 := single (bind c_37_102_0.down c_37_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_105_0 : PLift (cut 37 105 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_37_105_1 : PLift (rest 37 105 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_37_105 : Rows 37 105 106 := single (bind c_37_105_0.down c_37_105_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_20_0 : PLift (cut 38 20 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_20_1 : PLift (cut 38 20 11 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_20_2 : PLift (cut 38 20 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_20_3 : PLift (cut 38 20 19 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_20_4 : PLift (rest 38 20 44 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_20 : Rows 38 20 21 := single (bind c_38_20_0.down (bind c_38_20_1.down (bind c_38_20_2.down (bind c_38_20_3.down c_38_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_0 : PLift (cut 38 32 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_1 : PLift (cut 38 32 18 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_2 : PLift (cut 38 32 26 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_3 : PLift (cut 38 32 27 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_4 : PLift (cut 38 32 31 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_32_5 : PLift (rest 38 32 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_32 : Rows 38 32 33 := single (bind c_38_32_0.down (bind c_38_32_1.down (bind c_38_32_2.down (bind c_38_32_3.down (bind c_38_32_4.down c_38_32_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_38_0 : PLift (cut 38 38 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_38_1 : PLift (cut 38 38 2 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_38_2 : PLift (cut 38 38 7 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_38_3 : PLift (rest 38 38 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_38 : Rows 38 38 39 := single (bind c_38_38_0.down (bind c_38_38_1.down (bind c_38_38_2.down c_38_38_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_59_0 : PLift (cut 38 59 0 24 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_59_1 : PLift (rest 38 59 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_59 : Rows 38 59 60 := single (bind c_38_59_0.down c_38_59_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_0 : PLift (cut 38 61 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_1 : PLift (cut 38 61 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_2 : PLift (cut 38 61 7 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_3 : PLift (cut 38 61 14 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_4 : PLift (cut 38 61 19 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_5 : PLift (cut 38 61 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_61_6 : PLift (rest 38 61 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_61 : Rows 38 61 62 := single (bind c_38_61_0.down (bind c_38_61_1.down (bind c_38_61_2.down (bind c_38_61_3.down (bind c_38_61_4.down (bind c_38_61_5.down c_38_61_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_84_0 : PLift (cut 38 84 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_84_1 : PLift (cut 38 84 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_84_2 : PLift (rest 38 84 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_84 : Rows 38 84 85 := single (bind c_38_84_0.down (bind c_38_84_1.down c_38_84_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_93_0 : PLift (cut 38 93 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_93_1 : PLift (cut 38 93 8 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_93_2 : PLift (rest 38 93 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_93 : Rows 38 93 94 := single (bind c_38_93_0.down (bind c_38_93_1.down c_38_93_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_112_0 : PLift (cut 38 112 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_112_1 : PLift (cut 38 112 6 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_38_112_2 : PLift (rest 38 112 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_38_112 : Rows 38 112 113 := single (bind c_38_112_0.down (bind c_38_112_1.down c_38_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_20_0 : PLift (cut 39 20 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_20_1 : PLift (rest 39 20 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_20 : Rows 39 20 21 := single (bind c_39_20_0.down c_39_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_0 : PLift (cut 39 23 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_1 : PLift (cut 39 23 13 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_2 : PLift (cut 39 23 27 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_3 : PLift (cut 39 23 33 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_4 : PLift (cut 39 23 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_23_5 : PLift (rest 39 23 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_23 : Rows 39 23 24 := single (bind c_39_23_0.down (bind c_39_23_1.down (bind c_39_23_2.down (bind c_39_23_3.down (bind c_39_23_4.down c_39_23_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_70 : PLift (many 39 70 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_39_70 : Rows 39 70 71 := block c_39_70.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_103_0 : PLift (cut 39 103 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_39_103_1 : PLift (rest 39 103 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_39_103 : Rows 39 103 104 := single (bind c_39_103_0.down c_39_103_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_1_0 : PLift (cut 40 1 0 31 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_1_1 : PLift (rest 40 1 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_1 : Rows 40 1 2 := single (bind c_40_1_0.down c_40_1_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_6_0 : PLift (cut 40 6 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_6_1 : PLift (rest 40 6 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_6 : Rows 40 6 7 := single (bind c_40_6_0.down c_40_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_19_0 : PLift (cut 40 19 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_19_1 : PLift (cut 40 19 9 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_19_2 : PLift (cut 40 19 15 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_19_3 : PLift (rest 40 19 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_19 : Rows 40 19 20 := single (bind c_40_19_0.down (bind c_40_19_1.down (bind c_40_19_2.down c_40_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_0 : PLift (cut 40 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_1 : PLift (cut 40 20 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_2 : PLift (cut 40 20 20 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_3 : PLift (cut 40 20 25 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_4 : PLift (cut 40 20 29 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_5 : PLift (cut 40 20 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_6 : PLift (cut 40 20 41 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_20_7 : PLift (rest 40 20 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_20 : Rows 40 20 21 := single (bind c_40_20_0.down (bind c_40_20_1.down (bind c_40_20_2.down (bind c_40_20_3.down (bind c_40_20_4.down (bind c_40_20_5.down (bind c_40_20_6.down c_40_20_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_29_0 : PLift (cut 40 29 0 23 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_29_1 : PLift (cut 40 29 23 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_29_2 : PLift (cut 40 29 27 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_29_3 : PLift (cut 40 29 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_29_4 : PLift (rest 40 29 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_29 : Rows 40 29 30 := single (bind c_40_29_0.down (bind c_40_29_1.down (bind c_40_29_2.down (bind c_40_29_3.down c_40_29_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_79 : PLift (many 40 79 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_40_79 : Rows 40 79 80 := block c_40_79.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_102_0 : PLift (cut 40 102 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_102_1 : PLift (rest 40 102 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_102 : Rows 40 102 103 := single (bind c_40_102_0.down c_40_102_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_105_0 : PLift (cut 40 105 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_105_1 : PLift (cut 40 105 2 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_40_105_2 : PLift (rest 40 105 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_40_105 : Rows 40 105 106 := single (bind c_40_105_0.down (bind c_40_105_1.down c_40_105_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_5 : PLift (many 41 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_5 : Rows 41 5 6 := block c_41_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_8 : PLift (many 41 8 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_8 : Rows 41 8 10 := block c_41_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_11_0 : PLift (cut 41 11 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_11_1 : PLift (cut 41 11 17 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_11_2 : PLift (rest 41 11 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_11 : Rows 41 11 12 := single (bind c_41_11_0.down (bind c_41_11_1.down c_41_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_81 : PLift (many 41 81 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_81 : Rows 41 81 85 := block c_41_81.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_87 : PLift (many 41 87 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_87 : Rows 41 87 91 := block c_41_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_108 : PLift (many 41 108 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_41_108 : Rows 41 108 109 := block c_41_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_112_0 : PLift (cut 41 112 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_112_1 : PLift (cut 41 112 10 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_41_112_2 : PLift (rest 41 112 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_41_112 : Rows 41 112 113 := single (bind c_41_112_0.down (bind c_41_112_1.down c_41_112_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_11_0 : PLift (cut 42 11 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_11_1 : PLift (cut 42 11 13 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_11_2 : PLift (rest 42 11 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_11 : Rows 42 11 12 := single (bind c_42_11_0.down (bind c_42_11_1.down c_42_11_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_35_0 : PLift (cut 42 35 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_35_1 : PLift (cut 42 35 22 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_35_2 : PLift (cut 42 35 27 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_35_3 : PLift (cut 42 35 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_35_4 : PLift (rest 42 35 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_35 : Rows 42 35 36 := single (bind c_42_35_0.down (bind c_42_35_1.down (bind c_42_35_2.down (bind c_42_35_3.down c_42_35_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_43_0 : PLift (cut 42 43 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_43_1 : PLift (rest 42 43 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_43 : Rows 42 43 44 := single (bind c_42_43_0.down c_42_43_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_85_0 : PLift (cut 42 85 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_85_1 : PLift (rest 42 85 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_42_85 : Rows 42 85 86 := single (bind c_42_85_0.down c_42_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_42_91 : PLift (many 42 91 3 = true) := ⟨batched (by decide +kernel)⟩
theorem r_42_91 : Rows 42 91 94 := block c_42_91.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_0 : PLift (cut 43 20 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_1 : PLift (cut 43 20 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_2 : PLift (cut 43 20 22 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_3 : PLift (cut 43 20 26 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_4 : PLift (cut 43 20 37 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_20_5 : PLift (rest 43 20 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_20 : Rows 43 20 21 := single (bind c_43_20_0.down (bind c_43_20_1.down (bind c_43_20_2.down (bind c_43_20_3.down (bind c_43_20_4.down c_43_20_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_0 : PLift (cut 43 29 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_1 : PLift (cut 43 29 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_2 : PLift (cut 43 29 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_3 : PLift (cut 43 29 24 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_4 : PLift (cut 43 29 32 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_5 : PLift (cut 43 29 36 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_29_6 : PLift (rest 43 29 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_29 : Rows 43 29 30 := single (bind c_43_29_0.down (bind c_43_29_1.down (bind c_43_29_2.down (bind c_43_29_3.down (bind c_43_29_4.down (bind c_43_29_5.down c_43_29_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_0 : PLift (cut 43 30 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_1 : PLift (cut 43 30 19 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_2 : PLift (cut 43 30 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_3 : PLift (cut 43 30 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_4 : PLift (cut 43 30 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_5 : PLift (cut 43 30 30 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_6 : PLift (cut 43 30 39 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_30_7 : PLift (rest 43 30 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_30 : Rows 43 30 31 := single (bind c_43_30_0.down (bind c_43_30_1.down (bind c_43_30_2.down (bind c_43_30_3.down (bind c_43_30_4.down (bind c_43_30_5.down (bind c_43_30_6.down c_43_30_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_0 : PLift (cut 43 35 0 25 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_1 : PLift (cut 43 35 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_2 : PLift (cut 43 35 28 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_3 : PLift (cut 43 35 34 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_4 : PLift (cut 43 35 45 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_35_5 : PLift (rest 43 35 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_35 : Rows 43 35 36 := single (bind c_43_35_0.down (bind c_43_35_1.down (bind c_43_35_2.down (bind c_43_35_3.down (bind c_43_35_4.down c_43_35_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_48 : PLift (many 43 48 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_48 : Rows 43 48 49 := block c_43_48.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_0 : PLift (cut 43 73 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_1 : PLift (cut 43 73 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_2 : PLift (cut 43 73 12 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_3 : PLift (cut 43 73 16 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_4 : PLift (cut 43 73 27 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_5 : PLift (cut 43 73 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_73_6 : PLift (rest 43 73 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_73 : Rows 43 73 74 := single (bind c_43_73_0.down (bind c_43_73_1.down (bind c_43_73_2.down (bind c_43_73_3.down (bind c_43_73_4.down (bind c_43_73_5.down c_43_73_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_94 : PLift (many 43 94 4 = true) := ⟨batched (by decide +kernel)⟩
theorem r_43_94 : Rows 43 94 98 := block c_43_94.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_111_0 : PLift (cut 43 111 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_111_1 : PLift (cut 43 111 6 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_111_2 : PLift (rest 43 111 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_111 : Rows 43 111 112 := single (bind c_43_111_0.down (bind c_43_111_1.down c_43_111_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_118_0 : PLift (cut 43 118 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_43_118_1 : PLift (rest 43 118 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_43_118 : Rows 43 118 119 := single (bind c_43_118_0.down c_43_118_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_8 : PLift (many 44 8 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_8 : Rows 44 8 9 := block c_44_8.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_19_0 : PLift (cut 44 19 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_19_1 : PLift (cut 44 19 3 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_19_2 : PLift (cut 44 19 7 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_19_3 : PLift (cut 44 19 9 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_19_4 : PLift (rest 44 19 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_19 : Rows 44 19 20 := single (bind c_44_19_0.down (bind c_44_19_1.down (bind c_44_19_2.down (bind c_44_19_3.down c_44_19_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_25_0 : PLift (cut 44 25 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_25_1 : PLift (rest 44 25 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_25 : Rows 44 25 26 := single (bind c_44_25_0.down c_44_25_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_49_0 : PLift (cut 44 49 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_49_1 : PLift (cut 44 49 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_49_2 : PLift (rest 44 49 16 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_49 : Rows 44 49 50 := single (bind c_44_49_0.down (bind c_44_49_1.down c_44_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_50 : PLift (many 44 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_50 : Rows 44 50 51 := block c_44_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_53 : PLift (many 44 53 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_44_53 : Rows 44 53 54 := block c_44_53.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_64_0 : PLift (cut 44 64 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_64_1 : PLift (rest 44 64 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_64 : Rows 44 64 65 := single (bind c_44_64_0.down c_44_64_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_77_0 : PLift (cut 44 77 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_77_1 : PLift (cut 44 77 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_77_2 : PLift (cut 44 77 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_44_77_3 : PLift (rest 44 77 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_44_77 : Rows 44 77 78 := single (bind c_44_77_0.down (bind c_44_77_1.down (bind c_44_77_2.down c_44_77_3.down)))

end KThree.SupportBatch3
