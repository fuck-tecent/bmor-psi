import Conjectures.MolsTen.UuTargetKleinThree.Support

namespace KThree.SupportBatch3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_50 : PLift (many 45 50 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_50 : Rows 45 50 51 := block c_45_50.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_51 : PLift (many 45 51 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_51 : Rows 45 51 53 := block c_45_51.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_0 : PLift (cut 45 55 0 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_1 : PLift (cut 45 55 3 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_2 : PLift (cut 45 55 10 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_3 : PLift (cut 45 55 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_4 : PLift (cut 45 55 21 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_5 : PLift (cut 45 55 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_6 : PLift (cut 45 55 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_55_7 : PLift (rest 45 55 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_55 : Rows 45 55 56 := single (bind c_45_55_0.down (bind c_45_55_1.down (bind c_45_55_2.down (bind c_45_55_3.down (bind c_45_55_4.down (bind c_45_55_5.down (bind c_45_55_6.down c_45_55_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_77_0 : PLift (cut 45 77 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_77_1 : PLift (rest 45 77 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_77 : Rows 45 77 78 := single (bind c_45_77_0.down c_45_77_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_96_0 : PLift (cut 45 96 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_96_1 : PLift (rest 45 96 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_96 : Rows 45 96 97 := single (bind c_45_96_0.down c_45_96_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_100_0 : PLift (cut 45 100 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_100_1 : PLift (rest 45 100 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_45_100 : Rows 45 100 101 := single (bind c_45_100_0.down c_45_100_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_45_108 : PLift (many 45 108 38 = true) := ⟨batched (by decide +kernel)⟩
theorem r_45_108 : Rows 45 108 146 := block c_45_108.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_2_0 : PLift (cut 46 2 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_2_1 : PLift (cut 46 2 17 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_2_2 : PLift (cut 46 2 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_2_3 : PLift (rest 46 2 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_2 : Rows 46 2 3 := single (bind c_46_2_0.down (bind c_46_2_1.down (bind c_46_2_2.down c_46_2_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_17_0 : PLift (cut 46 17 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_17_1 : PLift (cut 46 17 13 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_17_2 : PLift (rest 46 17 34 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_17 : Rows 46 17 18 := single (bind c_46_17_0.down (bind c_46_17_1.down c_46_17_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_19_0 : PLift (cut 46 19 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_19_1 : PLift (cut 46 19 29 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_19_2 : PLift (cut 46 19 41 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_19_3 : PLift (rest 46 19 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_19 : Rows 46 19 20 := single (bind c_46_19_0.down (bind c_46_19_1.down (bind c_46_19_2.down c_46_19_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_36_0 : PLift (cut 46 36 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_36_1 : PLift (rest 46 36 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_36 : Rows 46 36 37 := single (bind c_46_36_0.down c_46_36_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_42 : PLift (many 46 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_42 : Rows 46 42 43 := block c_46_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_68_0 : PLift (cut 46 68 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_68_1 : PLift (rest 46 68 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_68 : Rows 46 68 69 := single (bind c_46_68_0.down c_46_68_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_71_0 : PLift (cut 46 71 0 20 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_71_1 : PLift (cut 46 71 20 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_71_2 : PLift (rest 46 71 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_71 : Rows 46 71 72 := single (bind c_46_71_0.down (bind c_46_71_1.down c_46_71_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_97 : PLift (many 46 97 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_46_97 : Rows 46 97 98 := block c_46_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_99_0 : PLift (cut 46 99 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_46_99_1 : PLift (rest 46 99 14 = true) := ⟨completed (by decide +kernel)⟩
theorem r_46_99 : Rows 46 99 100 := single (bind c_46_99_0.down c_46_99_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_0 : PLift (cut 47 19 0 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_1 : PLift (cut 47 19 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_2 : PLift (cut 47 19 23 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_3 : PLift (cut 47 19 31 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_4 : PLift (cut 47 19 36 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_5 : PLift (cut 47 19 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_6 : PLift (cut 47 19 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_19_7 : PLift (rest 47 19 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_19 : Rows 47 19 20 := single (bind c_47_19_0.down (bind c_47_19_1.down (bind c_47_19_2.down (bind c_47_19_3.down (bind c_47_19_4.down (bind c_47_19_5.down (bind c_47_19_6.down c_47_19_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_0 : PLift (cut 47 35 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_1 : PLift (cut 47 35 15 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_2 : PLift (cut 47 35 24 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_3 : PLift (cut 47 35 34 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_4 : PLift (cut 47 35 35 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_5 : PLift (cut 47 35 38 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_35_6 : PLift (rest 47 35 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_35 : Rows 47 35 36 := single (bind c_47_35_0.down (bind c_47_35_1.down (bind c_47_35_2.down (bind c_47_35_3.down (bind c_47_35_4.down (bind c_47_35_5.down c_47_35_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_0 : PLift (cut 47 37 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_1 : PLift (cut 47 37 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_2 : PLift (cut 47 37 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_3 : PLift (cut 47 37 17 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_4 : PLift (cut 47 37 22 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_5 : PLift (cut 47 37 25 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_6 : PLift (cut 47 37 34 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_7 : PLift (cut 47 37 38 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_8 : PLift (cut 47 37 39 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_9 : PLift (cut 47 37 43 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_37_10 : PLift (rest 47 37 48 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_37 : Rows 47 37 38 := single (bind c_47_37_0.down (bind c_47_37_1.down (bind c_47_37_2.down (bind c_47_37_3.down (bind c_47_37_4.down (bind c_47_37_5.down (bind c_47_37_6.down (bind c_47_37_7.down (bind c_47_37_8.down (bind c_47_37_9.down c_47_37_10.down))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_74_0 : PLift (cut 47 74 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_74_1 : PLift (cut 47 74 4 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_74_2 : PLift (cut 47 74 18 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_74_3 : PLift (rest 47 74 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_47_74 : Rows 47 74 75 := single (bind c_47_74_0.down (bind c_47_74_1.down (bind c_47_74_2.down c_47_74_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_47_77 : PLift (many 47 77 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_47_77 : Rows 47 77 78 := block c_47_77.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_7_0 : PLift (cut 48 7 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_7_1 : PLift (rest 48 7 17 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_7 : Rows 48 7 8 := single (bind c_48_7_0.down c_48_7_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_0 : PLift (cut 48 15 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_1 : PLift (cut 48 15 4 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_2 : PLift (cut 48 15 9 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_3 : PLift (cut 48 15 16 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_4 : PLift (cut 48 15 18 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_5 : PLift (cut 48 15 19 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_6 : PLift (cut 48 15 20 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_7 : PLift (cut 48 15 21 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_8 : PLift (cut 48 15 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_9 : PLift (cut 48 15 23 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_10 : PLift (cut 48 15 26 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_11 : PLift (cut 48 15 33 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_12 : PLift (cut 48 15 36 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_15_13 : PLift (rest 48 15 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_15 : Rows 48 15 16 := single (bind c_48_15_0.down (bind c_48_15_1.down (bind c_48_15_2.down (bind c_48_15_3.down (bind c_48_15_4.down (bind c_48_15_5.down (bind c_48_15_6.down (bind c_48_15_7.down (bind c_48_15_8.down (bind c_48_15_9.down (bind c_48_15_10.down (bind c_48_15_11.down (bind c_48_15_12.down c_48_15_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_49_0 : PLift (cut 48 49 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_49_1 : PLift (cut 48 49 8 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_49_2 : PLift (cut 48 49 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_49_3 : PLift (rest 48 49 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_49 : Rows 48 49 50 := single (bind c_48_49_0.down (bind c_48_49_1.down (bind c_48_49_2.down c_48_49_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_53_0 : PLift (cut 48 53 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_53_1 : PLift (cut 48 53 13 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_53_2 : PLift (rest 48 53 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_53 : Rows 48 53 54 := single (bind c_48_53_0.down (bind c_48_53_1.down c_48_53_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_0 : PLift (cut 48 72 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_1 : PLift (cut 48 72 8 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_2 : PLift (cut 48 72 9 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_3 : PLift (cut 48 72 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_4 : PLift (cut 48 72 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_5 : PLift (cut 48 72 15 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_6 : PLift (cut 48 72 21 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_72_7 : PLift (rest 48 72 30 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_72 : Rows 48 72 73 := single (bind c_48_72_0.down (bind c_48_72_1.down (bind c_48_72_2.down (bind c_48_72_3.down (bind c_48_72_4.down (bind c_48_72_5.down (bind c_48_72_6.down c_48_72_7.down)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_79_0 : PLift (cut 48 79 0 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_79_1 : PLift (cut 48 79 7 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_79_2 : PLift (rest 48 79 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_79 : Rows 48 79 80 := single (bind c_48_79_0.down (bind c_48_79_1.down c_48_79_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_85_0 : PLift (cut 48 85 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_48_85_1 : PLift (rest 48 85 9 = true) := ⟨completed (by decide +kernel)⟩
theorem r_48_85 : Rows 48 85 86 := single (bind c_48_85_0.down c_48_85_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_0 : PLift (cut 49 3 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_1 : PLift (cut 49 3 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_2 : PLift (cut 49 3 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_3 : PLift (cut 49 3 24 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_4 : PLift (cut 49 3 25 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_5 : PLift (cut 49 3 26 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_3_6 : PLift (rest 49 3 32 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_3 : Rows 49 3 4 := single (bind c_49_3_0.down (bind c_49_3_1.down (bind c_49_3_2.down (bind c_49_3_3.down (bind c_49_3_4.down (bind c_49_3_5.down c_49_3_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_11 : PLift (many 49 11 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_11 : Rows 49 11 12 := block c_49_11.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_18_0 : PLift (cut 49 18 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_18_1 : PLift (cut 49 18 29 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_18_2 : PLift (rest 49 18 46 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_18 : Rows 49 18 19 := single (bind c_49_18_0.down (bind c_49_18_1.down c_49_18_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_0 : PLift (cut 49 33 0 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_1 : PLift (cut 49 33 9 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_2 : PLift (cut 49 33 17 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_3 : PLift (cut 49 33 24 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_4 : PLift (cut 49 33 30 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_5 : PLift (cut 49 33 37 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_6 : PLift (cut 49 33 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_7 : PLift (cut 49 33 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_33_8 : PLift (rest 49 33 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_33 : Rows 49 33 34 := single (bind c_49_33_0.down (bind c_49_33_1.down (bind c_49_33_2.down (bind c_49_33_3.down (bind c_49_33_4.down (bind c_49_33_5.down (bind c_49_33_6.down (bind c_49_33_7.down c_49_33_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_40_0 : PLift (cut 49 40 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_40_1 : PLift (rest 49 40 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_40 : Rows 49 40 41 := single (bind c_49_40_0.down c_49_40_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_48_0 : PLift (cut 49 48 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_48_1 : PLift (cut 49 48 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_48_2 : PLift (cut 49 48 12 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_48_3 : PLift (rest 49 48 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_48 : Rows 49 48 49 := single (bind c_49_48_0.down (bind c_49_48_1.down (bind c_49_48_2.down c_49_48_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_62_0 : PLift (cut 49 62 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_62_1 : PLift (cut 49 62 16 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_62_2 : PLift (cut 49 62 30 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_62_3 : PLift (rest 49 62 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_62 : Rows 49 62 63 := single (bind c_49_62_0.down (bind c_49_62_1.down (bind c_49_62_2.down c_49_62_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_75 : PLift (many 49 75 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_75 : Rows 49 75 76 := block c_49_75.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_93_0 : PLift (cut 49 93 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_93_1 : PLift (rest 49 93 13 = true) := ⟨completed (by decide +kernel)⟩
theorem r_49_93 : Rows 49 93 94 := single (bind c_49_93_0.down c_49_93_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_95 : PLift (many 49 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_95 : Rows 49 95 96 := block c_49_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_101 : PLift (many 49 101 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_101 : Rows 49 101 102 := block c_49_101.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_105 : PLift (many 49 105 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_105 : Rows 49 105 106 := block c_49_105.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_49_107 : PLift (many 49 107 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_49_107 : Rows 49 107 109 := block c_49_107.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_5 : PLift (many 50 5 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_5 : Rows 50 5 6 := block c_50_5.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_21 : PLift (many 50 21 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_50_21 : Rows 50 21 22 := block c_50_21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_32_0 : PLift (cut 50 32 0 29 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_50_32_1 : PLift (rest 50 32 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_50_32 : Rows 50 32 33 := single (bind c_50_32_0.down c_50_32_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_6_0 : PLift (cut 51 6 0 37 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_6_1 : PLift (rest 51 6 37 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_6 : Rows 51 6 7 := single (bind c_51_6_0.down c_51_6_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_18_0 : PLift (cut 51 18 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_18_1 : PLift (cut 51 18 17 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_18_2 : PLift (cut 51 18 25 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_18_3 : PLift (cut 51 18 33 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_18_4 : PLift (rest 51 18 47 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_18 : Rows 51 18 19 := single (bind c_51_18_0.down (bind c_51_18_1.down (bind c_51_18_2.down (bind c_51_18_3.down c_51_18_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_0 : PLift (cut 51 32 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_1 : PLift (cut 51 32 12 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_2 : PLift (cut 51 32 20 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_3 : PLift (cut 51 32 26 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_4 : PLift (cut 51 32 34 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_5 : PLift (cut 51 32 37 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_32_6 : PLift (rest 51 32 39 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_32 : Rows 51 32 33 := single (bind c_51_32_0.down (bind c_51_32_1.down (bind c_51_32_2.down (bind c_51_32_3.down (bind c_51_32_4.down (bind c_51_32_5.down c_51_32_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_0 : PLift (cut 51 35 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_1 : PLift (cut 51 35 17 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_2 : PLift (cut 51 35 21 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_3 : PLift (cut 51 35 26 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_4 : PLift (cut 51 35 38 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_35_5 : PLift (rest 51 35 42 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_35 : Rows 51 35 36 := single (bind c_51_35_0.down (bind c_51_35_1.down (bind c_51_35_2.down (bind c_51_35_3.down (bind c_51_35_4.down c_51_35_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_46_0 : PLift (cut 51 46 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_46_1 : PLift (rest 51 46 21 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_46 : Rows 51 46 47 := single (bind c_51_46_0.down c_51_46_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_0 : PLift (cut 51 69 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_1 : PLift (cut 51 69 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_2 : PLift (cut 51 69 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_3 : PLift (cut 51 69 16 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_4 : PLift (cut 51 69 25 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_69_5 : PLift (rest 51 69 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_69 : Rows 51 69 70 := single (bind c_51_69_0.down (bind c_51_69_1.down (bind c_51_69_2.down (bind c_51_69_3.down (bind c_51_69_4.down c_51_69_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_71_0 : PLift (cut 51 71 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_71_1 : PLift (cut 51 71 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_71_2 : PLift (cut 51 71 12 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_71_3 : PLift (cut 51 71 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_71_4 : PLift (rest 51 71 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_71 : Rows 51 71 72 := single (bind c_51_71_0.down (bind c_51_71_1.down (bind c_51_71_2.down (bind c_51_71_3.down c_51_71_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_72_0 : PLift (cut 51 72 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_72_1 : PLift (cut 51 72 12 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_72_2 : PLift (rest 51 72 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_72 : Rows 51 72 73 := single (bind c_51_72_0.down (bind c_51_72_1.down c_51_72_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_76_0 : PLift (cut 51 76 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_76_1 : PLift (cut 51 76 12 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_76_2 : PLift (cut 51 76 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_76_3 : PLift (rest 51 76 27 = true) := ⟨completed (by decide +kernel)⟩
theorem r_51_76 : Rows 51 76 77 := single (bind c_51_76_0.down (bind c_51_76_1.down (bind c_51_76_2.down c_51_76_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_51_90 : PLift (many 51 90 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_51_90 : Rows 51 90 92 := block c_51_90.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_0 : PLift (many 52 0 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_0 : Rows 52 0 1 := block c_52_0.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_19_0 : PLift (cut 52 19 0 28 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_19_1 : PLift (rest 52 19 28 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_19 : Rows 52 19 20 := single (bind c_52_19_0.down c_52_19_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_20_0 : PLift (cut 52 20 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_20_1 : PLift (cut 52 20 10 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_20_2 : PLift (cut 52 20 24 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_20_3 : PLift (cut 52 20 36 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_20_4 : PLift (rest 52 20 43 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_20 : Rows 52 20 21 := single (bind c_52_20_0.down (bind c_52_20_1.down (bind c_52_20_2.down (bind c_52_20_3.down c_52_20_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_26_0 : PLift (cut 52 26 0 45 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_26_1 : PLift (rest 52 26 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_26 : Rows 52 26 27 := single (bind c_52_26_0.down c_52_26_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_69_0 : PLift (cut 52 69 0 22 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_69_1 : PLift (rest 52 69 22 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_69 : Rows 52 69 70 := single (bind c_52_69_0.down c_52_69_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_86_0 : PLift (cut 52 86 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_86_1 : PLift (cut 52 86 11 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_86_2 : PLift (rest 52 86 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_52_86 : Rows 52 86 87 := single (bind c_52_86_0.down (bind c_52_86_1.down c_52_86_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_52_95 : PLift (many 52 95 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_52_95 : Rows 52 95 96 := block c_52_95.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_0_0 : PLift (cut 53 0 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_0_1 : PLift (rest 53 0 15 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_0 : Rows 53 0 1 := single (bind c_53_0_0.down c_53_0_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_1_0 : PLift (cut 53 1 0 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_1_1 : PLift (cut 53 1 4 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_1_2 : PLift (cut 53 1 5 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_1_3 : PLift (rest 53 1 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_1 : Rows 53 1 2 := single (bind c_53_1_0.down (bind c_53_1_1.down (bind c_53_1_2.down c_53_1_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_3 : PLift (many 53 3 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_53_3 : Rows 53 3 4 := block c_53_3.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_20_0 : PLift (cut 53 20 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_20_1 : PLift (rest 53 20 18 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_20 : Rows 53 20 21 := single (bind c_53_20_0.down c_53_20_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_49_0 : PLift (cut 53 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_49_1 : PLift (cut 53 49 5 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_53_49_2 : PLift (rest 53 49 10 = true) := ⟨completed (by decide +kernel)⟩
theorem r_53_49 : Rows 53 49 50 := single (bind c_53_49_0.down (bind c_53_49_1.down c_53_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_22_0 : PLift (cut 54 22 0 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_22_1 : PLift (cut 54 22 16 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_22_2 : PLift (cut 54 22 21 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_22_3 : PLift (cut 54 22 32 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_22_4 : PLift (rest 54 22 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_22 : Rows 54 22 23 := single (bind c_54_22_0.down (bind c_54_22_1.down (bind c_54_22_2.down (bind c_54_22_3.down c_54_22_4.down))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_27_0 : PLift (cut 54 27 0 18 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_27_1 : PLift (cut 54 27 18 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_27_2 : PLift (rest 54 27 33 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_27 : Rows 54 27 28 := single (bind c_54_27_0.down (bind c_54_27_1.down c_54_27_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_29_0 : PLift (cut 54 29 0 26 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_29_1 : PLift (cut 54 29 26 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_29_2 : PLift (rest 54 29 40 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_29 : Rows 54 29 30 := single (bind c_54_29_0.down (bind c_54_29_1.down c_54_29_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_33_0 : PLift (cut 54 33 0 21 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_33_1 : PLift (cut 54 33 21 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_33_2 : PLift (cut 54 33 38 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_33_3 : PLift (rest 54 33 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_33 : Rows 54 33 34 := single (bind c_54_33_0.down (bind c_54_33_1.down (bind c_54_33_2.down c_54_33_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_56_0 : PLift (cut 54 56 0 19 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_56_1 : PLift (rest 54 56 19 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_56 : Rows 54 56 57 := single (bind c_54_56_0.down c_54_56_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_66_0 : PLift (cut 54 66 0 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_66_1 : PLift (cut 54 66 15 16 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_66_2 : PLift (rest 54 66 31 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_66 : Rows 54 66 67 := single (bind c_54_66_0.down (bind c_54_66_1.down c_54_66_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_68_0 : PLift (cut 54 68 0 12 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_68_1 : PLift (cut 54 68 12 14 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_68_2 : PLift (rest 54 68 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_68 : Rows 54 68 69 := single (bind c_54_68_0.down (bind c_54_68_1.down c_54_68_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_100 : PLift (many 54 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_54_100 : Rows 54 100 101 := block c_54_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_109_0 : PLift (cut 54 109 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_54_109_1 : PLift (rest 54 109 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_54_109 : Rows 54 109 110 := single (bind c_54_109_0.down c_54_109_1.down)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_0 : PLift (cut 55 3 0 17 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_1 : PLift (cut 55 3 17 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_2 : PLift (cut 55 3 28 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_3 : PLift (cut 55 3 29 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_4 : PLift (cut 55 3 31 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_3_5 : PLift (rest 55 3 35 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_3 : Rows 55 3 4 := single (bind c_55_3_0.down (bind c_55_3_1.down (bind c_55_3_2.down (bind c_55_3_3.down (bind c_55_3_4.down c_55_3_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_0 : PLift (cut 55 18 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_1 : PLift (cut 55 18 5 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_2 : PLift (cut 55 18 6 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_3 : PLift (cut 55 18 11 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_4 : PLift (cut 55 18 16 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_5 : PLift (cut 55 18 22 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_6 : PLift (cut 55 18 29 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_7 : PLift (cut 55 18 33 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_8 : PLift (cut 55 18 34 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_9 : PLift (cut 55 18 41 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_10 : PLift (cut 55 18 42 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_11 : PLift (cut 55 18 43 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_12 : PLift (cut 55 18 44 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_13 : PLift (cut 55 18 46 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_14 : PLift (cut 55 18 48 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_18_15 : PLift (rest 55 18 49 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_18 : Rows 55 18 19 := single (bind c_55_18_0.down (bind c_55_18_1.down (bind c_55_18_2.down (bind c_55_18_3.down (bind c_55_18_4.down (bind c_55_18_5.down (bind c_55_18_6.down (bind c_55_18_7.down (bind c_55_18_8.down (bind c_55_18_9.down (bind c_55_18_10.down (bind c_55_18_11.down (bind c_55_18_12.down (bind c_55_18_13.down (bind c_55_18_14.down c_55_18_15.down)))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_0 : PLift (cut 55 28 0 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_1 : PLift (cut 55 28 2 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_2 : PLift (cut 55 28 3 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_3 : PLift (cut 55 28 4 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_4 : PLift (cut 55 28 15 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_5 : PLift (cut 55 28 18 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_6 : PLift (cut 55 28 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_7 : PLift (cut 55 28 23 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_8 : PLift (cut 55 28 28 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_9 : PLift (cut 55 28 33 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_10 : PLift (cut 55 28 40 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_11 : PLift (cut 55 28 41 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_12 : PLift (cut 55 28 44 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_28_13 : PLift (rest 55 28 45 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_28 : Rows 55 28 29 := single (bind c_55_28_0.down (bind c_55_28_1.down (bind c_55_28_2.down (bind c_55_28_3.down (bind c_55_28_4.down (bind c_55_28_5.down (bind c_55_28_6.down (bind c_55_28_7.down (bind c_55_28_8.down (bind c_55_28_9.down (bind c_55_28_10.down (bind c_55_28_11.down (bind c_55_28_12.down c_55_28_13.down)))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_42 : PLift (many 55 42 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_42 : Rows 55 42 43 := block c_55_42.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_43_0 : PLift (cut 55 43 0 13 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_43_1 : PLift (cut 55 43 13 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_43_2 : PLift (cut 55 43 19 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_43_3 : PLift (rest 55 43 26 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_43 : Rows 55 43 44 := single (bind c_55_43_0.down (bind c_55_43_1.down (bind c_55_43_2.down c_55_43_3.down)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_0 : PLift (cut 55 55 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_1 : PLift (cut 55 55 5 15 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_2 : PLift (cut 55 55 20 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_3 : PLift (cut 55 55 22 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_4 : PLift (cut 55 55 23 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_55_5 : PLift (rest 55 55 29 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_55 : Rows 55 55 56 := single (bind c_55_55_0.down (bind c_55_55_1.down (bind c_55_55_2.down (bind c_55_55_3.down (bind c_55_55_4.down c_55_55_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_72 : PLift (many 55 72 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_72 : Rows 55 72 73 := block c_55_72.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_89_0 : PLift (cut 55 89 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_89_1 : PLift (cut 55 89 5 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_89_2 : PLift (rest 55 89 7 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_89 : Rows 55 89 90 := single (bind c_55_89_0.down (bind c_55_89_1.down c_55_89_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_97 : PLift (many 55 97 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_97 : Rows 55 97 99 := block c_55_97.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_100 : PLift (many 55 100 1 = true) := ⟨batched (by decide +kernel)⟩
theorem r_55_100 : Rows 55 100 101 := block c_55_100.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_103_0 : PLift (cut 55 103 0 8 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_103_1 : PLift (cut 55 103 8 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_55_103_2 : PLift (rest 55 103 12 = true) := ⟨completed (by decide +kernel)⟩
theorem r_55_103 : Rows 55 103 104 := single (bind c_55_103_0.down (bind c_55_103_1.down c_55_103_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_0 : PLift (cut 56 26 0 10 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_1 : PLift (cut 56 26 10 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_2 : PLift (cut 56 26 17 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_3 : PLift (cut 56 26 23 1 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_4 : PLift (cut 56 26 24 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_5 : PLift (cut 56 26 27 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_6 : PLift (cut 56 26 32 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_7 : PLift (cut 56 26 38 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_26_8 : PLift (rest 56 26 41 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_26 : Rows 56 26 27 := single (bind c_56_26_0.down (bind c_56_26_1.down (bind c_56_26_2.down (bind c_56_26_3.down (bind c_56_26_4.down (bind c_56_26_5.down (bind c_56_26_6.down (bind c_56_26_7.down c_56_26_8.down))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_0 : PLift (cut 56 46 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_1 : PLift (cut 56 46 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_2 : PLift (cut 56 46 10 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_3 : PLift (cut 56 46 13 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_4 : PLift (cut 56 46 15 7 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_5 : PLift (cut 56 46 22 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_46_6 : PLift (rest 56 46 24 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_46 : Rows 56 46 47 := single (bind c_56_46_0.down (bind c_56_46_1.down (bind c_56_46_2.down (bind c_56_46_3.down (bind c_56_46_4.down (bind c_56_46_5.down c_56_46_6.down))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_49_0 : PLift (cut 56 49 0 5 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_49_1 : PLift (cut 56 49 5 3 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_49_2 : PLift (rest 56 49 8 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_49 : Rows 56 49 50 := single (bind c_56_49_0.down (bind c_56_49_1.down c_56_49_2.down))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_0 : PLift (cut 56 50 0 6 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_1 : PLift (cut 56 50 6 4 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_2 : PLift (cut 56 50 10 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_3 : PLift (cut 56 50 12 2 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_4 : PLift (cut 56 50 14 9 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_50_5 : PLift (rest 56 50 23 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_50 : Rows 56 50 51 := single (bind c_56_50_0.down (bind c_56_50_1.down (bind c_56_50_2.down (bind c_56_50_3.down (bind c_56_50_4.down c_56_50_5.down)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_87 : PLift (many 56 87 2 = true) := ⟨batched (by decide +kernel)⟩
theorem r_56_87 : Rows 56 87 89 := block c_56_87.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_96_0 : PLift (cut 56 96 0 11 = true) := ⟨loaded (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private def c_56_96_1 : PLift (rest 56 96 11 = true) := ⟨completed (by decide +kernel)⟩
theorem r_56_96 : Rows 56 96 97 := single (bind c_56_96_0.down c_56_96_1.down)

end KThree.SupportBatch3
