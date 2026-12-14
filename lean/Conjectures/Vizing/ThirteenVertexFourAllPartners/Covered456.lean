import Conjectures.Vizing.ThirteenVertexFourAllPartners.Initial
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check4Part0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check4Part1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check4Part2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check4Part3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part4
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check5Part5
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part4
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part5
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part6
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part7
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part8
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check6Part9

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_4_0 : PLift (SeedCov 4 0) :=
  ⟨seedCovered_of_midMeta (by omega) (by omega)
    (show checkMidSeedMeta 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] 153 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_0.down chk_1.down) (MidRangeCovered.join chk_2.down (MidRangeCovered.join chk_3.down chk_4.down))) (MidRangeCovered.join (MidRangeCovered.join chk_5.down chk_6.down) (MidRangeCovered.join chk_7.down (MidRangeCovered.join chk_8.down chk_9.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_4_1 : PLift (SeedCov 4 1) :=
  ⟨seedCovered_of_midMeta (by omega) (by omega)
    (show checkMidSeedMeta 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] 744 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_10.down chk_11.down) (MidRangeCovered.join chk_12.down (MidRangeCovered.join chk_13.down chk_14.down))) (MidRangeCovered.join (MidRangeCovered.join chk_15.down chk_16.down) (MidRangeCovered.join chk_17.down (MidRangeCovered.join chk_18.down chk_19.down)))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_20.down chk_21.down) (MidRangeCovered.join chk_22.down (MidRangeCovered.join chk_23.down chk_24.down))) (MidRangeCovered.join (MidRangeCovered.join chk_25.down chk_26.down) (MidRangeCovered.join chk_27.down (MidRangeCovered.join chk_28.down chk_29.down))))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_30.down chk_31.down) (MidRangeCovered.join chk_32.down (MidRangeCovered.join chk_33.down chk_34.down))) (MidRangeCovered.join (MidRangeCovered.join chk_35.down chk_36.down) (MidRangeCovered.join chk_37.down (MidRangeCovered.join chk_38.down chk_39.down)))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_40.down chk_41.down) (MidRangeCovered.join chk_42.down (MidRangeCovered.join chk_43.down chk_44.down))) (MidRangeCovered.join (MidRangeCovered.join chk_45.down (MidRangeCovered.join chk_46.down chk_47.down)) (MidRangeCovered.join chk_48.down (MidRangeCovered.join chk_49.down chk_50.down)))))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_51.down chk_52.down) (MidRangeCovered.join chk_53.down (MidRangeCovered.join chk_54.down chk_55.down))) (MidRangeCovered.join (MidRangeCovered.join chk_56.down chk_57.down) (MidRangeCovered.join chk_58.down (MidRangeCovered.join chk_59.down chk_60.down)))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_61.down chk_62.down) (MidRangeCovered.join chk_63.down (MidRangeCovered.join chk_64.down chk_65.down))) (MidRangeCovered.join (MidRangeCovered.join chk_66.down (MidRangeCovered.join chk_67.down chk_68.down)) (MidRangeCovered.join chk_69.down (MidRangeCovered.join chk_70.down chk_71.down))))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_72.down chk_73.down) (MidRangeCovered.join chk_74.down (MidRangeCovered.join chk_75.down chk_76.down))) (MidRangeCovered.join (MidRangeCovered.join chk_77.down chk_78.down) (MidRangeCovered.join chk_79.down (MidRangeCovered.join chk_80.down chk_81.down)))) (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_82.down chk_83.down) (MidRangeCovered.join chk_84.down (MidRangeCovered.join chk_85.down chk_86.down))) (MidRangeCovered.join (MidRangeCovered.join chk_87.down (MidRangeCovered.join chk_88.down chk_89.down)) (MidRangeCovered.join chk_90.down (MidRangeCovered.join chk_91.down chk_92.down)))))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem sub_4 : (aTable 4).all (fun a => ([0] ++ [1]).contains a) = true := by decide +kernel

theorem cov_4 : ∀ a ∈ aTable 4, SeedCov 4 a := by
  intro a ha
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp sub_4 a ha)
  exact (list_cov_append (list_cov_single seed_4_0.down) (list_cov_single seed_4_1.down)) a hc

private def seed_5_0 : PLift (SeedCov 5 0) := chk_93

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_1_s0_c3 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5 541 = true by decide +kernel)
    (MidRangeCovered.join chk_97.down chk_98.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_1_sl0 : PLift (C0SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 0 26 15 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_94.down chk_95.down) (C1SliceCovered.join (by omega) (by omega) chk_96.down (C1SliceCovered.join (by omega) (by omega) seed_5_1_s0_c3.down chk_99.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_1_sl1 : PLift (C0SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 1 24 10 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_100.down chk_101.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_1 : PLift (SeedCov 5 1) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]]).length ≤ 8 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_5_1_sl0.down (C0SliceCovered.join (by omega) (by omega) seed_5_1_sl1.down chk_102.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_2_s0_c1 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2 1107 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_104.down chk_105.down) (MidRangeCovered.join chk_106.down chk_107.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_2_sl0 : PLift (C0SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 0 22 14 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_103.down (C1SliceCovered.join (by omega) (by omega) seed_5_2_s0_c1.down chk_108.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_2_sl1 : PLift (C0SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 1 21 18 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_109.down (C1SliceCovered.join (by omega) (by omega) chk_110.down chk_111.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_2_sl2 : PLift (C0SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 2 20 16 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_112.down (C1SliceCovered.join (by omega) (by omega) chk_113.down chk_114.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_2 : PLift (SeedCov 5 3) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]]).length ≤ 11 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_5_2_sl0.down seed_5_2_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_5_2_sl2.down chk_115.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_3_s0_c0 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1 593 = true by decide +kernel)
    (MidRangeCovered.join chk_116.down chk_117.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_3_s0_c1 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2 582 = true by decide +kernel)
    (MidRangeCovered.join chk_118.down chk_119.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_3_sl0 : PLift (C0SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 0 22 14 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_3_s0_c0.down seed_5_3_s0_c1.down) (C1SliceCovered.join (by omega) (by omega) chk_120.down chk_121.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_3_sl1 : PLift (C0SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 1 20 12 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_122.down chk_123.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_3 : PLift (SeedCov 5 7) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]]).length ≤ 7 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_5_3_sl0.down (C0SliceCovered.join (by omega) (by omega) seed_5_3_sl1.down chk_124.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s1_c0 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 18 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 18 0 1 388 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_126.down chk_127.down) (MidRangeCovered.join chk_128.down chk_129.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s1_c1 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 18 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 18 1 2 684 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_130.down chk_131.down) (MidRangeCovered.join chk_132.down (MidRangeCovered.join chk_133.down chk_134.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_sl1 : PLift (C0SliceCovered 5 19 [[1,0,3,2,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 19 [[1,0,3,2,4]] 1 18 17 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) seed_5_4_s1_c0.down (C1SliceCovered.join (by omega) (by omega) seed_5_4_s1_c1.down chk_135.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s2_c0 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 16 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 16 0 1 699 = true by decide +kernel)
    (MidRangeCovered.join chk_136.down (MidRangeCovered.join chk_137.down chk_138.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s2_c1 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 16 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 16 1 2 410 = true by decide +kernel)
    (MidRangeCovered.join chk_139.down chk_140.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_sl2 : PLift (C0SliceCovered 5 19 [[1,0,3,2,4]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 19 [[1,0,3,2,4]] 2 16 10 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) seed_5_4_s2_c0.down (C1SliceCovered.join (by omega) (by omega) seed_5_4_s2_c1.down chk_141.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s3_c0 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 14 0 1 2848 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_142.down chk_143.down) (MidRangeCovered.join chk_144.down chk_145.down)) (MidRangeCovered.join (MidRangeCovered.join chk_146.down chk_147.down) (MidRangeCovered.join chk_148.down (MidRangeCovered.join chk_149.down chk_150.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s3_c1 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 14 1 2 2486 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_151.down chk_152.down) (MidRangeCovered.join chk_153.down chk_154.down)) (MidRangeCovered.join (MidRangeCovered.join chk_155.down chk_156.down) (MidRangeCovered.join chk_157.down chk_158.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s3_c2 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 14 2 3 632 = true by decide +kernel)
    (MidRangeCovered.join chk_159.down chk_160.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s3_c3 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 14 3 4 550 = true by decide +kernel)
    (MidRangeCovered.join chk_161.down chk_162.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_s3_c4 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 4 5) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 19 [[1,0,3,2,4]] 14 4 5 498 = true by decide +kernel)
    (MidRangeCovered.join chk_163.down chk_164.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4_sl3 : PLift (C0SliceCovered 5 19 [[1,0,3,2,4]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 19 [[1,0,3,2,4]] 3 14 15 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_4_s3_c0.down (C1SliceCovered.join (by omega) (by omega) seed_5_4_s3_c1.down seed_5_4_s3_c2.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_4_s3_c3.down seed_5_4_s3_c4.down) (C1SliceCovered.join (by omega) (by omega) chk_165.down chk_166.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_4 : PLift (SeedCov 5 19) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 19 [[1,0,3,2,4]]).length ≤ 12 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_125.down seed_5_4_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_5_4_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_5_4_sl3.down chk_167.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s0_c0 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1 1226 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_168.down chk_169.down) (MidRangeCovered.join chk_170.down chk_171.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s0_c1 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2 1050 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_172.down chk_173.down) (MidRangeCovered.join chk_174.down chk_175.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s0_c2 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3 1524 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_176.down chk_177.down) (MidRangeCovered.join chk_178.down (MidRangeCovered.join chk_179.down chk_180.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s0_c3 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4 1892 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_181.down (MidRangeCovered.join chk_182.down chk_183.down)) (MidRangeCovered.join (MidRangeCovered.join chk_184.down chk_185.down) (MidRangeCovered.join chk_186.down chk_187.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_sl0 : PLift (C0SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 0 26 12 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_5_s0_c0.down seed_5_5_s0_c1.down) (C1SliceCovered.join (by omega) (by omega) seed_5_5_s0_c2.down (C1SliceCovered.join (by omega) (by omega) seed_5_5_s0_c3.down chk_188.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s1_c0 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1 1346 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_189.down chk_190.down) (MidRangeCovered.join chk_191.down (MidRangeCovered.join chk_192.down chk_193.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s1_c1 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2 993 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_194.down chk_195.down) (MidRangeCovered.join chk_196.down chk_197.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_s1_c2 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3 715 = true by decide +kernel)
    (MidRangeCovered.join chk_198.down (MidRangeCovered.join chk_199.down chk_200.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_sl1 : PLift (C0SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 1 24 14 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_5_s1_c0.down seed_5_5_s1_c1.down) (C1SliceCovered.join (by omega) (by omega) seed_5_5_s1_c2.down chk_201.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5_sl3 : PLift (C0SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 3 14 11 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_203.down chk_204.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_5 : PLift (SeedCov 5 33) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]]).length ≤ 8 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_5_5_sl0.down seed_5_5_sl1.down) (C0SliceCovered.join (by omega) (by omega) chk_202.down (C0SliceCovered.join (by omega) (by omega) seed_5_5_sl3.down chk_205.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s0_c0 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1 1507 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_206.down chk_207.down) (MidRangeCovered.join chk_208.down (MidRangeCovered.join chk_209.down chk_210.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s0_c1 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2 1253 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_211.down chk_212.down) (MidRangeCovered.join chk_213.down chk_214.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s0_c2 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3 413 = true by decide +kernel)
    (MidRangeCovered.join chk_215.down chk_216.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_sl0 : PLift (C0SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 0 16 6 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_6_s0_c0.down seed_5_6_s0_c1.down) (C1SliceCovered.join (by omega) (by omega) seed_5_6_s0_c2.down chk_217.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s1_c0 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1 2929 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_218.down chk_219.down) (MidRangeCovered.join chk_220.down (MidRangeCovered.join chk_221.down chk_222.down))) (MidRangeCovered.join (MidRangeCovered.join chk_223.down chk_224.down) (MidRangeCovered.join chk_225.down (MidRangeCovered.join chk_226.down chk_227.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s1_c1 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2 1627 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join chk_228.down (MidRangeCovered.join chk_229.down chk_230.down)) (MidRangeCovered.join chk_231.down (MidRangeCovered.join chk_232.down chk_233.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s1_c2 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3 2247 = true by decide +kernel)
    (MidRangeCovered.join (MidRangeCovered.join (MidRangeCovered.join chk_234.down chk_235.down) (MidRangeCovered.join chk_236.down chk_237.down)) (MidRangeCovered.join (MidRangeCovered.join chk_238.down chk_239.down) (MidRangeCovered.join chk_240.down chk_241.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s1_c3 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4 728 = true by decide +kernel)
    (MidRangeCovered.join chk_242.down (MidRangeCovered.join chk_243.down chk_244.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s1_c4 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5 411 = true by decide +kernel)
    (MidRangeCovered.join chk_245.down chk_246.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_sl1 : PLift (C0SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 1 14 11 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_6_s1_c0.down (C1SliceCovered.join (by omega) (by omega) seed_5_6_s1_c1.down seed_5_6_s1_c2.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_6_s1_c3.down seed_5_6_s1_c4.down) (C1SliceCovered.join (by omega) (by omega) chk_247.down chk_248.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s2_c0 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1 768 = true by decide +kernel)
    (MidRangeCovered.join chk_249.down (MidRangeCovered.join chk_250.down chk_251.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_s2_c1 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2 335 = true by decide +kernel)
    (MidRangeCovered.join chk_252.down chk_253.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6_sl2 : PLift (C0SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 2 12 7 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_5_6_s2_c0.down seed_5_6_s2_c1.down) (C1SliceCovered.join (by omega) (by omega) chk_254.down chk_255.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_5_6 : PLift (SeedCov 5 51) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]]).length ≤ 6 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_5_6_sl0.down seed_5_6_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_5_6_sl2.down chk_256.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem sub_5 : (aTable 5).all (fun a => (([0] ++ ([1] ++ [3])) ++ (([7] ++ [19]) ++ ([33] ++ [51]))).contains a) = true := by decide +kernel

theorem cov_5 : ∀ a ∈ aTable 5, SeedCov 5 a := by
  intro a ha
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp sub_5 a ha)
  exact (list_cov_append (list_cov_append (list_cov_single seed_5_0.down) (list_cov_append (list_cov_single seed_5_1.down) (list_cov_single seed_5_2.down))) (list_cov_append (list_cov_append (list_cov_single seed_5_3.down) (list_cov_single seed_5_4.down)) (list_cov_append (list_cov_single seed_5_5.down) (list_cov_single seed_5_6.down)))) a hc

private def seed_6_0 : PLift (SeedCov 6 0) := chk_257

private def seed_6_1 : PLift (SeedCov 6 1) := chk_258

private def seed_6_2 : PLift (SeedCov 6 3) := chk_259

private def seed_6_3 : PLift (SeedCov 6 7) := chk_260

private def seed_6_4 : PLift (SeedCov 6 11) := chk_261

private def seed_6_5 : PLift (SeedCov 6 15) := chk_262

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_6_sl1 : PLift (C0SliceCovered 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 1 50 31 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_264.down chk_265.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_6 : PLift (SeedCov 6 19) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]]).length ≤ 22 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_263.down (C0SliceCovered.join (by omega) (by omega) seed_6_6_sl1.down chk_266.down))⟩

private def seed_6_7 : PLift (SeedCov 6 31) := chk_267

private def seed_6_8 : PLift (SeedCov 6 33) := chk_268

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_9_sl0 : PLift (C0SliceCovered 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 0 48 11 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_269.down chk_270.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_9 : PLift (SeedCov 6 51) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]]).length ≤ 12 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_6_9_sl0.down chk_271.down)⟩

private def seed_6_10 : PLift (SeedCov 6 63) := chk_272

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_11_sl1 : PLift (C0SliceCovered 6 139 [[0,1,3,2,4,5]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 139 [[0,1,3,2,4,5]] 1 42 38 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_274.down chk_275.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_11 : PLift (SeedCov 6 139) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 139 [[0,1,3,2,4,5]]).length ≤ 31 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_273.down seed_6_11_sl1.down) (C0SliceCovered.join (by omega) (by omega) chk_276.down chk_277.down))⟩

private def seed_6_12 : PLift (SeedCov 6 143) := chk_278

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13_s1_c3 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 275 [[0,2,1,4,3,5]] 50 3 4 6110 = true by decide +kernel)
    (MidRangeCovered.join chk_283.down chk_284.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13_s1_c5 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 5 6) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 275 [[0,2,1,4,3,5]] 50 5 6 6215 = true by decide +kernel)
    (MidRangeCovered.join chk_286.down chk_287.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13_sl1 : PLift (C0SliceCovered 6 275 [[0,2,1,4,3,5]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 275 [[0,2,1,4,3,5]] 1 50 42 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_280.down (C1SliceCovered.join (by omega) (by omega) chk_281.down chk_282.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_6_13_s1_c3.down chk_285.down) (C1SliceCovered.join (by omega) (by omega) seed_6_13_s1_c5.down chk_288.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13_sl2 : PLift (C0SliceCovered 6 275 [[0,2,1,4,3,5]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 275 [[0,2,1,4,3,5]] 2 49 40 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_289.down chk_290.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13_sl3 : PLift (C0SliceCovered 6 275 [[0,2,1,4,3,5]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 275 [[0,2,1,4,3,5]] 3 48 40 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_291.down chk_292.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_13 : PLift (SeedCov 6 275) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 275 [[0,2,1,4,3,5]]).length ≤ 29 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_279.down seed_6_13_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_6_13_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_6_13_sl3.down chk_293.down)))⟩

private def seed_6_14 : PLift (SeedCov 6 287) := chk_294

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_s0_c0 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 0 1) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 395 [[0,2,1,3,4,5]] 40 0 1 7554 = true by decide +kernel)
    (MidRangeCovered.join chk_295.down chk_296.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_s0_c2 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 395 [[0,2,1,3,4,5]] 40 2 3 5844 = true by decide +kernel)
    (MidRangeCovered.join chk_298.down chk_299.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_s0_c3 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 395 [[0,2,1,3,4,5]] 40 3 4 10189 = true by decide +kernel)
    (MidRangeCovered.join chk_300.down (MidRangeCovered.join chk_301.down chk_302.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_s0_c4 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 4 5) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 395 [[0,2,1,3,4,5]] 40 4 5 11997 = true by decide +kernel)
    (MidRangeCovered.join chk_303.down (MidRangeCovered.join chk_304.down chk_305.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_s0_c5 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 5 6) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 395 [[0,2,1,3,4,5]] 40 5 6 6437 = true by decide +kernel)
    (MidRangeCovered.join chk_306.down chk_307.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15_sl0 : PLift (C0SliceCovered 6 395 [[0,2,1,3,4,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 395 [[0,2,1,3,4,5]] 0 40 29 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_6_15_s0_c0.down (C1SliceCovered.join (by omega) (by omega) chk_297.down seed_6_15_s0_c2.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_6_15_s0_c3.down seed_6_15_s0_c4.down) (C1SliceCovered.join (by omega) (by omega) seed_6_15_s0_c5.down chk_308.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_15 : PLift (SeedCov 6 395) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 395 [[0,2,1,3,4,5]]).length ≤ 30 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_6_15_sl0.down chk_309.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_16_sl2 : PLift (C0SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 2 52 43 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_312.down chk_313.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_16 : PLift (SeedCov 6 515) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]]).length ≤ 27 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_310.down chk_311.down) (C0SliceCovered.join (by omega) (by omega) seed_6_16_sl2.down chk_314.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_17_sl0 : PLift (C0SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 0 54 31 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_315.down chk_316.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_17_sl1 : PLift (C0SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 1 52 31 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_317.down chk_318.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_17 : PLift (SeedCov 6 519) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]]).length ≤ 17 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_6_17_sl0.down (C0SliceCovered.join (by omega) (by omega) seed_6_17_sl1.down chk_319.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_18_sl1 : PLift (C0SliceCovered 6 527 [[0,2,1,3,4,5]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 527 [[0,2,1,3,4,5]] 1 44 38 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_321.down chk_322.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_18 : PLift (SeedCov 6 527) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 527 [[0,2,1,3,4,5]]).length ≤ 31 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_320.down seed_6_18_sl1.down) (C0SliceCovered.join (by omega) (by omega) chk_323.down (C0SliceCovered.join (by omega) (by omega) chk_324.down chk_325.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_19_s0_c2 : PLift (C1SliceCovered 6 655 [[1,0,2,4,3,5]] 36 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 655 [[1,0,2,4,3,5]] 36 2 3 10572 = true by decide +kernel)
    (MidRangeCovered.join chk_328.down (MidRangeCovered.join chk_329.down chk_330.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_19_sl0 : PLift (C0SliceCovered 6 655 [[1,0,2,4,3,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 655 [[1,0,2,4,3,5]] 0 36 22 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_326.down chk_327.down) (C1SliceCovered.join (by omega) (by omega) seed_6_19_s0_c2.down chk_331.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_19 : PLift (SeedCov 6 655) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 655 [[1,0,2,4,3,5]]).length ≤ 23 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_6_19_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_332.down chk_333.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20_s0_c1 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2 2857 = true by decide +kernel)
    (MidRangeCovered.join chk_335.down chk_336.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20_s0_c2 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3 5469 = true by decide +kernel)
    (MidRangeCovered.join chk_337.down chk_338.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20_s0_c4 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5 6460 = true by decide +kernel)
    (MidRangeCovered.join chk_340.down chk_341.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20_sl0 : PLift (C0SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 0 50 24 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_334.down (C1SliceCovered.join (by omega) (by omega) seed_6_20_s0_c1.down seed_6_20_s0_c2.down)) (C1SliceCovered.join (by omega) (by omega) chk_339.down (C1SliceCovered.join (by omega) (by omega) seed_6_20_s0_c4.down chk_342.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20_sl1 : PLift (C0SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 1 48 22 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_343.down chk_344.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_20 : PLift (SeedCov 6 787) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]]).length ≤ 10 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) seed_6_20_sl0.down (C0SliceCovered.join (by omega) (by omega) seed_6_20_sl1.down chk_345.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_21 : PLift (SeedCov 6 799) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 799 [[0,1,3,2,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5]]).length ≤ 19 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_346.down chk_347.down)⟩

private def seed_6_22 : PLift (SeedCov 6 907) := chk_348

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23_sl0 : PLift (C0SliceCovered 6 4235 [[0,2,1,3,5,4]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 4235 [[0,2,1,3,5,4]] 0 43 34 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_349.down chk_350.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23_s1_c2 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 4235 [[0,2,1,3,5,4]] 42 2 3 3968 = true by decide +kernel)
    (MidRangeCovered.join chk_353.down chk_354.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23_sl1 : PLift (C0SliceCovered 6 4235 [[0,2,1,3,5,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 4235 [[0,2,1,3,5,4]] 1 42 36 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_351.down chk_352.down) (C1SliceCovered.join (by omega) (by omega) seed_6_23_s1_c2.down chk_355.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_356.down chk_357.down) (C1SliceCovered.join (by omega) (by omega) chk_358.down (C1SliceCovered.join (by omega) (by omega) chk_359.down chk_360.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23_sl2 : PLift (C0SliceCovered 6 4235 [[0,2,1,3,5,4]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 4235 [[0,2,1,3,5,4]] 2 41 34 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_361.down (C1SliceCovered.join (by omega) (by omega) chk_362.down chk_363.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23_sl3 : PLift (C0SliceCovered 6 4235 [[0,2,1,3,5,4]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 4235 [[0,2,1,3,5,4]] 3 40 33 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_364.down (C1SliceCovered.join (by omega) (by omega) chk_365.down chk_366.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_23 : PLift (SeedCov 6 4235) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 4235 [[0,2,1,3,5,4]]).length ≤ 24 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_6_23_sl0.down seed_6_23_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_6_23_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_6_23_sl3.down chk_367.down)))⟩

private def seed_6_24 : PLift (SeedCov 6 4239) := chk_368

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl1 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 1 50 31 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_370.down chk_371.down) (C1SliceCovered.join (by omega) (by omega) chk_372.down chk_373.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl2 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 2 48 19 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_374.down chk_375.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl3 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 3 46 38 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_376.down chk_377.down) (C1SliceCovered.join (by omega) (by omega) chk_378.down chk_379.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_380.down chk_381.down) (C1SliceCovered.join (by omega) (by omega) chk_382.down chk_383.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl4 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 4 5) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 4 44 23 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_384.down (C1SliceCovered.join (by omega) (by omega) chk_385.down chk_386.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_387.down chk_388.down) (C1SliceCovered.join (by omega) (by omega) chk_389.down chk_390.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl5 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 5 6) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 5 43 35 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_391.down chk_392.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl6 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 6 7) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 6 42 34 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_393.down chk_394.down) (C1SliceCovered.join (by omega) (by omega) chk_395.down (C1SliceCovered.join (by omega) (by omega) chk_396.down chk_397.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25_sl7 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 7 8) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 7 41 30 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_398.down (C1SliceCovered.join (by omega) (by omega) chk_399.down chk_400.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_25 : PLift (SeedCov 6 16403) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]]).length ≤ 21 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_369.down seed_6_25_sl1.down) (C0SliceCovered.join (by omega) (by omega) seed_6_25_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_6_25_sl3.down seed_6_25_sl4.down))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_6_25_sl5.down seed_6_25_sl6.down) (C0SliceCovered.join (by omega) (by omega) seed_6_25_sl7.down (C0SliceCovered.join (by omega) (by omega) chk_401.down chk_402.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_26 : PLift (SeedCov 6 16417) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 16417 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,4,2,3],[0,1,5,4,3,2],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[4,5,2,3,0,1],[4,5,2,3,1,0],[5,4,2,3,0,1],[5,4,2,3,1,0],[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,4,5,3,2],[1,0,5,4,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4]]).length ≤ 7 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_403.down chk_404.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_sl0 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 0 48 11 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_405.down chk_406.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_sl1 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 1 2) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 1 46 28 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_407.down chk_408.down) (C1SliceCovered.join (by omega) (by omega) chk_409.down chk_410.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_411.down chk_412.down) (C1SliceCovered.join (by omega) (by omega) chk_413.down chk_414.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_s2_c1 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3 6040 = true by decide +kernel)
    (MidRangeCovered.join chk_416.down chk_417.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_s2_c2 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4 5789 = true by decide +kernel)
    (MidRangeCovered.join chk_418.down chk_419.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_s2_c4 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6) :=
  ⟨c1SliceCovered_of_midMeta (by omega) (by omega)
    (show checkMidC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6 5273 = true by decide +kernel)
    (MidRangeCovered.join chk_421.down chk_422.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_sl2 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 2 44 22 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_415.down seed_6_27_s2_c1.down) (C1SliceCovered.join (by omega) (by omega) seed_6_27_s2_c2.down chk_420.down)) (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) seed_6_27_s2_c4.down chk_423.down) (C1SliceCovered.join (by omega) (by omega) chk_424.down chk_425.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_sl3 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 3 41 17 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_426.down (C1SliceCovered.join (by omega) (by omega) chk_427.down chk_428.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27_sl4 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 4 5) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 4 40 19 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_429.down chk_430.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_6_27 : PLift (SeedCov 6 16435) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]]).length ≤ 11 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_6_27_sl0.down (C0SliceCovered.join (by omega) (by omega) seed_6_27_sl1.down seed_6_27_sl2.down)) (C0SliceCovered.join (by omega) (by omega) seed_6_27_sl3.down (C0SliceCovered.join (by omega) (by omega) seed_6_27_sl4.down chk_431.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem sub_6 : (aTable 6).all (fun a => (((([0] ++ ([1] ++ [3])) ++ (([7] ++ [11]) ++ ([15] ++ [19]))) ++ (([31] ++ ([33] ++ [51])) ++ (([63] ++ [139]) ++ ([143] ++ [275])))) ++ ((([287] ++ ([395] ++ [515])) ++ (([519] ++ [527]) ++ ([655] ++ [787]))) ++ (([799] ++ ([907] ++ [4235])) ++ (([4239] ++ [16403]) ++ ([16417] ++ [16435]))))).contains a) = true := by decide +kernel

theorem cov_6 : ∀ a ∈ aTable 6, SeedCov 6 a := by
  intro a ha
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp sub_6 a ha)
  exact (list_cov_append (list_cov_append (list_cov_append (list_cov_append (list_cov_single seed_6_0.down) (list_cov_append (list_cov_single seed_6_1.down) (list_cov_single seed_6_2.down))) (list_cov_append (list_cov_append (list_cov_single seed_6_3.down) (list_cov_single seed_6_4.down)) (list_cov_append (list_cov_single seed_6_5.down) (list_cov_single seed_6_6.down)))) (list_cov_append (list_cov_append (list_cov_single seed_6_7.down) (list_cov_append (list_cov_single seed_6_8.down) (list_cov_single seed_6_9.down))) (list_cov_append (list_cov_append (list_cov_single seed_6_10.down) (list_cov_single seed_6_11.down)) (list_cov_append (list_cov_single seed_6_12.down) (list_cov_single seed_6_13.down))))) (list_cov_append (list_cov_append (list_cov_append (list_cov_single seed_6_14.down) (list_cov_append (list_cov_single seed_6_15.down) (list_cov_single seed_6_16.down))) (list_cov_append (list_cov_append (list_cov_single seed_6_17.down) (list_cov_single seed_6_18.down)) (list_cov_append (list_cov_single seed_6_19.down) (list_cov_single seed_6_20.down)))) (list_cov_append (list_cov_append (list_cov_single seed_6_21.down) (list_cov_append (list_cov_single seed_6_22.down) (list_cov_single seed_6_23.down))) (list_cov_append (list_cov_append (list_cov_single seed_6_24.down) (list_cov_single seed_6_25.down)) (list_cov_append (list_cov_single seed_6_26.down) (list_cov_single seed_6_27.down)))))) a hc

end Vizing13
