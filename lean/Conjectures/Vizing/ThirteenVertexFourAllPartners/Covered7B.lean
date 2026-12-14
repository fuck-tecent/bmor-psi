import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part4
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part5
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part6
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part7
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part8
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part9
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part10
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part11
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part12
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part13
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part14
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Check7Part15

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_150 : PLift (SeedCov 7 532755) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 532755 [[0,2,1,4,3,6,5]]).length ≤ 52 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_651.down chk_652.down) (C0SliceCovered.join (by omega) (by omega) chk_653.down chk_654.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_151 : PLift (SeedCov 7 532999) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 532999 [[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]]).length ≤ 27 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_655.down chk_656.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_152 : PLift (SeedCov 7 533007) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 533007 [[0,2,1,3,4,5,6]]).length ≤ 63 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_657.down chk_658.down) (C0SliceCovered.join (by omega) (by omega) chk_659.down chk_660.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_153_sl0 : PLift (C0SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 533135 [[1,0,2,4,3,6,5]] 0 100 44 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_661.down chk_662.down) (C1SliceCovered.join (by omega) (by omega) chk_663.down chk_664.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_153 : PLift (SeedCov 7 533135) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 533135 [[1,0,2,4,3,6,5]]).length ≤ 45 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_153_sl0.down chk_665.down) (C0SliceCovered.join (by omega) (by omega) chk_666.down (C0SliceCovered.join (by omega) (by omega) chk_667.down chk_668.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_154 : PLift (SeedCov 7 534607) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 534607 []).length ≤ 76 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_669.down chk_670.down) (C0SliceCovered.join (by omega) (by omega) chk_671.down chk_672.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_155 : PLift (SeedCov 7 536671) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 536671 [[0,1,3,2,4,5,6]]).length ≤ 55 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_673.down chk_674.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_156 : PLift (SeedCov 7 540691) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]).length ≤ 43 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_675.down (C0SliceCovered.join (by omega) (by omega) chk_676.down chk_677.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_157 : PLift (SeedCov 7 540723) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 540723 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,4,6,5],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,2,1,0,4,5,6],[1,0,3,2,4,6,5],[1,3,0,2,4,6,5],[2,0,3,1,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,6,5]]).length ≤ 24 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_678.down chk_679.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_158 : PLift (SeedCov 7 657547) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 657547 [[1,0,4,5,2,3,6]]).length ≤ 48 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_680.down chk_681.down) (C0SliceCovered.join (by omega) (by omega) chk_682.down chk_683.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_159_sl0 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 665679 [[0,2,1,4,3,6,5]] 0 84 71 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_684.down chk_685.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_159_sl2 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 665679 [[0,2,1,4,3,6,5]] 2 82 67 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_687.down chk_688.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_159_sl4 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 4 5) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 665679 [[0,2,1,4,3,6,5]] 4 80 63 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_690.down chk_691.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_159 : PLift (SeedCov 7 665679) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 665679 [[0,2,1,4,3,6,5]]).length ≤ 39 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_159_sl0.down (C0SliceCovered.join (by omega) (by omega) chk_686.down seed_7_159_sl2.down)) (C0SliceCovered.join (by omega) (by omega) chk_689.down (C0SliceCovered.join (by omega) (by omega) seed_7_159_sl4.down chk_692.down))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_693.down (C0SliceCovered.join (by omega) (by omega) chk_694.down chk_695.down)) (C0SliceCovered.join (by omega) (by omega) chk_696.down (C0SliceCovered.join (by omega) (by omega) chk_697.down chk_698.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_160 : PLift (SeedCov 7 792651) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]]).length ≤ 23 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_699.down chk_700.down) (C0SliceCovered.join (by omega) (by omega) chk_701.down chk_702.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_161_sl0 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 0 104 34 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_703.down chk_704.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_161_sl2 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 3 100 69 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_706.down (C1SliceCovered.join (by omega) (by omega) chk_707.down chk_708.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_161_sl3 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 4 5) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 4 97 49 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_709.down chk_710.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_161_sl4 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 5 6) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 5 96 48 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_711.down (C1SliceCovered.join (by omega) (by omega) chk_712.down chk_713.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_161 : PLift (SeedCov 7 792971) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]]).length ≤ 35 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_161_sl0.down chk_705.down) (C0SliceCovered.join (by omega) (by omega) seed_7_161_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_7_161_sl3.down seed_7_161_sl4.down))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_714.down (C0SliceCovered.join (by omega) (by omega) chk_715.down chk_716.down)) (C0SliceCovered.join (by omega) (by omega) chk_717.down (C0SliceCovered.join (by omega) (by omega) chk_718.down chk_719.down))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_162 : PLift (SeedCov 7 1048715) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_720.down (C0SliceCovered.join (by omega) (by omega) chk_721.down chk_722.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_163 : PLift (SeedCov 7 1048719) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1048719 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]).length ≤ 40 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_723.down chk_724.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_164 : PLift (SeedCov 7 1048851) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]).length ≤ 43 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_725.down (C0SliceCovered.join (by omega) (by omega) chk_726.down chk_727.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_165 : PLift (SeedCov 7 1048863) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1048863 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]).length ≤ 47 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_728.down chk_729.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_166 : PLift (SeedCov 7 1048971) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1048971 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]).length ≤ 48 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_730.down chk_731.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_167 : PLift (SeedCov 7 1049091) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1049091 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]).length ≤ 25 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_732.down chk_733.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_169 : PLift (SeedCov 7 1049103) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]).length ≤ 49 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_734.down (C0SliceCovered.join (by omega) (by omega) chk_735.down chk_736.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_170 : PLift (SeedCov 7 1049231) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1049231 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]).length ≤ 39 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) chk_737.down chk_738.down)⟩

def seed_7_171 : PLift (SeedCov 7 1049363) := chk_739

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_174_sl1 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1053327 [[1,0,2,4,3,5,6]] 2 98 80 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_741.down chk_742.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_174 : PLift (SeedCov 7 1053327) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1053327 [[1,0,2,4,3,5,6]]).length ≤ 51 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_740.down (C0SliceCovered.join (by omega) (by omega) seed_7_174_sl1.down chk_743.down)) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_744.down chk_745.down) (C0SliceCovered.join (by omega) (by omega) chk_746.down chk_747.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_175_sl2 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1057163 [[0,2,1,3,4,5,6]] 3 100 84 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_750.down chk_751.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_175 : PLift (SeedCov 7 1057163) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1057163 [[0,2,1,3,4,5,6]]).length ≤ 65 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_748.down chk_749.down) (C0SliceCovered.join (by omega) (by omega) seed_7_175_sl2.down chk_752.down)) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_753.down chk_754.down) (C0SliceCovered.join (by omega) (by omega) chk_755.down chk_756.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_176_sl0 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1182091 [[0,2,1,3,4,6,5]] 0 104 49 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_757.down (C1SliceCovered.join (by omega) (by omega) chk_758.down chk_759.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_176_sl4 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 8 9) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1182091 [[0,2,1,3,4,6,5]] 8 88 68 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_763.down chk_764.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_176 : PLift (SeedCov 7 1182091) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1182091 [[0,2,1,3,4,6,5]]).length ≤ 50 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_176_sl0.down chk_760.down) (C0SliceCovered.join (by omega) (by omega) chk_761.down chk_762.down)) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_176_sl4.down chk_765.down) (C0SliceCovered.join (by omega) (by omega) chk_766.down chk_767.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl0 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 0 1) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 0 104 47 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_768.down chk_769.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl2 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 2 3) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 2 101 76 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_771.down chk_772.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl3 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 3 4) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 3 100 78 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_773.down chk_774.down) (C1SliceCovered.join (by omega) (by omega) chk_775.down (C1SliceCovered.join (by omega) (by omega) chk_776.down chk_777.down)))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl5 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 5 6) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 5 98 75 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_779.down chk_780.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl6 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 6 7) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 6 97 72 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_781.down chk_782.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl7 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 7 8) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 7 96 71 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_783.down (C1SliceCovered.join (by omega) (by omega) chk_784.down chk_785.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl9 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 9 10) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 9 84 37 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_787.down chk_788.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl11 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 11 12) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 11 82 63 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_790.down chk_791.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl12 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 12 13) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 12 81 61 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_792.down (C1SliceCovered.join (by omega) (by omega) chk_793.down chk_794.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl13 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 13 14) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 13 80 60 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) (C1SliceCovered.join (by omega) (by omega) chk_795.down chk_796.down) (C1SliceCovered.join (by omega) (by omega) chk_797.down chk_798.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl15 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 15 16) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 15 66 57 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_800.down (C1SliceCovered.join (by omega) (by omega) chk_801.down chk_802.down))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_177_sl16 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 16 17) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1313163 [[1,0,4,5,2,3,6]] 16 64 31 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_803.down chk_804.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_177 : PLift (SeedCov 7 1313163) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1313163 [[1,0,4,5,2,3,6]]).length ≤ 47 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl0.down chk_770.down) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl2.down (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl3.down chk_778.down))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl5.down seed_7_177_sl6.down) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl7.down (C0SliceCovered.join (by omega) (by omega) chk_786.down seed_7_177_sl9.down)))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_789.down seed_7_177_sl11.down) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl12.down (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl13.down chk_799.down))) (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl15.down (C0SliceCovered.join (by omega) (by omega) seed_7_177_sl16.down chk_805.down)) (C0SliceCovered.join (by omega) (by omega) chk_806.down (C0SliceCovered.join (by omega) (by omega) chk_807.down chk_808.down)))))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def seed_7_178_sl2 : PLift (C0SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 4 5) :=
  ⟨c0SliceCovered_of_c1Full (by omega) (by omega)
    (show checkC0ToC1Meta 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 4 100 57 = true by decide +kernel)
    (C1SliceCovered.join (by omega) (by omega) chk_811.down chk_812.down)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def seed_7_178 : PLift (SeedCov 7 1581331) :=
  ⟨seedCovered_of_fullSlice (by omega) (by decide +kernel)
    (show (validC0s 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]]).length ≤ 12 by decide +kernel)
    (C0SliceCovered.join (by omega) (by omega) (C0SliceCovered.join (by omega) (by omega) chk_809.down chk_810.down) (C0SliceCovered.join (by omega) (by omega) seed_7_178_sl2.down (C0SliceCovered.join (by omega) (by omega) chk_813.down chk_814.down)))⟩

end Vizing13
