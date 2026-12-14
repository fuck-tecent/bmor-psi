import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_442 : List (ℕ × List (List ℕ)) := [(907,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[4,1,2,3,0,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,3,4,6,5],[0,3,2,1,4,6,5],[4,1,2,3,0,6,5],[4,1,3,2,0,5,6],[4,2,1,3,0,5,6],[4,3,2,1,0,5,6],[0,2,3,1,4,6,5],[0,3,1,2,4,6,5],[4,2,3,1,0,5,6],[4,3,1,2,0,5,6],[4,1,3,2,0,6,5],[4,2,1,3,0,6,5],[4,3,2,1,0,6,5],[4,2,3,1,0,6,5],[4,3,1,2,0,6,5]]),(1023,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,4,2,3,1,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[3,1,2,0,4,5,6],[4,1,2,3,0,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,2,3,1,4,5,6],[0,2,4,3,1,5,6],[0,3,1,2,4,5,6],[0,3,2,4,1,5,6],[0,4,1,3,2,5,6],[0,4,2,1,3,5,6],[1,2,0,3,4,5,6],[1,3,2,0,4,5,6],[1,4,2,3,0,5,6],[2,0,1,3,4,5,6],[2,1,3,0,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_442 : PLift (∀ p ∈ batch_442, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_442 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_448 : List (ℕ × List (List ℕ)) := [(6735,[[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]),(7007,[[0,2,1,4,3,5,6]]),(8703,[[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6]]),(10591,[[1,0,3,2,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_448 : PLift (∀ p ∈ batch_448, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_448 false 0x7f 0 0 r_448 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_478 : PLift (C0SliceCovered 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 7 19) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 7 19 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_513 : PLift (C0SliceCovered 7 6539 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 0 20) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 6539 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 0 20 0x3 0 0 r_513 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_514 : PLift (C0SliceCovered 7 6539 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 20 45) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 6539 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 20 45 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_541 : PLift (C0SliceCovered 7 8847 [] 1 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8847 [] false 1 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_556 : PLift (C0SliceCovered 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_559 : PLift (C0SliceCovered 7 16415 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] 0 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16415 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] false 0 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_607 : PLift (C0SliceCovered 7 264587 [] 1 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 1 3 0x3f 0 0 r_607 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_609 : PLift (C0SliceCovered 7 264587 [] 5 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 5 7 0x1 0 0 r_609 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_613 : PLift (C0SliceCovered 7 266379 [[0,1,3,2,4,6,5],[0,2,1,3,5,4,6],[0,3,2,1,6,5,4],[0,2,3,1,5,6,4],[0,3,1,2,6,4,5]] 0 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 266379 [[0,1,3,2,4,6,5],[0,2,1,3,5,4,6],[0,3,2,1,6,5,4],[0,2,3,1,5,6,4],[0,3,1,2,6,4,5]] false 0 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_622 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 0 2 0x3fef 0x10 0 r_622 g_622 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_634 : PLift (C0SliceCovered 7 411743 [[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]] 0 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 411743 [[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]] false 0 6 0x3fffffffffffffffffffffffffffffffffffffffffff 0 0 r_634 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_652 : PLift (C0SliceCovered 7 532755 [[0,2,1,4,3,6,5]] 3 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532755 [[0,2,1,4,3,6,5]] false 3 8 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_673 : PLift (C0SliceCovered 7 536671 [[0,1,3,2,4,5,6]] 0 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 536671 [[0,1,3,2,4,5,6]] false 0 9 0x7fffffffffffbffffff9ffffffffffffffffffffff7ffffffffffffffffff 0x4000000600000000000000000000008000000000000000000 0 r_673 g_673 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_696 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 11 13) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 11 13 0xfffffffffffff 0 0 r_696 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_698 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 17 39) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 17 39 0xf 0 0 r_698 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_704 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 104 15 34) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 104 15 34 0x3efffffffffff5ffffffffffffffffffffffff 0x100000000000a000000000000000000000000 0 r_704 g_704 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_711 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 96 0 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 96 0 11 0xfffffbffff7ffffffff7efbfffffff7fffffffffffffff9ffffffefffffffffffeffffdfffffffffffbfffffafffffffffffffffbffff7ffffffffff 0x4000080000000000000000000800000000000000060000001000000000001000020000000000040000040000000000000004000080000000000 0x81040000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000 r_711 g_711 [(58,[0,2,9,1,3,4,10,5,12,6,8,11,7]),(61,[4,9,6,1,2,3,5,7,8,0,10,12,11]),(53,[4,9,2,6,1,3,5,7,8,0,10,12,11]),(64,[4,6,9,1,2,3,5,7,8,10,0,12,11])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_713 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 96 22 48) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 96 22 48 0x7ff7ffffbf7f 0x800004080 0 r_713 g_713 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_767 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 29 50) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 29 50 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_796 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 80 5 15) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 80 5 15 0x6ff9fffffffffbfffff 0x1006000000000400000 0 r_796 g_796 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_806 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 22 26) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 22 26 0x7fff 0 0 r_806 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_808 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 33 47) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 33 47 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
