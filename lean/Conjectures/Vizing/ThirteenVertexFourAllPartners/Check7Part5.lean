import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_462 : List (ℕ × List (List ℕ)) := [(133195,[[0,1,2,4,3,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_462 : PLift (∀ p ∈ batch_462, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_462 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_482 : PLift (C0SliceCovered 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_498 : PLift (C0SliceCovered 7 655 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 10 39) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 655 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 10 39 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_532 : PLift (C0SliceCovered 7 8587 [[0,2,1,3,4,5,6]] 12 28) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8587 [[0,2,1,3,4,5,6]] false 12 28 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_536 : PLift (C0SliceCovered 7 8711 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,3,5,4,6],[2,1,0,3,5,4,6],[1,2,0,3,5,4,6],[2,0,1,3,5,4,6]] 0 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8711 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,3,5,4,6],[2,1,0,3,5,4,6],[1,2,0,3,5,4,6],[2,0,1,3,5,4,6]] false 0 6 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_565 : PLift (C0SliceCovered 7 16523 [[0,1,3,2,4,5,6]] 4 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16523 [[0,1,3,2,4,5,6]] false 4 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_567 : PLift (C0SliceCovered 7 16523 [[0,1,3,2,4,5,6]] 20 67) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16523 [[0,1,3,2,4,5,6]] false 20 67 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_570 : PLift (C0SliceCovered 7 16671 [[1,0,2,3,4,5,6]] 23 65) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16671 [[1,0,2,3,4,5,6]] false 23 65 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_594 : PLift (C0SliceCovered 7 133259 [[0,1,2,3,5,4,6]] 0 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 133259 [[0,1,2,3,5,4,6]] false 0 6 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_598 : PLift (C1SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 104 14 26) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 133515 [[0,2,1,3,4,6,5]] false 104 14 26 0x3 0 0 r_598 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_601 : PLift (C0SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 15 51) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 133515 [[0,2,1,3,4,6,5]] false 15 51 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_602 : PLift (SeedCov 7 141391) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 141391 [] false 0x1ffff7 0x8 0 r_602 g_602 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_605 : PLift (C1SliceCovered 7 264587 [] 104 0 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 264587 [] false 104 0 12 0xf 0 0 r_605 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_621 : PLift (C0SliceCovered 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 7 44) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 7 44 0x1ffffffff 0 0 r_621 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_627 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 100 22 78) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 100 22 78 0x1 0 0 r_627 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_633 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 11 54) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 11 54 0x7 0 0 r_633 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_642 : PLift (C0SliceCovered 7 528523 [] 30 91) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 30 91 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_648 : PLift (C0SliceCovered 7 532623 [[1,0,2,4,3,6,5]] 3 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532623 [[1,0,2,4,3,6,5]] false 3 4 0xff 0 0 r_648 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_669 : PLift (C0SliceCovered 7 534607 [] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 534607 [] false 0 2 0x7fcffffffdffff 0x300000000000 0x20000 r_669 g_669 [(193,[2,0,1,10,7,3,6,4,8,5,11,12,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_758 : PLift (C1SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 104 13 19) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1182091 [[0,2,1,3,4,6,5]] false 104 13 19 0x1ffffffffffdfffffffbbffbfffffff 0x20000000440040000000 0 r_758 g_758 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_765 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 9 16) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 9 16 0x7ffffffffffffffdfff 0x2000 0 r_765 g_765 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_777 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 100 61 78) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 100 61 78 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_794 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 81 24 61) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 81 24 61 0xfff 0 0 r_794 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_807 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 26 33) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 26 33 0x1ff 0 0 r_807 #[] [] = true by decide +kernel)⟩

end Vizing13
