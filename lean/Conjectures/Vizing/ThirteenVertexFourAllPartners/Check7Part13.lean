import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_449 : List (ℕ × List (List ℕ)) := [(10831,[[0,3,4,1,2,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_449 : PLift (∀ p ∈ batch_449, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_449 false 0x3f 0 0 r_449 #[] [] = true by decide +kernel)⟩

def batch_460 : List (ℕ × List (List ℕ)) := [(28767,[[0,1,3,2,4,5,6]]),(28895,[[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[1,0,2,3,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[1,0,2,4,3,5,6],[1,0,3,2,4,5,6],[1,0,4,3,2,5,6],[1,0,3,4,2,5,6],[1,0,4,2,3,5,6]]),(28927,[[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6],[2,3,0,1,5,4,6],[2,3,1,0,5,4,6],[3,2,0,1,5,4,6],[3,2,1,0,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_460 : PLift (∀ p ∈ batch_460, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_460 false 0x1fffffffffffffffffbffffffffffffffffffbffffffffff 0x400000000000000000040000000000 0 r_460 g_460 [] = true by decide +kernel)⟩

def batch_464 : List (ℕ × List (List ℕ)) := [(149599,[[1,0,2,3,5,4,6]]),(264543,[]),(266335,[[0,1,3,2,4,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_464 : PLift (∀ p ∈ batch_464, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_464 false 0x7ffffff 0 0 r_464 #[] [] = true by decide +kernel)⟩

def batch_467 : List (ℕ × List (List ℕ)) := [(532559,[[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_467 : PLift (∀ p ∈ batch_467, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_467 false 0x3 0 0 r_467 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_531 : PLift (C0SliceCovered 7 8587 [[0,2,1,3,4,5,6]] 5 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8587 [[0,2,1,3,4,5,6]] false 5 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_539 : PLift (C0SliceCovered 7 8719 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 12 46) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8719 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 12 46 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_548 : PLift (C0SliceCovered 7 10635 [[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,5,4,3,2,6]] 19 31) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 10635 [[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,5,4,3,2,6]] false 19 31 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_550 : PLift (C0SliceCovered 7 12943 [[0,2,1,3,5,4,6]] 2 48) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 12943 [[0,2,1,3,5,4,6]] false 2 48 0xffffffffffffff 0 0 r_550 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_558 : PLift (C0SliceCovered 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] 9 44) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] false 9 44 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_560 : PLift (C0SliceCovered 7 16415 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] 10 37) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16415 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] false 10 37 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_561 : PLift (C0SliceCovered 7 16435 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,5,4,6],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,5,4,6],[3,2,1,0,4,5,6],[1,0,3,2,5,4,6],[1,3,0,2,5,4,6],[2,0,3,1,5,4,6],[2,3,0,1,5,4,6],[3,2,1,0,5,4,6]] 0 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16435 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,5,4,6],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,5,4,6],[3,2,1,0,4,5,6],[1,0,3,2,5,4,6],[1,3,0,2,5,4,6],[2,0,3,1,5,4,6],[2,3,0,1,5,4,6],[3,2,1,0,5,4,6]] false 0 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_586 : PLift (SeedCov 7 24851) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 24851 [[0,2,1,4,3,5,6],[3,1,5,0,4,2,6],[4,5,2,3,0,1,6],[1,0,3,2,5,4,6],[1,3,0,5,2,4,6],[2,0,4,1,5,3,6],[2,4,0,5,1,3,6],[3,5,1,4,0,2,6],[4,2,5,0,3,1,6],[5,3,4,1,2,0,6],[5,4,3,2,1,0,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_610 : PLift (C0SliceCovered 7 264587 [] 7 15) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 7 15 0x7 0 0 r_610 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_616 : PLift (C0SliceCovered 7 266383 [[0,2,1,3,5,4,6]] 11 52) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 266383 [[0,2,1,3,5,4,6]] false 11 52 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_624 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 104 27 84) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 104 27 84 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_671 : PLift (C0SliceCovered 7 534607 [] 7 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 534607 [] false 7 11 0xfff7ffffffffffffffffffff 0x800000000000000000000 0 r_671 g_671 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_675 : PLift (C0SliceCovered 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_694 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 9 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 9 10 0x3fdfeffffffffff7bfff79eefffffffdf 0x840008410000000020 0x2010000000000000000201000000000 r_694 g_694 [(58,[0,2,1,4,3,6,5,10,11,7,8,9,12]),(171,[0,2,1,4,3,6,5,8,9,10,7,11,12]),(77,[0,2,1,4,3,6,5,9,10,7,8,11,12]),(57,[0,1,2,3,4,5,6,7,8,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_739 : PLift (SeedCov 7 1049363) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 1049363 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[1,0,3,2,4,5,6],[2,4,0,3,1,5,6],[3,1,4,0,2,5,6],[4,3,2,1,0,5,6],[1,3,0,4,2,5,6],[2,0,4,1,3,5,6],[3,4,1,2,0,5,6],[4,2,3,0,1,5,6],[0,2,1,4,3,6,5],[1,0,3,2,4,6,5],[2,4,0,3,1,6,5],[3,1,4,0,2,6,5],[4,3,2,1,0,6,5],[1,3,0,4,2,6,5],[2,0,4,1,3,6,5],[3,4,1,2,0,6,5],[4,2,3,0,1,6,5]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_760 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 1 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 1 6 0x3ffffeffffffffdfffbffbfffffffffffffffffffffff 0x1000000002000400400000000000000000000000 0 r_760 g_760 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_769 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 104 16 47) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 104 16 47 0x3f 0 0 r_769 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_782 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 97 16 72) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 97 16 72 0x7febfffffff7bf 0x140000000840 0 r_782 g_782 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_788 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 84 11 37) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 84 11 37 0x17bfb 0x8404 0 r_788 g_788 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_801 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 66 12 33) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 66 12 33 0x1fffffe7fffe 0x180001 0 r_801 g_801 [] = true by decide +kernel)⟩

end Vizing13
