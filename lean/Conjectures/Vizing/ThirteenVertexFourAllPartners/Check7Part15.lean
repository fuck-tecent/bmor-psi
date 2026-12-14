import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_435 : List (ℕ × List (List ℕ)) := [(31,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,3,2,4,6,5],[0,1,3,2,5,4,6],[0,1,3,2,6,5,4],[1,0,2,3,4,6,5],[1,0,2,3,5,4,6],[1,0,2,3,6,5,4],[1,0,3,2,4,5,6],[0,1,3,2,5,6,4],[0,1,3,2,6,4,5],[1,0,2,3,5,6,4],[1,0,2,3,6,4,5],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_435 : PLift (∀ p ∈ batch_435, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_435 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_439 : List (ℕ × List (List ℕ)) := [(223,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[1,0,2,3,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,6,5],[0,1,4,3,2,6,5],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,3,2,4,5,6],[1,0,4,3,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,6,5],[1,0,3,4,2,5,6],[1,0,4,2,3,5,6],[1,0,2,4,3,6,5],[1,0,3,2,4,6,5],[1,0,4,3,2,6,5],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]]),(255,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]),(351,[[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_439 : PLift (∀ p ∈ batch_439, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_439 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_447 : List (ℕ × List (List ℕ)) := [(6223,[[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]),(6495,[[0,2,1,4,3,5,6],[1,0,2,3,5,4,6],[2,1,0,5,4,3,6],[1,2,0,5,3,4,6],[2,0,1,4,5,3,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_447 : PLift (∀ p ∈ batch_447, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_447 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_455 : List (ℕ × List (List ℕ)) := [(16447,[[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[3,1,2,0,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[1,2,0,3,4,5,6],[1,3,2,0,4,5,6],[2,0,1,3,4,5,6],[2,1,3,0,4,5,6],[3,0,2,1,4,5,6],[3,1,0,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,2,3,0,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,1,0,3,5,4,6]]),(16511,[[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_455 : PLift (∀ p ∈ batch_455, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_455 false 0x3f 0 0 r_455 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_487 : PLift (C0SliceCovered 7 395 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 395 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_527 : PLift (C0SliceCovered 7 8467 [[1,0,3,2,5,4,6]] 22 53) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8467 [[1,0,3,2,5,4,6]] false 22 53 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_549 : PLift (C0SliceCovered 7 12943 [[0,2,1,3,5,4,6]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 12943 [[0,2,1,3,5,4,6]] false 0 2 0xfffffff 0 0 r_549 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_552 : PLift (C0SliceCovered 7 16395 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6]] 12 32) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16395 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6]] false 12 32 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_580 : PLift (C0SliceCovered 7 20619 [[0,2,1,3,5,4,6]] 4 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 20619 [[0,2,1,3,5,4,6]] false 4 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_581 : PLift (C0SliceCovered 7 20619 [[0,2,1,3,5,4,6]] 11 55) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 20619 [[0,2,1,3,5,4,6]] false 11 55 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_584 : PLift (C0SliceCovered 7 24719 [[1,0,2,4,3,5,6]] 4 13) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 24719 [[1,0,2,4,3,5,6]] false 4 13 0x1 0 0 r_584 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_615 : PLift (C0SliceCovered 7 266383 [[0,2,1,3,5,4,6]] 0 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 266383 [[0,2,1,3,5,4,6]] false 0 11 0x1 0 0 r_615 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_629 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 98 0 42) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 98 0 42 0x7f 0 0 r_629 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_664 : PLift (C1SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 100 34 44) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 533135 [[1,0,2,4,3,6,5]] false 100 34 44 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_667 : PLift (C0SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 3 15) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533135 [[1,0,2,4,3,6,5]] false 3 15 0x3fffffffffffffffff7fffff 0x800000 0 r_667 g_667 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_676 : PLift (C0SliceCovered 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] 4 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] false 4 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_684 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 84 0 50) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 84 0 50 0x1ffffffffdfffffffefffffffffff 0x100000000000 0x20000000000000000000 r_684 g_684 [(149,[2,0,1,7,10,4,5,3,11,6,8,12,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_721 : PLift (C0SliceCovered 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 7 19) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 7 19 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_724 : PLift (C0SliceCovered 7 1048719 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 10 40) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048719 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 10 40 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_751 : PLift (C1SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 100 13 84) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1057163 [[0,2,1,3,4,5,6]] false 100 13 84 0x1f 0 0 r_751 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_753 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 5 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 5 10 0xfeb 0x14 0 r_753 g_753 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_775 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 100 18 24) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 100 18 24 0x3ffffffffffffffffffffffffff9ffdfffff 0x600200000 0 r_775 g_775 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_787 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 84 0 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 84 0 11 0x7fffffffffffffffefffffffffffffffdbffffffffffdffffff 0x10000000000000002400000000002000000 0 r_787 g_787 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_810 : PLift (C0SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 3 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 3 4 0x1 0 0 r_810 #[] [] = true by decide +kernel)⟩

end Vizing13
