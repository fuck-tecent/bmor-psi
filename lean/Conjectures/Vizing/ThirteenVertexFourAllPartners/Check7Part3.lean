import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_452 : List (ℕ × List (List ℕ)) := [(14415,[[0,2,1,3,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_452 : PLift (∀ p ∈ batch_452, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_452 false 0x1 0 0 r_452 #[] [] = true by decide +kernel)⟩

def batch_457 : List (ℕ × List (List ℕ)) := [(18783,[]),(19295,[[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]),(20735,[[1,0,2,3,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_457 : PLift (∀ p ∈ batch_457, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_457 false 0xff 0 0 r_457 #[] [] = true by decide +kernel)⟩

def batch_465 : List (ℕ × List (List ℕ)) := [(266463,[[1,0,2,3,4,5,6],[0,1,3,2,4,6,5],[1,0,3,2,4,6,5]]),(266495,[[1,0,2,3,4,5,6],[0,1,3,2,4,6,5],[1,0,3,2,4,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_465 : PLift (∀ p ∈ batch_465, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_465 false 0xfff 0 0 r_465 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_489 : PLift (C0SliceCovered 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 0 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 0 5 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_504 : PLift (SeedCov 7 2639) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 2639 [[0,1,2,4,3,5,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_520 : PLift (C0SliceCovered 7 8335 [] 10 18) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8335 [] false 10 18 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_522 : PLift (C0SliceCovered 7 8335 [] 35 89) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8335 [] false 35 89 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_534 : PLift (C0SliceCovered 7 8707 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]] 0 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8707 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]] false 0 5 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_563 : PLift (SeedCov 7 16479) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 16479 [[0,1,3,2,4,5,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_569 : PLift (C0SliceCovered 7 16671 [[1,0,2,3,4,5,6]] 7 23) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16671 [[1,0,2,3,4,5,6]] false 7 23 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_572 : PLift (C0SliceCovered 7 16779 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] 9 40) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16779 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] false 9 40 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_597 : PLift (C1SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 104 0 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 133515 [[0,2,1,3,4,6,5]] false 104 0 14 0x7 0 0 r_597 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_603 : PLift (C0SliceCovered 7 264271 [] 0 36) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264271 [] false 0 36 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_643 : PLift (C1SliceCovered 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 104 0 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 104 0 9 0xfffffffffffffffff7ffffffffffdffffffffffffffffffbfffffbfff 0x8000000000020000000000000000000000004000 0x4000000000 r_643 g_643 [(173,[3,10,0,7,9,4,1,5,11,6,2,12,8])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_645 : PLift (C0SliceCovered 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 1 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 1 6 0x3ffffffffffffdfffffffffffffffffffdf 0x2000000000000000000020 0 r_645 g_645 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_646 : PLift (C0SliceCovered 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 6 36) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 6 36 0x3ff 0 0 r_646 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_659 : PLift (C0SliceCovered 7 533007 [[0,2,1,3,4,5,6]] 6 20) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533007 [[0,2,1,3,4,5,6]] false 6 20 0x7f 0 0 r_659 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_661 : PLift (C1SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 100 0 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 533135 [[1,0,2,4,3,6,5]] false 100 0 9 0x1fffffffffffffff7fffffffffffdfffffdff 0x800000000000200000200 0 r_661 g_661 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_702 : PLift (C0SliceCovered 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] 7 23) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] false 7 23 0x1dfd 0x2 0x200 r_702 g_702 [(63,[0,1,2,3,4,5,6,7,8,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_736 : PLift (C0SliceCovered 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 18 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 18 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_764 : PLift (C1SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 88 43 68) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1182091 [[0,2,1,3,4,6,5]] false 88 43 68 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_791 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 82 14 63) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 82 14 63 0xffefff 0x1000 0 r_791 g_791 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_793 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 81 7 24) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 81 7 24 0x7fffff77fef 0x88010 0 r_793 g_793 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_809 : PLift (C0SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 0 3 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
