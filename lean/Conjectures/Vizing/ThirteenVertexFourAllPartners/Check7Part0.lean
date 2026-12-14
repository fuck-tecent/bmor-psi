import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg38
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_443 : List (ℕ × List (List ℕ)) := [(2123,[[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6]]),(2143,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_443 : PLift (∀ p ∈ batch_443, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_443 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_458 : List (ℕ × List (List ℕ)) := [(24927,[[0,2,1,4,3,5,6]]),(25087,[[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,4,3,5,6],[1,0,2,4,3,5,6],[2,1,0,4,3,5,6],[1,2,0,4,3,5,6],[2,0,1,4,3,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_458 : PLift (∀ p ∈ batch_458, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_458 false 0x1fffffffff 0 0 r_458 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_484 : PLift (C0SliceCovered 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 11 43) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 11 43 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_499 : PLift (SeedCov 7 787) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 787 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[1,0,3,2,4,5,6],[2,4,0,3,1,5,6],[3,1,4,0,2,5,6],[4,3,2,1,0,5,6],[1,3,0,4,2,5,6],[2,0,4,1,3,5,6],[3,4,1,2,0,5,6],[4,2,3,0,1,5,6],[0,2,1,4,3,6,5],[1,0,3,2,4,6,5],[2,4,0,3,1,6,5],[3,1,4,0,2,6,5],[4,3,2,1,0,6,5],[1,3,0,4,2,6,5],[2,0,4,1,3,6,5],[3,4,1,2,0,6,5],[4,2,3,0,1,6,5]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_503 : PLift (C0SliceCovered 7 2443 [[1,0,4,5,2,3,6]] 7 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 2443 [[1,0,4,5,2,3,6]] false 7 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_509 : PLift (C0SliceCovered 7 4235 [[0,2,1,3,5,4,6]] 21 56) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4235 [[0,2,1,3,5,4,6]] false 21 56 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_511 : PLift (C0SliceCovered 7 4751 [[1,0,2,4,3,5,6]] 12 52) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4751 [[1,0,2,4,3,5,6]] false 12 52 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_512 : PLift (SeedCov 7 6219) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 6219 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_516 : PLift (C0SliceCovered 7 8271 [[0,2,1,3,4,5,6]] 0 29) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8271 [[0,2,1,3,4,5,6]] false 0 29 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_526 : PLift (C0SliceCovered 7 8467 [[1,0,3,2,5,4,6]] 11 22) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8467 [[1,0,3,2,5,4,6]] false 11 22 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_547 : PLift (C0SliceCovered 7 10635 [[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,5,4,3,2,6]] 0 19) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 10635 [[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,5,4,3,2,6]] false 0 19 0x7 0 0 r_547 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_553 : PLift (C0SliceCovered 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 0 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 0 5 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_566 : PLift (C0SliceCovered 7 16523 [[0,1,3,2,4,5,6]] 10 20) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16523 [[0,1,3,2,4,5,6]] false 10 20 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_589 : PLift (C0SliceCovered 7 24971 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] 11 39) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 24971 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] false 11 39 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_595 : PLift (C0SliceCovered 7 133259 [[0,1,2,3,5,4,6]] 6 24) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 133259 [[0,1,2,3,5,4,6]] false 6 24 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_599 : PLift (C1SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 104 26 50) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 133515 [[0,2,1,3,4,6,5]] false 104 26 50 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_655 : PLift (C0SliceCovered 7 532999 [[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532999 [[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] false 0 7 0x3 0 0 r_655 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_663 : PLift (C1SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 100 18 34) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 533135 [[1,0,2,4,3,6,5]] false 100 18 34 0x3fffffffffffffff 0 0 r_663 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_689 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 3 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 3 4 0x7fffffffffff 0 0 r_689 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_703 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 104 0 15) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 104 0 15 0x1fffefbffffbfffffffffffffffffffffbff7ff7ffffffffefffffffffffffffffffffffff7ff7fffffffffffff6ff4ffffdffdfffbdefff3effdf9fffffffffbfffeffeeffff7fffffffffefffffffffeffffffffffff6ffffffffffffbf 0x104000040000000000000000000004000008000000001000000000000000000000000080080000000000000900b00002002000421000c1002060000000004000100110000800000000010000000001000000000000900000000000040 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_703 g_703 [(123,[4,1,2,6,0,5,3,7,9,10,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_706 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 100 0 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 100 0 17 0x2ffffbffffffffbf7ff77ffffffffffffeffffffbfdffffffffbeaffddffffffffffffff7ffffffefffffffffffdf7fe7fbfbfff7ffffdffffdffbff9fffffffffffefffffffffffffffbfff 0x10000400000000400008800000000000010000004020000000041500220000000000000080000001000000000000080180404000800000000020040020000000000010000000000000000000 0x8000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000002000000000040000000000000000000000000004000 r_706 g_706 [(151,[5,10,2,8,4,3,11,1,12,6,0,7,9]),(220,[7,6,12,2,8,3,9,5,4,10,0,11,1]),(209,[4,9,2,6,10,5,3,0,1,7,8,12,11]),(136,[2,7,5,9,4,12,1,0,11,10,8,6,3]),(110,[8,5,11,6,2,1,10,3,12,4,0,7,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_707 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 100 17 37) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 100 17 37 0x3fbffffffbfffff7efbffffffbfffefffeffffffffffffffdfffffeeffffffeffffffffff 0x40000004000000104000000400010001000000000000002000001100000010000000000 0x8000000000000000000000000000000000000000000000000000000000 r_707 g_707 [(137,[8,0,10,6,2,1,11,3,12,4,5,7,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_779 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 98 0 24) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 98 0 24 0xf77bf 0x108840 0 r_779 g_779 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_814 : PLift (C0SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 8 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 8 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
