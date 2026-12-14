import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_438 : List (ℕ × List (List ℕ)) := [(95,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]),(127,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,3,4,6,5],[0,3,2,1,4,6,5],[0,2,3,1,4,6,5],[0,3,1,2,4,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_438 : PLift (∀ p ∈ batch_438, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_438 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_444 : List (ℕ × List (List ℕ)) := [(2175,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]),(2399,[]),(2911,[[0,1,3,2,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_444 : PLift (∀ p ∈ batch_444, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_444 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_450 : List (ℕ × List (List ℕ)) := [(12383,[[0,1,3,2,4,5,6]]),(12511,[[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_450 : PLift (∀ p ∈ batch_450, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_450 false 0x3f 0 0 r_450 #[] [] = true by decide +kernel)⟩

def batch_456 : List (ℕ × List (List ℕ)) := [(16639,[[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]),(18527,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]),(18559,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_456 : PLift (∀ p ∈ batch_456, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_456 false 0x7 0 0 r_456 #[] [] = true by decide +kernel)⟩

def batch_470 : List (ℕ × List (List ℕ)) := [(1049483,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[4,1,2,3,0,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,3,4,6,5],[0,3,2,1,4,6,5],[4,1,2,3,0,6,5],[4,1,3,2,0,5,6],[4,2,1,3,0,5,6],[4,3,2,1,0,5,6],[0,2,3,1,4,6,5],[0,3,1,2,4,6,5],[4,2,3,1,0,5,6],[4,3,1,2,0,5,6],[4,1,3,2,0,6,5],[4,2,1,3,0,6,5],[4,3,2,1,0,6,5],[4,2,3,1,0,6,5],[4,3,1,2,0,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_470 : PLift (∀ p ∈ batch_470, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_470 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_506 : PLift (C0SliceCovered 7 4235 [[0,2,1,3,5,4,6]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4235 [[0,2,1,3,5,4,6]] false 0 3 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_515 : PLift (SeedCov 7 7051) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 7051 [[0,2,1,3,4,5,6],[4,1,2,3,0,5,6],[4,2,1,3,0,5,6],[1,0,4,5,2,3,6],[1,4,0,5,2,3,6],[2,0,4,5,1,3,6],[2,4,0,5,1,3,6]] false 0x5ffffffbffffffff 0x400000000 0x2000000000000000 r_515 g_515 [(66,[3,0,4,7,8,9,5,1,2,11,12,6,10])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_525 : PLift (C0SliceCovered 7 8467 [[1,0,3,2,5,4,6]] 6 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8467 [[1,0,3,2,5,4,6]] false 6 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_568 : PLift (C0SliceCovered 7 16671 [[1,0,2,3,4,5,6]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16671 [[1,0,2,3,4,5,6]] false 0 7 0x1 0 0 r_568 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_577 : PLift (SeedCov 7 17183) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 17183 [[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]] false 0xffffffff 0 0 r_577 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_630 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 98 42 74) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 98 42 74 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_640 : PLift (C0SliceCovered 7 528523 [] 12 19) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 12 19 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_677 : PLift (C0SliceCovered 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] 10 43) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 540691 [[0,1,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]] false 10 43 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_695 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 10 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 10 11 0x1ef7ffdf7 0x800208 0x10000000 r_695 g_695 [(51,[0,2,1,4,3,6,5,8,9,7,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_705 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 1 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 1 3 0xfffffffffffffffffffffffdfffffffffffeffffffffffffffdffffff7ffffffffffbffffffffffffffffffeff9fb 0x2000000000000000000000000002000000800000000004000000000000000000100604 0x1000000000000000000000000000000000000000000000000000000000 r_705 g_705 [(109,[2,7,5,8,4,12,1,0,11,9,10,6,3])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_722 : PLift (C0SliceCovered 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 19 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 19 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_727 : PLift (C0SliceCovered 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 11 43) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 11 43 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_730 : PLift (C0SliceCovered 7 1048971 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048971 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_747 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 10 51) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 10 51 0xf7fff7 0x80008 0 r_747 g_747 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_749 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 2 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 2 3 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_756 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 20 65) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 20 65 0x3 0 0 r_756 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_759 : PLift (C1SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 104 19 49) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1182091 [[0,2,1,3,4,6,5]] false 104 19 49 0x7fffffffff 0 0 r_759 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_771 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 101 0 53) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 101 0 53 0xfb7feffffffff 0x10080100000000 0x400000000000 r_771 g_771 [(152,[8,6,1,12,5,3,11,10,4,9,0,7,2])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_798 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 80 30 60) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 80 30 60 0x1ff 0 0 r_798 #[] [] = true by decide +kernel)⟩

end Vizing13
