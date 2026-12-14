import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_436 : List (ℕ × List (List ℕ)) := [(51,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6],[0,2,1,3,6,5,4],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,1,2,0,5,4,6],[3,1,2,0,6,5,4],[3,2,1,0,4,5,6],[0,2,1,3,5,6,4],[0,2,1,3,6,4,5],[3,1,2,0,5,6,4],[3,1,2,0,6,4,5],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6]]),(63,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[3,1,2,0,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[1,2,0,3,4,5,6],[1,3,2,0,4,5,6],[2,0,1,3,4,5,6],[2,1,3,0,4,5,6],[3,0,2,1,4,5,6],[3,1,0,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,2,5,4,6],[0,1,3,2,6,5,4],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_436 : PLift (∀ p ∈ batch_436, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_436 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_451 : List (ℕ × List (List ℕ)) := [(12543,[[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6],[2,3,0,1,5,4,6],[2,3,1,0,5,4,6],[3,2,0,1,5,4,6],[3,2,1,0,5,4,6]]),(14411,[[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_451 : PLift (∀ p ∈ batch_451, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_451 false 0x1 0 0 r_451 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_479 : PLift (C0SliceCovered 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 19 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 19 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_481 : PLift (C0SliceCovered 7 143 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 10 40) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 143 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 10 40 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_488 : PLift (C0SliceCovered 7 395 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 7 48) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 395 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 7 48 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_495 : PLift (C0SliceCovered 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 7 18) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 7 18 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_523 : PLift (C0SliceCovered 7 8467 [[1,0,3,2,5,4,6]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8467 [[1,0,3,2,5,4,6]] false 0 3 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_543 : PLift (C0SliceCovered 7 8847 [] 13 34) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8847 [] false 13 34 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_587 : PLift (SeedCov 7 24863) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 24863 [[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,3,2,5,4,6]] false 0x7ffffff 0 0 r_587 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_588 : PLift (C0SliceCovered 7 24971 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] 0 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 24971 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] false 0 11 0x3 0 0 r_588 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_591 : PLift (SeedCov 7 25103) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 25103 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_614 : PLift (C0SliceCovered 7 266379 [[0,1,3,2,4,6,5],[0,2,1,3,5,4,6],[0,3,2,1,6,5,4],[0,2,3,1,5,6,4],[0,3,1,2,6,4,5]] 11 26) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 266379 [[0,1,3,2,4,6,5],[0,2,1,3,5,4,6],[0,3,2,1,6,5,4],[0,2,3,1,5,6,4],[0,3,1,2,6,4,5]] false 11 26 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_628 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 6 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 6 7 0x2 0x1 0 r_628 g_628 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_638 : PLift (C0SliceCovered 7 528523 [] 3 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 3 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_658 : PLift (C0SliceCovered 7 533007 [[0,2,1,3,4,5,6]] 4 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533007 [[0,2,1,3,4,5,6]] false 4 6 0xf 0 0 r_658 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_672 : PLift (C0SliceCovered 7 534607 [] 11 76) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 534607 [] false 11 76 0x3fffffff 0 0 r_672 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_683 : PLift (C0SliceCovered 7 657547 [[1,0,4,5,2,3,6]] 16 48) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 657547 [[1,0,4,5,2,3,6]] false 16 48 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_709 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 97 0 18) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 97 0 18 0xffefffffffffffff7ffffffff7fe3ffffffffffffefffafffffe7f7fbfffffff7fffffdfffffdff9efffffffffffffffffbfdf 0x10000000000000800000000801c0000000000001000500000180800000000000000020000000061000000000000000004020 0x4000000080000000000020000000000000000000000000 r_709 g_709 [(62,[4,1,2,6,11,9,3,0,12,5,8,7,10]),(223,[6,3,7,8,4,11,2,0,5,1,12,10,9]),(230,[4,10,1,2,8,9,3,0,6,5,12,11,7])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_714 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 6 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 6 9 0x1fffffffffffffffffffff 0 0 r_714 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_716 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 11 14) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 11 14 0x7efef7fffffdffffffffffffffffffffffffffffff 0x10108000002000000000000000000000000000000 0 r_716 g_716 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_719 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 20 35) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 20 35 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_790 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 82 0 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 82 0 14 0x2fbd7fffeff 0x10428000100 0 r_790 g_790 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_797 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 80 15 30) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 80 15 30 0x7fffffffffffff 0 0 r_797 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_811 : PLift (C1SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 100 0 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 100 0 17 0x1 0 0 r_811 #[] [] = true by decide +kernel)⟩

end Vizing13
