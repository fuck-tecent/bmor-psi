import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_437 : List (ℕ × List (List ℕ)) := [(75,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,4,2,3,1,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,2,3,1,4,5,6],[0,2,4,3,1,5,6],[0,3,1,2,4,5,6],[0,3,2,4,1,5,6],[0,4,1,3,2,5,6],[0,4,2,1,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,6,5],[0,1,4,3,2,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,3,4,1,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,2,1,4,6,5]]),(79,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_437 : PLift (∀ p ∈ batch_437, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_437 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_441 : List (ℕ × List (List ℕ)) := [(799,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]),(863,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,1,3,2,4,6,5],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,6,5],[0,3,1,4,2,6,5],[0,3,4,1,2,6,5],[0,4,3,2,1,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_441 : PLift (∀ p ∈ batch_441, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_441 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_492 : PLift (C0SliceCovered 7 519 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] 0 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 519 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] false 0 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_519 : PLift (C0SliceCovered 7 8335 [] 5 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8335 [] false 5 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_521 : PLift (C0SliceCovered 7 8335 [] 18 35) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8335 [] false 18 35 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_544 : PLift (C0SliceCovered 7 8847 [] 34 84) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8847 [] false 34 84 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_582 : PLift (SeedCov 7 24655) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 24655 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_590 : PLift (SeedCov 7 25095) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 25095 [[0,1,2,3,5,4,6],[0,1,2,4,3,5,6],[0,1,2,5,4,3,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[0,1,2,4,5,3,6],[0,1,2,5,3,4,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[0,2,1,4,3,5,6],[0,2,1,5,4,3,6],[1,0,2,3,5,4,6],[1,0,2,4,3,5,6],[1,0,2,5,4,3,6],[2,1,0,3,5,4,6],[2,1,0,4,3,5,6],[2,1,0,5,4,3,6],[0,2,1,4,5,3,6],[0,2,1,5,3,4,6],[1,0,2,4,5,3,6],[1,0,2,5,3,4,6],[1,2,0,3,5,4,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_592 : PLift (C0SliceCovered 7 25231 [[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 25231 [[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]] false 0 3 0xfffffffffffffffff 0 0 r_592 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_618 : PLift (C1SliceCovered 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 104 0 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 104 0 17 0x3fffffffffffdfffff 0x200000 0 r_618 g_618 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_620 : PLift (C0SliceCovered 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 1 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 1 7 0x1ffffffffdfffffdfdffffffffffffbfffffffdf 0x2000002020000000000004000000020 0 r_620 g_620 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_623 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 104 0 27) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 104 0 27 0x3ff 0 0 r_623 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_626 : PLift (C1SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 100 0 22) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 282763 [[0,2,1,3,5,4,6]] false 100 0 22 0xf 0 0 r_626 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_631 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 8 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 8 9 0x3f 0 0 r_631 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_641 : PLift (C0SliceCovered 7 528523 [] 19 30) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 19 30 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_682 : PLift (C0SliceCovered 7 657547 [[1,0,4,5,2,3,6]] 7 16) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 657547 [[1,0,4,5,2,3,6]] false 7 16 0xfff 0 0 r_682 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_690 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 80 0 15) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 80 0 15 0x1fffffffffffffffffffffdfdfffdffffffbffffffffffff 0x200020000004000000000000 0x20000000000000000000000000 r_690 g_690 [(49,[0,2,1,4,3,6,5,10,11,9,8,7,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_691 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 80 15 63) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 80 15 63 0x7fffdff 0x200 0 r_691 g_691 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_692 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 5 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 5 7 0x3ffdffff 0x20000 0 r_692 g_692 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_708 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 100 37 69) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 100 37 69 0x2f 0x10 0 r_708 g_708 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_737 : PLift (C0SliceCovered 7 1049231 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 0 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049231 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 0 9 0x3ff 0 0 r_737 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_772 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 101 53 76) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 101 53 76 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_792 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 81 0 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 81 0 7 0x7ec7fffffffefffff 0x80280000000100000 0x101100000000000000 r_792 g_792 [(224,[10,5,11,2,1,9,3,0,6,4,12,8,7]),(165,[10,5,11,2,1,9,3,0,6,4,8,12,7]),(116,[4,7,1,9,0,6,8,2,11,12,3,5,10])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_799 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 14 15) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 14 15 0x1fff 0 0 r_799 #[] [] = true by decide +kernel)⟩

end Vizing13
