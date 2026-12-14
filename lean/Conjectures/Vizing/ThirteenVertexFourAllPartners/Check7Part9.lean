import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_445 : List (ℕ × List (List ℕ)) := [(4239,[[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[2,1,0,5,4,3,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_445 : PLift (∀ p ∈ batch_445, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_445 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_454 : List (ℕ × List (List ℕ)) := [(16417,[[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[0,1,4,5,2,3,6],[0,1,4,5,3,2,6],[0,1,5,4,2,3,6],[0,1,5,4,3,2,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[2,3,0,1,4,5,6],[2,3,1,0,4,5,6],[3,2,0,1,4,5,6],[3,2,1,0,4,5,6],[4,5,2,3,0,1,6],[4,5,2,3,1,0,6],[5,4,2,3,0,1,6],[5,4,2,3,1,0,6],[1,0,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,4,5,3,2,6],[1,0,5,4,2,3,6],[1,0,5,4,3,2,6],[2,3,0,1,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_454 : PLift (∀ p ∈ batch_454, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_454 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_459 : List (ℕ × List (List ℕ)) := [(26703,[[0,1,2,4,3,5,6]]),(26975,[[1,0,3,2,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_459 : PLift (∀ p ∈ batch_459, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_459 false 0x1ff7ffffffff 0x800000000 0 r_459 g_459 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_476 : PLift (SeedCov 7 33) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 33 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,3,2,4,6,5],[0,1,3,2,5,4,6],[0,1,3,2,6,5,4],[1,0,2,3,4,6,5],[1,0,2,3,5,4,6],[1,0,2,3,6,5,4],[1,0,3,2,4,5,6],[2,3,0,1,4,5,6],[2,3,1,0,4,5,6],[3,2,0,1,4,5,6],[3,2,1,0,4,5,6],[0,1,3,2,5,6,4],[0,1,3,2,6,4,5],[1,0,2,3,5,6,4],[1,0,2,3,6,4,5],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_493 : PLift (C0SliceCovered 7 519 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] 10 25) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 519 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] false 10 25 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_540 : PLift (C0SliceCovered 7 8847 [] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8847 [] false 0 1 0x3 0 0 r_540 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_542 : PLift (C0SliceCovered 7 8847 [] 4 13) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8847 [] false 4 13 0x3 0 0 r_542 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_557 : PLift (C0SliceCovered 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] 4 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16403 [[0,1,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]] false 4 9 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_583 : PLift (C0SliceCovered 7 24719 [[1,0,2,4,3,5,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 24719 [[1,0,2,4,3,5,6]] false 0 4 0x3 0 0 r_583 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_611 : PLift (C0SliceCovered 7 264587 [] 15 31) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 15 31 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_657 : PLift (C0SliceCovered 7 533007 [[0,2,1,3,4,5,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533007 [[0,2,1,3,4,5,6]] false 0 4 0x7 0 0 r_657 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_680 : PLift (C0SliceCovered 7 657547 [[1,0,4,5,2,3,6]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 657547 [[1,0,4,5,2,3,6]] false 0 2 0x3effff 0x10000 0 r_680 g_680 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_686 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 1 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 1 2 0xff 0 0 r_686 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_700 : PLift (C0SliceCovered 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] 3 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] false 3 4 0x7ffefd7fff7 0x280008 0x10000000 r_700 g_700 [(128,[0,3,4,1,2,6,5,10,9,8,7,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_725 : PLift (C0SliceCovered 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_740 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 0 2 0xf 0 0 r_740 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_741 : PLift (C1SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 98 0 18) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1053327 [[1,0,2,4,3,5,6]] false 98 0 18 0x1ffffafbffdffff3f 0x5040020000c0 0 r_741 g_741 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_745 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 8 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 8 9 0x7eff 0x100 0 r_745 g_745 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_754 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 10 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 10 12 0x7 0 0 r_754 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_762 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 7 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 7 8 0x7effffffdffffffffffffffffeee 0x20000000000000000101 0x100000000000000000000000010 r_762 g_762 [(231,[0,2,1,3,4,6,5,9,10,7,8,11,12]),(194,[2,6,0,10,7,8,1,4,5,3,12,11,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_766 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 16 29) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 16 29 0x1ffffffffffffffedffb 0x2004 0x10000 r_766 g_766 [(239,[2,4,9,0,8,10,5,1,6,3,12,11,7])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_770 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 1 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 1 2 0x3ffefffffdffbff 0x400 0x100000200000 r_770 g_770 [(229,[1,0,4,5,2,3,6,7,9,8,11,10,12]),(152,[1,0,4,5,2,3,6,7,8,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_778 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 4 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 4 5 0x1 0x2 0 r_778 g_778 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_800 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 66 0 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 66 0 12 0x7fffffffff 0 0 r_800 #[] [] = true by decide +kernel)⟩

end Vizing13
