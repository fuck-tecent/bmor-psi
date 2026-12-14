import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_453 : List (ℕ × List (List ℕ)) := [(14927,[[0,2,1,3,4,5,6]]),(15199,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]),(15243,[[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[4,1,2,3,0,5,6],[5,1,2,3,4,0,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[4,1,2,3,5,0,6],[5,1,2,3,0,4,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[4,1,3,2,0,5,6],[4,2,1,3,0,5,6],[4,3,2,1,0,5,6],[5,1,3,2,4,0,6],[5,2,1,3,4,0,6],[5,3,2,1,4,0,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6],[4,1,3,2,5,0,6],[4,2,1,3,5,0,6],[4,2,3,1,0,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_453 : PLift (∀ p ∈ batch_453, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_453 false 0x3fffffffffffffffffffffffffffbffffffffffff 0x4000000000000 0 r_453 g_453 [] = true by decide +kernel)⟩

def batch_466 : List (ℕ × List (List ℕ)) := [(268367,[[0,2,1,3,4,5,6]]),(395359,[[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_466 : PLift (∀ p ∈ batch_466, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_466 false 0x3fff 0 0 r_466 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_485 : PLift (C0SliceCovered 7 287 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 287 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] false 0 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_496 : PLift (C0SliceCovered 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 18 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 18 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_497 : PLift (C0SliceCovered 7 655 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 0 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 655 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 0 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_502 : PLift (C0SliceCovered 7 2443 [[1,0,4,5,2,3,6]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 2443 [[1,0,4,5,2,3,6]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_524 : PLift (C0SliceCovered 7 8467 [[1,0,3,2,5,4,6]] 3 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8467 [[1,0,3,2,5,4,6]] false 3 6 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_530 : PLift (C0SliceCovered 7 8587 [[0,2,1,3,4,5,6]] 0 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8587 [[0,2,1,3,4,5,6]] false 0 5 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_555 : PLift (C0SliceCovered 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 17 50) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 17 50 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_593 : PLift (C0SliceCovered 7 25231 [[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]] 3 31) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 25231 [[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]] false 3 31 0xff 0 0 r_593 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_608 : PLift (C0SliceCovered 7 264587 [] 3 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 3 5 0x1 0 0 r_608 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_639 : PLift (C0SliceCovered 7 528523 [] 7 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 7 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_644 : PLift (C1SliceCovered 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 104 9 35) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 530827 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 104 9 35 0xfffffffffff 0 0 r_644 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_660 : PLift (C0SliceCovered 7 533007 [[0,2,1,3,4,5,6]] 20 63) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533007 [[0,2,1,3,4,5,6]] false 20 63 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_662 : PLift (C1SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 100 9 18) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 533135 [[1,0,2,4,3,6,5]] false 100 9 18 0x7fffffffffffffffffffffffffffffffff 0 0 r_662 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_678 : PLift (C0SliceCovered 7 540723 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,4,6,5],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,2,1,0,4,5,6],[1,0,3,2,4,6,5],[1,3,0,2,4,6,5],[2,0,3,1,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,6,5]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 540723 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,4,6,5],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,2,1,0,4,5,6],[1,0,3,2,4,6,5],[1,3,0,2,4,6,5],[2,0,3,1,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,6,5]] false 0 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_679 : PLift (C0SliceCovered 7 540723 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,4,6,5],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,2,1,0,4,5,6],[1,0,3,2,4,6,5],[1,3,0,2,4,6,5],[2,0,3,1,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,6,5]] 12 24) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 540723 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,4,6,5],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,4,6,5],[3,2,1,0,4,5,6],[1,0,3,2,4,6,5],[1,3,0,2,4,6,5],[2,0,3,1,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,6,5]] false 12 24 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_688 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 82 17 67) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 82 17 67 0xffbfffffdfd5ffb9fffff7ff 0x400000202a004600000800 0 r_688 g_688 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_693 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 7 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 7 9 0x177f6fffff7fffffffffff7ffffcfffdfff7ffaffeb 0x800900000800000000000000003000200080050000 0x2080000000000000000000800000000000000000014 r_693 g_693 [(59,[5,10,1,11,3,12,0,4,2,8,7,9,6]),(59,[0,2,1,4,3,6,5,10,11,8,7,9,12]),(56,[5,10,1,11,3,12,0,4,2,7,8,9,6]),(102,[0,2,1,4,3,6,5,9,7,8,10,11,12]),(47,[2,6,7,10,0,8,3,5,1,11,12,4,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_743 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 3 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 3 6 0xf7ffff6f 0x8000090 0 r_743 g_743 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_763 : PLift (C1SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 88 0 43) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1182091 [[0,2,1,3,4,6,5]] false 88 0 43 0xff57ffffffdff7fbfffffffdafffeefffffff9fffff7fffef3dfefff7ffffffffffffefb 0xa8000000200004000000024000110000000600000800010c2010008000000000000104 0x80000000000100000000000000000000000000000000000000000000000 r_763 g_763 [(173,[0,2,1,3,4,6,5,9,10,7,8,11,12]),(68,[9,2,5,8,10,0,1,4,11,3,12,6,7])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_773 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 100 0 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 100 0 11 0x1fffdfffffffffffffbff 0x20000000000000400 0 r_773 g_773 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_780 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 98 24 75) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 98 24 75 0x1 0 0 r_780 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_784 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 96 11 29) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 96 11 29 0x7ffffffffff 0 0 r_784 #[] [] = true by decide +kernel)⟩

end Vizing13
