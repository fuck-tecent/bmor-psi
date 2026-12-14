import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_463 : List (ℕ × List (List ℕ)) := [(133199,[[0,1,2,4,3,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,6,5]]),(133215,[[1,0,2,3,5,4,6]]),(133247,[[0,2,1,3,4,6,5],[1,0,2,3,5,4,6],[2,1,0,3,6,5,4],[1,2,0,3,5,6,4],[2,0,1,3,6,4,5]]),(133711,[[0,1,2,4,3,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_463 : PLift (∀ p ∈ batch_463, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_463 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_491 : PLift (C0SliceCovered 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 14 39) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 14 39 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_508 : PLift (C0SliceCovered 7 4235 [[0,2,1,3,5,4,6]] 8 21) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4235 [[0,2,1,3,5,4,6]] false 8 21 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_518 : PLift (C0SliceCovered 7 8335 [] 0 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8335 [] false 0 5 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_571 : PLift (C0SliceCovered 7 16779 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] 0 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16779 [[0,2,1,3,4,5,6],[4,1,2,5,0,3,6],[4,2,1,5,0,3,6]] false 0 9 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_585 : PLift (C0SliceCovered 7 24719 [[1,0,2,4,3,5,6]] 13 54) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 24719 [[1,0,2,4,3,5,6]] false 13 54 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_612 : PLift (C0SliceCovered 7 264587 [] 31 86) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264587 [] false 31 86 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_619 : PLift (C1SliceCovered 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 104 17 60) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 268683 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 104 17 60 0x7ef 0x10 0 r_619 g_619 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_649 : PLift (C0SliceCovered 7 532623 [[1,0,2,4,3,6,5]] 4 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532623 [[1,0,2,4,3,6,5]] false 4 12 0xf 0 0 r_649 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_674 : PLift (C0SliceCovered 7 536671 [[0,1,3,2,4,5,6]] 9 55) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 536671 [[0,1,3,2,4,5,6]] false 9 55 0x7ffbffffff 0x4000000 0 r_674 g_674 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_718 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 16 20) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 16 20 0x7ffffffffffffff 0 0 r_718 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_720 : PLift (C0SliceCovered 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048715 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_723 : PLift (C0SliceCovered 7 1048719 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 0 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048719 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 0 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_726 : PLift (C0SliceCovered 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 4 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048851 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 4 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_729 : PLift (C0SliceCovered 7 1048863 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] 12 47) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048863 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] false 12 47 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_748 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 0 2 0x7f 0 0 r_748 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_750 : PLift (C1SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 100 0 13) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1057163 [[0,2,1,3,4,5,6]] false 100 0 13 0x3 0 0 r_750 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_755 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 12 20) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 12 20 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_757 : PLift (C1SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 104 0 13) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1182091 [[0,2,1,3,4,6,5]] false 104 0 13 0xfffffffffffffffffeff7fbfffffffffffffefeffbfff 0x1008040000000000000101004000 0 r_757 g_757 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_783 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 96 0 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 96 0 11 0xffffffffbfff 0x1000000004000 0 r_783 g_783 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_785 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 96 29 71) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 96 29 71 0x1ffffff 0 0 r_785 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_805 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 17 22) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 17 22 0x7ffff 0 0 r_805 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_813 : PLift (C0SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 5 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 5 8 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
