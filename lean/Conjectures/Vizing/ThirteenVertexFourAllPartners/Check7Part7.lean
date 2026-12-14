import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_433 : List (ℕ × List (List ℕ)) := [(7,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,4,3,5,6],[0,1,2,5,4,3,6],[0,1,2,6,4,5,3],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,4,5,3,6],[0,1,2,4,6,5,3],[0,1,2,5,3,4,6],[0,1,2,5,4,6,3],[0,1,2,6,3,5,4],[0,1,2,6,4,3,5],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,4,5,6,3],[0,1,2,4,6,3,5],[0,1,2,5,3,6,4],[0,1,2,5,6,3,4]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_433 : PLift (∀ p ∈ batch_433, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_433 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_434 : List (ℕ × List (List ℕ)) := [(11,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,2,5,4,6],[0,1,3,2,6,5,4],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6],[0,2,1,3,6,5,4],[0,3,2,1,4,6,5],[0,3,2,1,5,4,6],[0,3,2,1,6,5,4],[0,1,3,2,5,6,4],[0,1,3,2,6,4,5],[0,2,1,3,5,6,4],[0,2,1,3,6,4,5],[0,2,3,1,4,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_434 : PLift (∀ p ∈ batch_434, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_434 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_471 : List (ℕ × List (List ℕ)) := [(1581575,[[0,1,2,3,5,4,6],[0,1,2,6,4,5,3],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,4,6,3,5],[0,1,2,5,3,6,4],[0,1,2,5,6,3,4],[0,1,2,6,5,4,3],[0,2,1,3,5,4,6],[0,2,1,6,4,5,3],[1,0,2,3,5,4,6],[1,0,2,6,4,5,3],[2,1,0,3,5,4,6],[2,1,0,6,4,5,3],[1,2,0,3,5,4,6],[1,2,0,6,4,5,3],[2,0,1,3,5,4,6],[2,0,1,6,4,5,3],[0,2,1,4,3,6,5],[0,2,1,4,6,3,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_471 : PLift (∀ p ∈ batch_471, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_471 false 0xffffffd 0x2 0 r_471 g_471 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_473 : PLift (SeedCov 7 15) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 15 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,2,1,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6],[0,2,1,3,6,5,4],[0,2,1,3,5,6,4],[0,2,1,3,6,4,5]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_500 : PLift (SeedCov 7 2127) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 2127 [[0,1,2,4,3,5,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_505 : PLift (SeedCov 7 4191) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 4191 [] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_528 : PLift (SeedCov 7 8479) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 8479 [[1,0,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,3,2,5,4,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_576 : PLift (C0SliceCovered 7 16911 [[0,2,1,3,4,5,6]] 18 67) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16911 [[0,2,1,3,4,5,6]] false 18 67 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_579 : PLift (C0SliceCovered 7 20619 [[0,2,1,3,5,4,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 20619 [[0,2,1,3,5,4,6]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_632 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 9 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 9 11 0x7 0 0 r_632 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_636 : PLift (SeedCov 7 528479) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 528479 [] false 0x3 0 0 r_636 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_654 : PLift (C0SliceCovered 7 532755 [[0,2,1,4,3,6,5]] 14 52) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532755 [[0,2,1,4,3,6,5]] false 14 52 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_666 : PLift (C0SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 2 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533135 [[1,0,2,4,3,6,5]] false 2 3 0x3fffffffffffffffffffffffffffdfffffffffff 0x200000000000 0 r_666 g_666 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_685 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 84 50 71) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 84 50 71 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_697 : PLift (C0SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 13 17) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 665679 [[0,2,1,4,3,6,5]] false 13 17 0x3f 0 0 r_697 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_701 : PLift (C0SliceCovered 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] 4 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] false 4 7 0xffffe 0x1 0 r_701 g_701 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_731 : PLift (C0SliceCovered 7 1048971 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 7 48) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048971 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 7 48 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_733 : PLift (C0SliceCovered 7 1049091 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]] 9 25) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049091 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]] false 9 25 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_735 : PLift (C0SliceCovered 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 7 18) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 7 18 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_746 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 9 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 9 10 0xffffffffeffc 0x1003 0 r_746 g_746 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_768 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 104 0 16) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 104 0 16 0xffffff 0x1000000 0 r_768 g_768 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_781 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 97 0 16) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 97 0 16 0x3fffffefbff9f 0x1040060 0 r_781 g_781 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_789 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 10 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 10 11 0xf 0 0 r_789 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_812 : PLift (C1SliceCovered 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] 100 17 57) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1581331 [[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[6,5,4,3,2,1,0],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1]] false 100 17 57 0x1 0 0 r_812 #[] [] = true by decide +kernel)⟩

end Vizing13
