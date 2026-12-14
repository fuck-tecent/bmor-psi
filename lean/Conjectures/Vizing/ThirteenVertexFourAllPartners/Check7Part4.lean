import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_440 : List (ℕ × List (List ℕ)) := [(511,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]]),(591,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_440 : PLift (∀ p ∈ batch_440, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_440 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_446 : List (ℕ × List (List ℕ)) := [(4319,[[0,1,2,4,3,5,6],[1,0,2,3,4,5,6],[1,0,2,4,3,5,6]]),(4351,[[1,0,2,3,4,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_446 : PLift (∀ p ∈ batch_446, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_446 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_461 : List (ℕ × List (List ℕ)) := [(29327,[[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[2,1,0,5,4,3,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[3,4,5,0,1,2,6],[3,5,4,0,2,1,6],[4,3,5,1,0,2,6],[4,5,3,1,2,0,6],[5,3,4,2,0,1,6],[5,4,3,2,1,0,6]]),(30795,[[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,4,2,3,1,5,6],[5,1,2,3,4,0,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,2,3,1,4,5,6],[0,2,4,3,1,5,6],[0,3,1,2,4,5,6],[0,3,2,4,1,5,6],[0,4,1,3,2,5,6],[0,4,2,1,3,5,6],[0,2,1,4,3,5,6],[0,2,3,4,1,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,1,2,3,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6]]),(30799,[[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[5,1,2,3,4,0,6],[0,2,1,4,3,5,6],[5,1,2,4,3,0,6],[5,2,1,3,4,0,6],[5,2,1,4,3,0,6]]),(31311,[[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[5,1,2,3,4,0,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[5,1,2,4,3,0,6],[5,2,1,3,4,0,6],[5,2,1,4,3,0,6],[5,3,4,1,2,0,6],[5,3,4,2,1,0,6],[5,4,3,1,2,0,6],[5,4,3,2,1,0,6]]),(31583,[[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[5,1,2,3,4,0,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,3,2,1,5,6],[1,0,2,3,5,4,6],[1,5,2,3,0,4,6],[2,1,0,5,4,3,6],[2,1,5,0,4,3,6],[3,1,0,5,4,2,6],[3,1,5,0,4,2,6],[4,0,2,3,5,1,6],[4,5,2,3,0,1,6],[5,1,3,2,4,0,6],[5,4,2,3,1,0,6],[1,0,3,2,5,4,6],[1,2,0,5,3,4,6],[1,2,5,0,3,4,6],[1,3,0,5,2,4,6],[1,3,5,0,2,4,6],[1,5,3,2,0,4,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_461 : PLift (∀ p ∈ batch_461, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_461 false 0x3fffffffffffffffffbffffffffffffffffffffffffdffffffffbfffffd5dfffffffdffffff7fffffffffffffff7fff7fdffdfffffffafffffffffb7ffffffbbffffffff7fffffffffffff7fffff 0x40000000000000000000000002000000004000002a200000002000000800000000000000080008020020000000500000000048000000440000000080000000000000800000 0 r_461 g_461 [] = true by decide +kernel)⟩

def batch_469 : List (ℕ × List (List ℕ)) := [(1049375,[[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_469 : PLift (∀ p ∈ batch_469, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_469 false 0xf 0 0 r_469 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_477 : PLift (C0SliceCovered 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 139 [[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_483 : PLift (C0SliceCovered 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 4 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 275 [[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 4 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_510 : PLift (C0SliceCovered 7 4751 [[1,0,2,4,3,5,6]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4751 [[1,0,2,4,3,5,6]] false 0 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_517 : PLift (C0SliceCovered 7 8271 [[0,2,1,3,4,5,6]] 29 60) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8271 [[0,2,1,3,4,5,6]] false 29 60 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_535 : PLift (C0SliceCovered 7 8707 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]] 5 30) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8707 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]] false 5 30 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_537 : PLift (C0SliceCovered 7 8711 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,3,5,4,6],[2,1,0,3,5,4,6],[1,2,0,3,5,4,6],[2,0,1,3,5,4,6]] 6 33) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8711 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,3,5,4,6],[2,1,0,3,5,4,6],[1,2,0,3,5,4,6],[2,0,1,3,5,4,6]] false 6 33 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_545 : PLift (C0SliceCovered 7 10319 [] 0 35) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 10319 [] false 0 35 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_554 : PLift (C0SliceCovered 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 5 17) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16399 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 5 17 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_574 : PLift (C0SliceCovered 7 16911 [[0,2,1,3,4,5,6]] 4 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16911 [[0,2,1,3,4,5,6]] false 4 9 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_596 : PLift (C0SliceCovered 7 133259 [[0,1,2,3,5,4,6]] 24 63) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 133259 [[0,1,2,3,5,4,6]] false 24 63 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_647 : PLift (C0SliceCovered 7 532623 [[1,0,2,4,3,6,5]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532623 [[1,0,2,4,3,6,5]] false 0 3 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_651 : PLift (C0SliceCovered 7 532755 [[0,2,1,4,3,6,5]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532755 [[0,2,1,4,3,6,5]] false 0 3 0x1 0 0 r_651 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_656 : PLift (C0SliceCovered 7 532999 [[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] 7 27) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532999 [[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,4,3,6,5],[1,0,2,4,3,6,5],[2,1,0,4,3,6,5],[1,2,0,4,3,6,5],[2,0,1,4,3,6,5]] false 7 27 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_665 : PLift (C0SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 1 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533135 [[1,0,2,4,3,6,5]] false 1 2 0xff 0 0 r_665 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_699 : PLift (C0SliceCovered 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792651 [[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]] false 0 3 0x1affffeff 0x10000100 0x40000000 r_699 g_699 [(67,[0,3,4,2,1,6,5,9,10,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_728 : PLift (C0SliceCovered 7 1048863 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1048863 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] false 0 12 0x1 0 0 r_728 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_752 : PLift (C0SliceCovered 7 1057163 [[0,2,1,3,4,5,6]] 4 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1057163 [[0,2,1,3,4,5,6]] false 4 5 0xe 0x1 0 r_752 g_752 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_761 : PLift (C0SliceCovered 7 1182091 [[0,2,1,3,4,6,5]] 6 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1182091 [[0,2,1,3,4,6,5]] false 6 7 0x440395efbfffc003bdffff7fffffffffbfffffdfe7ffffffdff7 0x3006a0040000000020000800000000040000000180000002008 0x3fb8fc001000003ffc400000000000000000000020000000000000 r_761 g_761 [(69,[0,2,1,3,4,6,5,9,10,11,7,8,12]),(164,[10,3,4,5,7,0,2,6,1,12,9,11,8]),(195,[0,2,1,3,4,6,5,9,7,8,10,11,12]),(216,[0,3,1,2,7,9,5,6,4,12,10,11,8]),(195,[0,3,1,2,7,9,5,6,4,12,11,10,8]),(196,[0,3,1,2,7,9,5,6,10,4,12,11,8]),(76,[9,3,4,5,7,0,2,6,1,10,12,11,8]),(215,[9,3,4,5,7,0,2,6,1,11,12,10,8]),(228,[5,6,1,9,7,2,0,3,4,11,12,8,10]),(70,[9,3,4,5,7,0,2,6,1,12,10,11,8]),(227,[9,3,4,5,7,0,2,6,1,12,10,11,8]),(235,[0,2,1,3,4,6,5,9,7,8,10,11,12]),(228,[0,2,1,3,4,6,5,9,7,8,10,11,12]),(175,[3,0,7,9,1,2,6,5,8,4,11,12,10]),(138,[0,2,1,3,4,6,5,9,8,10,7,11,12]),(174,[0,2,1,3,4,6,5,9,7,8,10,11,12]),(74,[6,2,7,5,4,0,3,9,1,8,10,12,11]),(234,[9,3,4,5,7,0,2,6,1,12,10,11,8]),(242,[8,6,1,10,7,2,0,3,4,12,5,11,9]),(219,[5,6,1,9,7,2,0,3,4,12,11,8,10]),(75,[6,2,7,5,4,0,3,9,1,10,12,8,11]),(216,[3,8,7,0,4,5,6,2,1,9,12,10,11]),(235,[3,0,7,8,1,2,6,5,4,11,10,12,9]),(215,[3,8,7,0,4,5,6,2,1,9,10,12,11]),(75,[0,2,1,3,4,6,5,8,7,9,10,11,12]),(73,[3,0,7,8,1,2,6,5,4,11,12,10,9]),(232,[3,0,7,8,1,2,6,5,4,10,12,11,9]),(73,[5,6,1,8,7,2,0,3,4,12,11,9,10]),(72,[0,2,1,3,4,6,5,8,7,9,10,11,12]),(74,[0,2,1,3,4,6,5,8,7,9,10,11,12]),(71,[0,2,1,3,4,6,5,8,7,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_774 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 100 11 18) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 100 11 18 0x3edcf7ff7fffffff7fb 0x123080080000000804 0 r_774 g_774 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_804 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 64 7 31) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 64 7 31 0xff 0 0 r_804 #[] [] = true by decide +kernel)⟩

end Vizing13
