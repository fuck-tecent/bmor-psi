import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg39
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_474 : PLift (C0SliceCovered 7 19 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 19 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_475 : PLift (C0SliceCovered 7 19 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]] 7 28) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 19 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,2,5,4,6],[1,0,3,2,6,5,4],[1,0,3,2,5,6,4],[1,0,3,2,6,4,5]] false 7 28 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_494 : PLift (C0SliceCovered 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 527 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_529 : PLift (SeedCov 7 8543) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 8543 [] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_538 : PLift (C0SliceCovered 7 8719 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8719 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6]] false 0 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_551 : PLift (C0SliceCovered 7 16395 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6]] 0 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16395 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,2,3,1,4,5,6],[0,3,1,2,4,5,6],[0,1,3,2,5,4,6],[0,2,1,3,5,4,6],[0,3,2,1,5,4,6],[0,2,3,1,5,4,6],[0,3,1,2,5,4,6]] false 0 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_562 : PLift (C0SliceCovered 7 16435 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,5,4,6],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,5,4,6],[3,2,1,0,4,5,6],[1,0,3,2,5,4,6],[1,3,0,2,5,4,6],[2,0,3,1,5,4,6],[2,3,0,1,5,4,6],[3,2,1,0,5,4,6]] 11 25) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16435 [[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[3,1,2,0,4,5,6],[0,2,1,3,5,4,6],[1,0,3,2,4,5,6],[1,3,0,2,4,5,6],[2,0,3,1,4,5,6],[2,3,0,1,4,5,6],[3,1,2,0,5,4,6],[3,2,1,0,4,5,6],[1,0,3,2,5,4,6],[1,3,0,2,5,4,6],[2,0,3,1,5,4,6],[2,3,0,1,5,4,6],[3,2,1,0,5,4,6]] false 11 25 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_564 : PLift (C0SliceCovered 7 16523 [[0,1,3,2,4,5,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16523 [[0,1,3,2,4,5,6]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_600 : PLift (C0SliceCovered 7 133515 [[0,2,1,3,4,6,5]] 1 15) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 133515 [[0,2,1,3,4,6,5]] false 1 15 0x1f 0 0 r_600 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_604 : PLift (C0SliceCovered 7 264271 [] 36 78) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 264271 [] false 36 78 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_653 : PLift (C0SliceCovered 7 532755 [[0,2,1,4,3,6,5]] 8 14) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532755 [[0,2,1,4,3,6,5]] false 8 14 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_668 : PLift (C0SliceCovered 7 533135 [[1,0,2,4,3,6,5]] 15 45) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 533135 [[1,0,2,4,3,6,5]] false 15 45 0x3fffb 0x4 0 r_668 g_668 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_670 : PLift (C0SliceCovered 7 534607 [] 2 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 534607 [] false 2 7 0x3ffffffdffffffffcfff 0x2000000003000 0 r_670 g_670 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_712 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 96 11 22) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 96 11 22 0x3fffffefffff7ffffffffbfdfffffffffffffffffffffb7ffff8ffff6fffdfffffffffffff7ffffffeffffffbfffffff 0x800000000402000000000000000000000080000700009000200000000000008000000100000040000000 0x100000000000000000000000000000000000000400000000000000000000000000000000000000000000000000 r_712 g_712 [(65,[0,3,8,1,2,9,4,10,6,11,5,12,7]),(52,[4,10,2,6,1,7,0,3,8,5,11,12,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_715 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 9 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 9 11 0x7fffffffffff 0 0 r_715 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_717 : PLift (C0SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 14 16) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 14 16 0xffffffb 0x4 0 r_717 g_717 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_732 : PLift (C0SliceCovered 7 1049091 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]] 0 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049091 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]] false 0 9 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_734 : PLift (C0SliceCovered 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] 0 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049103 [[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]] false 0 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_738 : PLift (C0SliceCovered 7 1049231 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 9 39) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1049231 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 9 39 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_742 : PLift (C1SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 98 18 80) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1053327 [[1,0,2,4,3,5,6]] false 98 18 80 0x3ffbf 0 0x40 r_742 #[] [(214,[1,2,0,4,7,10,6,5,8,12,3,11,9])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_744 : PLift (C0SliceCovered 7 1053327 [[1,0,2,4,3,5,6]] 6 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1053327 [[1,0,2,4,3,5,6]] false 6 8 0xfffffffffbfffe 0x40001 0 r_744 g_744 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_776 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 100 24 61) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 100 24 61 0x3f7fffffffbffdffffffffff 0x8000000040020000000000 0 r_776 g_776 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_786 : PLift (C0SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 8 9) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 1313163 [[1,0,4,5,2,3,6]] false 8 9 0xffff 0 0 r_786 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_795 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 80 0 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 80 0 5 0xffffffffffffffffdfff 0x2000 0 r_795 g_795 [] = true by decide +kernel)⟩

end Vizing13
