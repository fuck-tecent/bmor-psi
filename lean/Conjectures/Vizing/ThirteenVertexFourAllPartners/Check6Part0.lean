import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg27
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg28
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg29
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_260 : PLift (SeedCov 6 7) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 7 [[0,1,2,3,5,4],[0,1,2,4,3,5],[0,1,2,5,4,3],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[0,1,2,4,5,3],[0,1,2,5,3,4],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,3,5,4],[0,2,1,4,3,5],[0,2,1,5,4,3],[1,0,2,3,5,4],[1,0,2,4,3,5],[1,0,2,5,4,3],[2,1,0,3,5,4],[2,1,0,4,3,5],[2,1,0,5,4,3],[0,2,1,4,5,3],[0,2,1,5,3,4],[1,0,2,4,5,3],[1,0,2,5,3,4],[1,2,0,3,5,4]] false 0x1f7fffffffffffef 0x80000000000010 0 r_260 g_260 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_265 : PLift (C1SliceCovered 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 8 31) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 8 31 0x1f 0 0 r_265 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_273 : PLift (C0SliceCovered 6 139 [[0,1,3,2,4,5]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 139 [[0,1,3,2,4,5]] false 0 1 0x7 0 0 r_273 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_279 : PLift (C0SliceCovered 6 275 [[0,2,1,4,3,5]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 275 [[0,2,1,4,3,5]] false 0 1 0x1ffffffffffffffffffffffffffffefffefffffffffffffffffffff7fffffdffffffffbfff 0x100010000000000000000000008000002000000004000 0 r_279 g_279 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_281 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 1 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 50 1 2 0x7f75fffffffffff7fffffffcfffbfffffff7fffffefbffffffffffffffffffffffffffffff9f7ff7ffffdffffffffffffffffffffffffffffff7fff7ffefffffffdfbfffffffffffffeedbffefffffffffffffffffffffffffffeffff 0x8a0000000000080000000300040000000800000104000000000000000000000000000000608008000000000000000000000000000000000008000000100000002040000000000000112400100000000000000000000000000010000 0x20000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000 r_281 g_281 [(146,[0,2,1,4,3,5,8,6,7,9,10,11,12]),(83,[1,6,3,9,8,2,0,11,10,4,12,5,7])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_298 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 2 3).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 2 3).1 0 5000 false 0x3ffffffffffdbffffffffffffffffff7fff7ffbfffffffffeffffffffffffffdffffbffdfffffffffffff7fff7fffffbffffffffffff7fffffffffffffffffdffff7fffffffffffffffffffffffffffffffffffffffefffffffffffffffff7bffbbffffffff7fff7ffdfffffffffff7ffffffffffffffffffffffffffffbfbffffffdfffff7fffffffff3ffdffffffffffffefffffffefffffffbffffffffffffdffffffffffffffffffdffffff7ffdffffffffffffff7fffffffffffffdfffffffffffffffffbffffffffffffffff7ffffeffffffffbfeffffffffffffffffffffffffffffffffffffffffefffffffbf7ffdfffe7ffffff7ffffffffffffffefffffffffff 0x2400000000000000000080008004000000000100000000000000200004002000000000000080008000004000000000000800000000000000000200008000000000000000000000000000000000000000100000000000000000840040000000008000800200000000000800000000000000000000000000004040000002000008000000000c002000000000000100000001000000040000000000002000000000000000000200000080020000000000000080000000000000200000000000000000400000000000000008000010000000040100000000000000000000000000000000000000001000000000800200018000000000000000000000100000000000 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000800000000000000000000000000 r_298 g_298 [(156,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(157,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(106,[0,1,2,3,4,5,6,7,8,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_313 : PLift (C1SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 52 6 43) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] false 52 6 43 0x1fbffffffffff 0x40000000000 0 r_313 g_313 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_346 : PLift (C0SliceCovered 6 799 [[0,1,3,2,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5]] 0 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 799 [[0,1,3,2,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5]] false 0 2 0xffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffbffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x8000000000018000000000000000000000000000000000000000000000000000000000000000000000000000080000000800000004000000000000000000000000800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000002000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000 0 r_346 g_346 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_364 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 40 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 40 0 1 0x1fffffffffffefffffffffffffffffffffffffffffffffffffffdffffbbffffffefffff7ffbdfffffffffffdfffffffffff7fffdfffffffff7ffffffffffffefefffffffefff6d7fffffffeefffffffff73ffffbffbffffffbffff29ffffffffffffffffffffffffffffbf3affdfffbffffffffffffffffffbfff 0x10000000000000000000000000000000000000002000044000000100000800420000000000020000000000080002000000000800000000000010100000001000928000000011000000000880000400400000040000d60000000000000000000000000000004500200040000000000000000004000 0x40000000000000000000000000000000000000000000000000408000000000000000000000000000000 r_364 g_364 [(10,[0,2,1,3,5,4,9,10,11,6,7,8,12]),(9,[0,2,1,3,5,4,9,10,11,6,7,8,12]),(6,[0,2,1,3,5,4,10,11,6,7,8,9,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_369 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 0 1 0x7ffffffff 0 0 r_369 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_372 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 5 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 5 12 0x3ffffffffffffffffffffffff7ffffffffffefffffffffffbffffbffffffffffdffef7ffffffffffffffffffffbfffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff 0x80000000000100000000000400004000000000020010800000000000000000000400020000000000000010000000000000000000000000000000000000000000000 0 r_372 g_372 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_377 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 2 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 2 5 0xffffffffffffeffffeffffffffff7fffffffffdfff 0x100001000000000080000000002000 0 r_377 g_377 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_378 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 5 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 5 6 0x7fdfffffffffffffffffffffffffffffffffffffbfffffffffffffffffd 0x200000000000000000000000000000000000004000000000000000002 0 r_378 g_378 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_384 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 0 2 0x3ffffffffffffeffffffffffffffffffffffdffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff 0x10000000000000000000000200000000000000000000400000000000000000000000000000000000000000000000000 0 r_384 g_384 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_393 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 42 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 42 0 2 0x3ffff7ffffffffffffffffdbffffbfffffffffffffffffff 0x8000000000000000024000000000000000000000000 0x40000000000000000000 r_393 g_393 [(169,[1,0,3,2,5,4,10,9,8,7,6,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_405 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 48 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 48 0 2 0x7ffffffffffffffffffff7ffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffff 0x8000000000000000000000000400000000000008000000000000000000000001000000010000000000000000000000000000000000 0 r_405 g_405 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_422 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6).1 5000 5273) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6).1 5000 273 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_431 : PLift (C0SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 5 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 5 11 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_431 #[] [] = true by decide +kernel)⟩

end Vizing13
