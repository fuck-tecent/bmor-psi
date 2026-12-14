import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg34
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg35
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_258 : PLift (SeedCov 6 1) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 1 [[0,1,2,3,5,4],[0,1,2,4,3,5],[0,1,2,5,4,3],[0,1,3,2,4,5],[0,1,4,3,2,5],[0,1,5,3,4,2],[1,0,2,3,4,5],[0,1,2,4,5,3],[0,1,2,5,3,4],[0,1,3,4,2,5],[0,1,3,5,4,2],[0,1,4,2,3,5],[0,1,4,3,5,2],[0,1,5,2,4,3],[0,1,5,3,2,4],[0,1,3,2,5,4],[0,1,3,4,5,2],[0,1,3,5,2,4],[0,1,4,2,5,3],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,2,3,4],[0,1,5,4,2,3],[0,1,5,4,3,2]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_259 : PLift (SeedCov 6 3) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 3 [[0,1,2,3,5,4],[0,1,2,4,3,5],[0,1,2,5,4,3],[0,2,1,3,4,5],[0,1,2,4,5,3],[0,1,2,5,3,4],[0,2,1,3,5,4],[0,2,1,4,3,5],[0,2,1,5,4,3],[0,2,1,4,5,3],[0,2,1,5,3,4]] false 0x1fffb 0x4 0 r_259 g_259 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_266 : PLift (C0SliceCovered 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 2 22) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 2 22 0x7fffff 0 0 r_266 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_276 : PLift (C0SliceCovered 6 139 [[0,1,3,2,4,5]] 2 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 139 [[0,1,3,2,4,5]] false 2 3 0x1ffffdfff 0x2000 0 r_276 g_276 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_286 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 5 6).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 5 6).1 0 5000 false 0x3fffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff 0x40000080040000000000000000000000000000000000000000000000000000000000000100000000000000000000 0 r_286 g_286 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_294 : PLift (SeedCov 6 287) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 287 [[1,0,2,3,4,5]] false 0xfffffffffffffefffffffbffffbffffffffffffffffffffffffffffffffffffffff7df7d2ffcffbfbffffffffffffffdfffffefffffffffffff3fffffffeffdfffff7fffdd7fffcbfffffbfffffffffffffffff7ffeffffffbffffffe7fffffffdfffffdfffffffffffffffffffefffffbefdfbfffffefffffffff7fefff 0x10000000400004000000000000000000000000000000000000000082082d003004040000000000000020000010000000000000c0000000100200000800022800034000004000000000000000008001000000400000018000000020000020000000000000000000100000410204000001000000000801000 0 r_294 g_294 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_297 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 1 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 395 [[0,2,1,3,4,5]] false 40 1 2 0x1fffffffffffffffffffffffdffffffffffffffffffff 0x200000000000000000000 0 r_297 g_297 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_308 : PLift (C1SliceCovered 6 395 [[0,2,1,3,4,5]] 40 6 29) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 395 [[0,2,1,3,4,5]] false 40 6 29 0x7 0 0 r_308 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_316 : PLift (C1SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 54 7 31) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] false 54 7 31 0xffffefff 0x1000 0 r_316 g_316 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_317 : PLift (C1SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 52 0 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] false 52 0 4 0x3ffffffffffffffffffffffffffffffffbffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffeffffdfffffffff 0x4000000000080040000000000000000000000000000000000000000000000000000000000000000088000000100002000000000 0 r_317 g_317 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_360 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 14 36) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 14 36 0x3fffffffffffffbffffffffffffffffff7bfffffdfffffffbffffffffffffff 0x4000000000000000000840000020000000400000000000000 0 r_360 g_360 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_363 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 41 16 34) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 41 16 34 0x1 0 0 r_363 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_382 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 14 20) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 14 20 0xff7fffffffeffffffdffff 0x80000000100000020000 0 r_382 g_382 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_386 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 3 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 3 4 0x4ffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffabffff7bfffff7fffffffffffffffffffffff7fffffffffffffffffffffffff77ffffffffffff 0x3000000000000000000000000000080000000000000000040000000000000000000000000000054000084000008000000000000000000000008000000000000000000000000088000000000000 0 r_386 g_386 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_418 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4).1 0 5000 false 0x3fb37fcffffffffdfffffffefffffffffbfffffffffefbffff7ff7fffffffffffffffffffffeffffefffffeffff7ffffffefff6fffffffffffbfafefffffeffdffffffffffffffffffff7f7ffffefffffffffffffffffff7bdffdfddfffffdfeffffffffffffffffffff 0x4c8030000000020000000100000000040000000001000000800800000000000000000000010000100000100008000000100090000000000040500000001002000000000000000000008080000100000000000000000008400020200000020000000000000000000000 0x40000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000020000020000000100000000000000000000 r_418 g_418 [(132,[4,10,9,1,0,7,3,11,12,5,2,8,6]),(147,[2,3,0,1,4,5,8,6,7,10,9,11,12]),(22,[10,12,4,8,5,0,2,9,1,6,7,11,3]),(1,[6,5,2,10,7,0,1,11,12,8,3,4,9]),(45,[3,2,1,0,4,5,8,6,7,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_419 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4).1 5000 5789) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 3 4).1 5000 789 false 0x1fffffffffffff 0 0 r_419 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_427 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 41 3 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 41 3 6 0xfffbfffdfdfff7ffffffefffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffed7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffff 0x40002020008000000100000000040020000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000020000000128000000000000000000000000000000000000000800000000000000000 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_427 g_427 [(184,[2,3,0,8,11,5,4,6,7,12,1,9,10])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_429 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 40 0 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 40 0 4 0x1ffffffffff3ffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffff 0x400000000800000000000000000000000000000000000000000000800000000000 0x800000000000000000000000000000000000000000000000000000000000000000 r_429 g_429 [(15,[3,8,6,4,5,0,11,1,2,7,9,12,10])] = true by decide +kernel)⟩

end Vizing13
