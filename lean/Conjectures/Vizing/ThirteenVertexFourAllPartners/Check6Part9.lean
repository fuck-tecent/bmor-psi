import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg37
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg38
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_283 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 3 4).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 3 4).1 0 5000 false 0x1ffffcfffffffffffdfffffffffffffffffffeffeffff9effffdffdffffffffffffffbfffffffffffffffe7fdfbffffffffffffffffffffffffffeeffffffffffa777ffffffffffffffffffff 0x3000000000002000000000000000000010010000610000200200000000000000400000000000000018020400000000000000000000000000110000000000588800000000000000000000 0 r_283 g_283 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_285 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 4 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 50 4 5 0x7f7ffffefbfffffffffffffffffffffffffffefffffffffffdfffffffe7fffffffffdffffffffffffffffffffffffdffffffefffffffffffffffffffffffffff7ffbefffffffffffffffffffffffdffffff7ffff7fffffffffffebfffffdffffdfdffffff6ffffffffffffffffffffffffdfdbffffffffff 0x8000010400000000000000000000000000010000000000020000000180000000000000000000000000000000000200000010000000000000000000000000008004100000000000000000000000200000080000800000000000140000020000202000000900000000000000000000000020240000000000 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_285 g_285 [(145,[0,2,1,4,3,5,7,6,8,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_305 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 10000 11997) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 10000 1997 false 0x1fffffff 0 0 r_305 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_327 : PLift (C1SliceCovered 6 655 [[1,0,2,4,3,5]] 36 1 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 655 [[1,0,2,4,3,5]] false 36 1 2 0x1fffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffffff7f9ffffffdffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffddffffff 0x8000008000000000000000000000000000000000000000000000000000000000000001000000220000000000000000000000000000000000000000000000000000000000000000000000000000000040200000008060000002000000000040000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000022000000 0 r_327 g_327 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_344 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 48 2 22) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 48 2 22 0x1ff7dfff77ff 0x820008800 0 r_344 g_344 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_348 : PLift (SeedCov 6 907) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 907 [[0,1,3,2,4,5],[0,2,1,3,4,5],[0,3,2,1,4,5],[4,1,2,3,0,5],[0,2,3,1,4,5],[0,3,1,2,4,5],[4,1,3,2,0,5],[4,2,1,3,0,5],[4,3,2,1,0,5],[4,2,3,1,0,5],[4,3,1,2,0,5]] false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000004000000000000000000000000000000000 0 r_348 g_348 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_357 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 8 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 8 9 0x3ffffffffffdfffffffffff7feffe7fefffffffffff7f7fffffffffffffffffffffff7dfffffffffffffffffffffffff7fffffffffffefffffffffeffffffffffffffdfffffffffbfffffffdfffffffffdffffffffb7ffbfbfffffbfff 0x2000000000008010018010000000000080800000000000000000000000820000000000000000000000000000000000000100000000010000000000000020000000004000000020000000002000000000800404000004000 0x800000000000000000000000000000000000000000000000000000000000000000000000004000000000000000 r_357 g_357 [(11,[0,2,1,3,5,4,8,9,11,10,6,7,12]),(105,[0,2,1,3,5,4,8,9,11,10,6,7,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_366 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 40 5 33) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 40 5 33 0xffffafffffffffffffffffffdfdffffffffffffffdfffff7ffffffffffffffffff7feffbffffbfffffffdffffdffffffffffffff7fffffbffffeffbffffffffffffffffffffffbfffffffffffe7fffeffffffffffffefffff7fffbffffef3fdffff7fbbffffefffff7fbbfffffffffbfbffffcffffffff7ffbffff7ffffdffffeffbffffffffffffffffbffdffff 0x5000000000000000000020200000000000000200000800000000000000000080100400004000000020000200000000000000800000400001004000000000000000000000040000000000018000100000000000010000080004000010c02000080440000100000804400000000040400003000000008004000080000200001004000000000000000040020000 0 r_366 g_366 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_367 : PLift (C0SliceCovered 6 4235 [[0,2,1,3,5,4]] 4 24) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 4235 [[0,2,1,3,5,4]] false 4 24 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_375 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 48 5 19) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 48 5 19 0x7fff9e7ff7ffffffbffffff7fff 0x61800800000040000008000 0 r_375 g_375 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_376 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 0 2 0x7fffffffffffffffffffffffffffffffffffffffffffff 0 0 r_376 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_401 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 8 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 8 10 0x1ffffffffff 0 0 r_401 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_402 : PLift (C0SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 10 21) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 10 21 0xffffffff 0 0 r_402 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_406 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 48 2 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 48 2 11 0xfffffbffffdffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffbfffffffdfffffffffffefefbff7fffffffffffffffffffffffffffffffffffffffffeffff7fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffeffffffffffffffdffffffff 0x400002000000000000000000000000000000000000800000000000004000000000000000000000000200000000000000800000000000000000000000040000000200000000000101040080000000000000000000000000000000000000000010000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000100000000000000200000000 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_406 g_406 [(89,[1,10,0,4,2,8,3,11,5,12,9,6,7])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_410 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 4 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 4 6 0x1ffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff 0x40000000000000000 0 r_410 g_410 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_421 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 5 6).1 0 5000 false 0x3fffbbffffffffffffddfffffe7fe7dfdffffefffffffffeffffffbdff7ffffdffbfffffefffffffffffffffff7bfffffffffffffff9f9ffffffffffffffffffffdffffffffffede7fbfffffff7fffffffffffff 0x44000000000000220000008008202000000000000001000000420080000200400000100000000000000000840000000000000006020000000000000000000020000000000021804000000080000000000000 0x10010000000010000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000 r_421 g_421 [(187,[1,0,7,8,11,4,5,9,10,12,2,3,6]),(191,[3,2,1,0,4,5,7,6,8,9,10,11,12]),(13,[12,9,7,4,5,0,1,11,2,6,8,10,3]),(142,[3,2,1,0,4,5,7,6,9,8,11,10,12]),(12,[12,9,7,4,5,0,1,11,2,6,8,10,3])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_426 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 41 0 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 41 0 3 0xdffffdfffff7ffffffffbfffffffffffffdfffffdffffffffffdffffffffffff7fffffffffffffd 0x2000020000080000000040000000000000200000200000000002000000000000800000000000002 0 r_426 g_426 [] = true by decide +kernel)⟩

end Vizing13
