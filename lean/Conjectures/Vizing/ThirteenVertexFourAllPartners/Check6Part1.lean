import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg29
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_268 : PLift (SeedCov 6 33) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 33 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[1,0,3,2,5,4],[2,3,0,1,5,4],[2,3,1,0,5,4],[3,2,0,1,5,4],[3,2,1,0,5,4]] false 0x1 0 0 r_268 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_271 : PLift (C0SliceCovered 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 1 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 1 12 0x7f 0 0 r_271 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_280 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 50 0 1 0x1ffffffefffdbfff7fffffffffeffffffdfffffdffff7fffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffffffbe 0x100024000800000000010000002000002000080000000000000000000000000000000400020000000000000000000000001000000000000000000000400000000000000041 0 r_280 g_280 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_288 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 6 42) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 50 6 42 0xf7ffff7efffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffefffffffffff 0x80000810000000000000800000000000000000000000000000000000000000000000000000840000000000000000000000000000 0x100000000000 r_288 g_288 [(190,[0,2,1,4,3,5,6,7,8,10,9,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_289 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 49 0 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 49 0 7 0x3fffffffffffffeffffffffffffffbfffff5fffffffffffefffffffffffdffffffffffffffffffffff7ffffefffffbfffffffffffffffffffffffbffffffffffffffefffffffffffbffffffff7ffffffffffffffff 0x100000000000000400000a00000000000100000000000200000000000000000000008000010000040000000000000000000000040000000000000010000000000040000000080000000000000000 0 r_289 g_289 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_311 : PLift (C0SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 1 2) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] false 1 2 0xfffffff 0 0 r_311 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_318 : PLift (C1SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 52 4 31) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] false 52 4 31 0x3fffffffffffffffffffffffffffffffffffffffffefdffefffffffffffffffffffdffffffdfffffffff7fffffffffdfdfffffffffff 0x102001000000000000000000020000002000000000800000000020200000000000 0 r_318 g_318 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_319 : PLift (C0SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 2 17) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] false 2 17 0xffffffffffffffffffffffffff 0 0 r_319 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_323 : PLift (C0SliceCovered 6 527 [[0,2,1,3,4,5]] 2 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 527 [[0,2,1,3,4,5]] false 2 5 0x7ffffffffffffffffff9ffd5ff3fdfffffffffffffff47ffffffffffffffffffdffffabefffff3fffe7ffffefffff7fbfffffffffffffffffeffffeff6feffffffffff7fffffffffeffffffefffffffefff79ffffff9ffffffffffffbf777fffff 0x6002a00c02000000000000000b80000000000000000002000054100000c00018000010000080400000000000000000100001009010000000000800000000010000001000000010008600000060000000000004088800000 0 r_323 g_323 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_324 : PLift (C0SliceCovered 6 527 [[0,2,1,3,4,5]] 5 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 527 [[0,2,1,3,4,5]] false 5 10 0x1fffffffffffffffffffffffffffffffffffffffeffffffeffbbfffffffffffffffffffff 0x100000010044000000000000000000000 0 r_324 g_324 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_330 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 10000 10572) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 10000 572 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_340 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5).1 0 5000 false 0x1dffffdbb9ffffffff3ddffffffffefdfffffffffffffffbbfffff3ffdffffbfffbfffd1f97fdffffffeb3fffeffffffffb9ff7fffffffefffffabfffffffffdfffffbbffefffffffffbfffffffefaffeffffffffffffffffdfffffffff7fffbfffffffffbfbefffdfffffffffffffdfdfffffbffffff7fbfffffffffefffafff7ffffffffffffffff7f9ffffdffefff7fffffffffffdfefffffffdffffddefdfdffffff7fbfdbfafbffff6fd7ffffffffeffffefffff7dcffedffffffeffff7fffffffe7fffffffffffffffffffbfffffffffffffebffff 0x244600000000c2200000000002000000000000000440000000020000400040002e0680200000014c0001000000004600800000001000005400000000020000044001000000000400000001050010000000000000000200000000080004000000000400100020000000000000202000004000000004000000000100050008000000000000000080600002000000800000000000201000000020000221020200000080402405040000902800000000100000000000220012000000100008000000018000000000000000000040000000000000140000 0x20000000000000000000000000001000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000800000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000001000008010000000000000000000000000000000000000000000000000000000000000000 r_340 g_340 [(124,[3,1,4,0,2,5,6,7,8,11,9,10,12]),(79,[3,4,1,2,0,5,6,7,8,10,9,11,12]),(87,[3,4,1,2,0,5,9,10,6,7,8,11,12]),(41,[3,1,4,0,2,5,8,9,6,7,10,11,12]),(100,[6,1,4,0,2,8,11,10,3,12,5,9,7]),(125,[3,4,1,2,0,5,8,6,7,10,9,11,12]),(166,[3,4,1,2,0,5,8,6,7,9,11,10,12]),(179,[3,4,1,2,0,5,9,6,8,7,10,11,12]),(117,[6,5,4,1,7,2,0,8,3,10,9,12,11]),(14,[3,1,4,0,2,5,6,7,8,10,9,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_397 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 42 13 34) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 42 13 34 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_398 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 41 0 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 41 0 4 0x3fffffffffffffffffffffffffffffffffffffff 0 0 r_398 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_404 : PLift (C0SliceCovered 6 16417 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,4,2,3],[0,1,5,4,3,2],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[4,5,2,3,0,1],[4,5,2,3,1,0],[5,4,2,3,0,1],[5,4,2,3,1,0],[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,4,5,3,2],[1,0,5,4,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4]] 1 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16417 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,4,2,3],[0,1,5,4,3,2],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[4,5,2,3,0,1],[4,5,2,3,1,0],[5,4,2,3,0,1],[5,4,2,3,1,0],[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,4,5,3,2],[1,0,5,4,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4]] false 1 7 0x3ffffffeffffff 0x1000000 0 r_404 g_404 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_417 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3).1 5000 6040) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3).1 5000 1040 false 0x7fffffffffff 0 0 r_417 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_428 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 41 6 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 41 6 17 0xfffffffffffffffffffff 0 0 r_428 #[] [] = true by decide +kernel)⟩

end Vizing13
