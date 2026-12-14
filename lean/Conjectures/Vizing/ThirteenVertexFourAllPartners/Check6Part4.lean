import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg32
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg33
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_257 : PLift (SeedCov 6 0) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 0 [[0,1,2,3,5,4],[0,1,2,4,3,5],[0,1,2,5,4,3],[0,1,3,2,4,5],[0,1,4,3,2,5],[0,1,5,3,4,2],[0,2,1,3,4,5],[0,3,2,1,4,5],[0,4,2,3,1,5],[0,5,2,3,4,1],[1,0,2,3,4,5],[2,1,0,3,4,5],[3,1,2,0,4,5],[4,1,2,3,0,5],[5,1,2,3,4,0],[0,1,2,4,5,3],[0,1,2,5,3,4],[0,1,3,4,2,5],[0,1,3,5,4,2],[0,1,4,2,3,5],[0,1,4,3,5,2],[0,1,5,2,4,3],[0,1,5,3,2,4],[0,2,3,1,4,5]] false 0x1 0 0 r_257 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_264 : PLift (C1SliceCovered 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 0 8) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 0 8 0x1ffffffffffffeffffbfffefefffdffff 0x10000400010100020000 0 r_264 g_264 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_275 : PLift (C1SliceCovered 6 139 [[0,1,3,2,4,5]] 42 5 38) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 139 [[0,1,3,2,4,5]] false 42 5 38 0xfffffffffffffffbfffffff 0x40000000 0 r_275 g_275 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_278 : PLift (SeedCov 6 143) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 143 [[1,0,2,4,3,5]] false 0x7ffedffffff7fffffffffefffffffffff7dfb5ffffdff7fe 0x1200000080000000001000000000008204a0000200801 0 r_278 g_278 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_299 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 2 3).1 5000 5844) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 2 3).1 5000 844 false 0xfffffff 0 0 r_299 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_301 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 5000 10000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 5000 5000 false 0xfffffffdffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffdffff3f 0x200000000000000000000000000000000000000000000000042000000020000c0 0 r_301 g_301 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_337 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3).1 0 4394) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3).1 0 4394 false 0xfffefffbfffffffffffffffffffffeffbfffffffffffffff7fffffbfbffffffbfffffff7ffffffbffbff35ffffffffffffffffffffffdffffffff77ef7ffffffffffffffffeffff7fffffdfbffffffffff6feff7ffffffbfffffffffffffffffdfffffefffffffffffffffffdfdfffff7df7ffffeb3effffedffffffffffffffffff7ef9fefffffffffefeffffffff7fffffff7fffffffffddffdfffdffffffffffdfffffffffffffeffff7fffffffffffffffffbffdfffffffffffffff7ffffeffffffffffffffddffdffffdffffc7dffffefffff7bffefffffffffffff7ffffffffefffffffffffefffffdffffffffffffffffdff7f7fbfffffdfffefdffbffeffffdffffffffffffffeffffffffbffeffeffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffff 0x1004000000000000000800000404000000000000008000000400400ca0000000000000000000000200000000001080000000000000000100008000002040000000000901008000000000000000000000000200000100000000000000000202000000208000010c100001200000000000000000081060100000000010100000000800000008000000000020000002000000000020000000000000100008000000000000000004002000000000000000800001000000000000002000200002000000000001000008400100000000000000000000001000000000001000002000000000000000020080800000002000102004000000020000000000000010000000040010010000000000000000000000000000000000000000000040000000000000010000000000000000 0x1000400000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000080000000040000000000000000000000000000000000000000000000000000000000000000000000200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000038200000000000000000000000000008000000000000000000000000000000000000000000000000004000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_337 g_337 [(43,[3,1,4,0,2,5,9,8,6,7,10,11,12]),(88,[3,1,4,0,2,5,9,8,6,7,11,10,12]),(106,[4,2,10,7,9,1,11,0,3,6,12,5,8]),(159,[4,3,2,1,0,5,9,6,8,7,10,11,12]),(44,[3,1,4,0,2,5,9,8,6,7,10,11,12]),(133,[4,3,2,1,0,5,9,6,8,7,10,11,12]),(186,[3,4,1,2,0,5,8,6,9,7,10,11,12]),(24,[4,3,2,1,0,5,6,8,9,7,10,11,12]),(118,[2,0,4,8,1,7,12,5,10,11,3,6,9]),(118,[1,0,3,6,2,9,12,5,11,10,4,8,7]),(85,[4,3,2,1,0,5,6,8,7,9,11,10,12]),(178,[6,1,11,5,10,2,8,0,4,7,3,12,9]),(126,[3,1,4,0,2,5,8,6,7,9,10,11,12]),(210,[4,3,2,1,0,5,6,8,9,7,10,11,12]),(84,[6,5,4,1,9,2,0,8,3,7,10,12,11]),(113,[3,4,1,2,0,5,8,6,7,9,10,11,12]),(16,[3,4,8,7,5,0,2,9,1,6,11,12,10]),(217,[4,3,2,1,0,5,6,8,7,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_339 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 3 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 50 3 4 0x1fffffffffffffffdeffffffefffe7ffffffffffffffffffffffffffffffffeffffffffddffdffbffffffffffffffffffffffffffdfffff7ffffffbffffffdffffffcff9fbfeffffffffff7ffffffffff7ffffffffffdfffffffffffffffffffeffff7fffff7fffffffffffdfffff7fdfffffefffffff77f5fffffffffff7ffffffffffffffffffffffffef5ffffcfefbbfffbffffff5ffffffeffff7bffdf9fffffbefffdfff7ffefffffff 0x21000000100018000000000000000000000000000000001000000002000200400000000000000000000000000200000800000040000002000000300604010000000000800000000008000000000020000000000000000000100008000008000000000002000008020000010000000880a00000000000800000000000000000000000010a00003010440004000000a0000001000004002060000041000200080010000000 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000 r_339 g_339 [(141,[3,4,1,2,0,5,7,6,8,9,11,10,12]),(42,[4,3,2,1,0,5,8,6,7,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_347 : PLift (C0SliceCovered 6 799 [[0,1,3,2,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5]] 2 19) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 799 [[0,1,3,2,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5]] false 2 19 0x7f 0 0 r_347 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_350 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 43 10 34) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 43 10 34 0x7ffffffffff 0 0 r_350 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_358 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 9 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 9 10 0xffffffffffffffffffffffffbfffffffffdffffffffffffffffbfffffffffffffffffffffffffffbfffffffff77ffffffcfffffffffffffffffdffffbffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x40000000002000000000000000040000000000000000000000000004000000000880000003000000000000000002000040000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000 0 r_358 g_358 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_362 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 41 5 16) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 41 5 16 0x3fffffff7fffffffffffbfbfffffffffffffffff7fffffffffc7ffffffffffffffffffffffdfffffffffffffffffffffffffffffefdfffffefff7fffbffffffffffdffffffffff7ffff 0x8000000000004040000000000000000080000000003800000000000000000000002000000000000000000000000000001020000010008000400000000002000000000080000 0 r_362 g_362 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_373 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 12 31) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 12 31 0x3fffff 0 0 r_373 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_374 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 48 0 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 48 0 5 0x7dfffffffffffffffe7fffbfff7fff7fffffffffffff7fffffffffeff7fffffffffffefffffffffffffffffff7ffffffffffbffdfd7ffffff 0x2000000000000000180004000800080000000000000800000000010080000000000010000000000000000000800000000004002028000000 0 r_374 g_374 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_380 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 9 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 9 12 0x3fffffffdfffffdfffffffffff7ffffffffffffffffffffffffffeffffffff 0x200000200000000000800000000000000000000000000100000000 0 r_380 g_380 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_399 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 41 4 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 41 4 9 0x1ffaffefffffffffffffffffffff 0x5001000000000000000000000 0 r_399 g_399 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_400 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 41 9 30) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 41 9 30 0x7ffffff 0 0 r_400 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_408 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 2 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 2 3 0x7fffffffff7ffffffffffffffff 0x80000000000000000 0 r_408 g_408 [] = true by decide +kernel)⟩

end Vizing13
