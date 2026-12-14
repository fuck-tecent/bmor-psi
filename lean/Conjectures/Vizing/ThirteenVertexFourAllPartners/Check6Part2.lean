import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg29
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg30
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg31
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_262 : PLift (SeedCov 6 15) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 15 [[0,1,2,3,5,4],[0,2,1,3,4,5],[0,2,1,3,5,4]] false 0x7ffdff 0x200 0 r_262 g_262 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_293 : PLift (C0SliceCovered 6 275 [[0,2,1,4,3,5]] 4 29) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 275 [[0,2,1,4,3,5]] false 4 29 0x7ffffeffffffffdfffffff7 0x100000000200000008 0 r_293 g_293 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_320 : PLift (C0SliceCovered 6 527 [[0,2,1,3,4,5]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 527 [[0,2,1,3,4,5]] false 0 1 0xffffffffff7deffdfbff 0x8210020400 0 r_320 g_320 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_321 : PLift (C1SliceCovered 6 527 [[0,2,1,3,4,5]] 44 0 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 527 [[0,2,1,3,4,5]] false 44 0 7 0x3af7f3fffffffffffffffffffffffffffbfffffffffbffffdfffff7ffffffffffffffffdffe3f96fffefbfffffdfbffffffbfdffdfedfffffffffff7fffffffffeddfffffffffdffffffffffff7ffffffffff7fffffbf77bfbefffffffffffffffffffffddfff7ffdbfffffcfffff7fffffffefcffffdffffeff7fffbfbeffffff5fbff9effffffdfffffffffcfbffff7fffffffffffffffffef 0x5080c000000000000000000000000000400000000040000200000800000000000000002001c06000000400000204000000402002012000000000008000000000122000000000200000000000080000000000800000408840410000000000000000000002200080024000003000008000000010300002000010080004041000000a0400610000002000000000304000080000000000000000010 0x90001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_321 g_321 [(97,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(94,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(97,[0,2,1,3,4,5,7,6,8,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_325 : PLift (C0SliceCovered 6 527 [[0,2,1,3,4,5]] 10 31) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 527 [[0,2,1,3,4,5]] false 10 31 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_328 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 0 5000 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffff9ffffffffeeffffffffffffcfffffff7fffff9fffffffefffffbffffffff3ffffffbffffffffffffffffffffffffffffffffffffffffffffff9fffbffffffffffffffffefef7fff7ffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffeffffffb7ffffbffffffffffffff7ffffffffffffffeffffffff9f1fffffffdfffffeffffffffffff7ffff 0x110000000600000000110000000000003000000080000060000000100000400000000c0000004000000000000000000000000000000000000000000000060004000000000000000010108000800000000000000000000000000600000000000000000000000000000000200000000000000000000000000100000000000000100000048000040000000000000080000000000000010000000060c0000000200000100000000000080000 0x20000000000000000000000000000000 r_328 g_328 [(182,[1,0,2,4,3,5,6,8,7,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_331 : PLift (C1SliceCovered 6 655 [[1,0,2,4,3,5]] 36 3 22) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 655 [[1,0,2,4,3,5]] false 36 3 22 0xffffffffffffff 0 0 r_331 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_352 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 1 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 1 2 0xfffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff6fffffffffffffffffffbffffff7fffffdffffffffffffffffffffffbfffffffffffffbffffffffffdffffffff7ffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffff 0x800002000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000009000000000000000000040000008000002000000000000000000000040000000000000400000000002000000008000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000400000000000000000000000000000 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_352 g_352 [(86,[0,2,1,3,5,4,9,10,6,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_353 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 4235 [[0,2,1,3,5,4]] 42 2 3).1 0 3696) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 4235 [[0,2,1,3,5,4]] 42 2 3).1 0 3696 false 0xfffffffffffff7f9ffdffffffffffffffffffffffffbffffffff7ff7ffffffffffffffffdfff7fff77fffffbffffffffffffffffffdffffff9ffffff7dffffbfffffffffffffffffffffffff7fffbfffffefefbf6fffffdfffffffffffffffeffbdffffffffffffffffffffffffffffff9fffffffbffffffff7ffffffbffefffffffffffffffffffffffffffffffffffffdffffffffdff5fefffffffdfffffff77fffffbfffffffbfffbffffffeefff7fffff7fff7ffbfffffffdbfe7fff6ffee7febff7ffefffffffff7fffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffdfffbfffffffffffffffdfbfffffffffffffffffffffffffffdfffffffef7fbffcffffffffffffffffff7fffebf5ff4bffffff7ffeffffffffffffffffffdffff9e7ffbefffffffffffff7 0x8060020000000000000000000000004000000000008000000000000000020008000880000040000000000000000002000000600000082000040000000000000000000000000800040000010104090000020000000000000001004200000000000000000000000000000060000000400000000800000040010000000000000000000000000000000000000200000000200a01000000020000000880000040000000400040000001100080000080008004000000024018000900118014008001000000000800000000000000000000000000000000000000000008000000000040000000000000002000400000000000000020000000000000000000000000000020000000108000030000000000000000008000140a00b4000000800100000000000000000020000618004100000000000008 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_353 g_353 [(104,[0,2,1,3,5,4,10,11,6,7,8,9,12]),(245,[0,2,1,3,5,4,10,11,6,7,8,9,12]),(93,[0,2,1,3,5,4,9,10,6,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_355 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 3 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 3 6 0x3ffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffd7ffffffffffffffffffe7fffffffffffffffffffffffffffdf7ffbfefffefffffffffffffff7ffffffffffffffffff7fffffffffffffffffffffff49fffffffffffefffffffff7ffffffdfbffffffffffffffffbffffffbffffffffffeffffffffffffffffffeffffffffffffdff47dffffffe7ffffffffffbfdfffffffbffbf 0x100000000000000028000000000000000000180000000000000000000000000000000040100010000000000000008000000000000000000800000000000000000000000360000000000010000000008000000204000000000000000040000004000000000010000000000000000001000000000000200b82000000180000000000402000000040040 0x2080000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_355 g_355 [(111,[0,2,1,3,5,4,10,11,6,7,8,9,12]),(177,[0,2,1,3,5,4,9,10,11,6,7,8,12]),(176,[0,2,1,3,5,4,9,10,6,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_379 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 6 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 6 9 0x3ffffffffffffffffffffffdffffffffffff 0x2000000000000 0 r_379 g_379 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_383 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 20 38) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 20 38 0x7 0 0 r_383 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_385 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 2 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 2 3 0x1fffffffffffffff7f7fffffffffffffffffffffeffffffffffffffffffffffbffffffffffffffffffffffff57fffffff7ffffffffffffffffffffffffffffffbbfffffffffffffffffffffff 0x808000000000000000000000100000000000000000000004000000000000000000000000a8000000080000000000000000000000000000004400000000000000000000000 0 r_385 g_385 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_391 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 43 0 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 43 0 10 0xfffffff 0 0 r_391 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_394 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 42 2 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 42 2 5 0x1fffffffffffffffffffffffffffff7bffffffffffffff 0x8400000000000000 0 r_394 g_394 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_414 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 13 28) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 13 28 0x7ffff 0 0 r_414 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_420 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 4 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 44 4 5 0xfffffffffffffffffffbffffffffffedfffffffffffff 0x40000000000120000000000000 0 r_420 g_420 [] = true by decide +kernel)⟩

end Vizing13
