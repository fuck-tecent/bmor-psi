import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg31
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg32
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_284 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 3 4).1 5000 6110) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 3 4).1 5000 1110 false 0x1ffffffffffff 0 0 r_284 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_291 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 48 0 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 48 0 5 0x3fffefebfffffffffffffffffff7ffffffbfefffffffffffffffdfffffffff 0x1014000000000000000000080000004010000000000000002000000000 0 r_291 g_291 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_303 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 0 5000 false 0x7fffffff7fff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff3ff7fffffff7fbffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffdfffffffffffefffffffffffffaffffffffffffffffbebffffffffffffffffffffffffffffffffffffefffffffdffffffefff7ffffff3ffffffffefffeff7fffffeffffffffbff 0x8000800000000000000020000000000000000000000000000000000000000000000000c0080000000804000000000000800000000000000000200000000000000000000000000000000001000000000000000000000040000000200000000000100000000000005000000000000000041400000000000000000000000000000000000010000000200000010008000000c000000001000100800000100000000400 0 r_303 g_303 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_322 : PLift (C1SliceCovered 6 527 [[0,2,1,3,4,5]] 44 7 38) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 527 [[0,2,1,3,4,5]] false 44 7 38 0x7fffffffffffffffffefdfffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffeffefff 0x100000000000000000000000000000000000000080002000000000000000000000000001000000000000100000000000000000000000000001001000 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_322 g_322 [(130,[0,1,2,3,4,5,6,7,8,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_332 : PLift (C0SliceCovered 6 655 [[1,0,2,4,3,5]] 1 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 655 [[1,0,2,4,3,5]] false 1 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff9fffefffefffffffffffffffffffff7ffbffffffffffffffffffffffffeffffffe 0x2000000000000000000000600010001000000000000000000000800400000000000000000000000010000001 0 r_332 g_332 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_333 : PLift (C0SliceCovered 6 655 [[1,0,2,4,3,5]] 7 23) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 655 [[1,0,2,4,3,5]] false 7 23 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_343 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 48 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 48 0 2 0x1ffeffffffffffffffffffff5fbfffffffffffffffffdfffffefffffffffffffffdfcffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffeefffffdfffffffb7ffffdffffbffffffb99dfffff7ffffdfffbffffff7fffffffbffffdffffffffffff 0x100000000000000000000a040000000000000000020000010000000000000002030000000000000000000000000080080000000000000000000000000000000000000000110000000000000480000200004000000466200000800002000400000080000000400002000000000000 0x20000000000000000000000000000000000000000000000000000000000000000000000000000 r_343 g_343 [(19,[3,4,1,2,0,5,8,9,6,7,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_345 : PLift (C0SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 2 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 2 10 0x1 0 0 r_345 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_351 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 0 1 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffff7fffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffbfffffffffffffffff 0x4000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000200000000001000100000000000000000080000000000000000000000000000000000000000001000000000000080000000000000000000000000000000000040001000000000000000000000000400000000000000000 0 r_351 g_351 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_361 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 41 0 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 41 0 5 0x3fffffbffffffff7fffffffffff5fffffffffffffbffffffafffffffffffffffbfdd7efff7fffffffbfffffff7fffffbffffffffffffff7ffeffffffffffffffdffffff7ffffdbf9ffebfdfffffbfffffffffffffff3dfffff 0x400000000800000000000a00000000000004000000500000000000000040220100080000000400000008000004000000000000008001000000000000002000000800002406001402000004000000000000000c200000 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_361 g_361 [(244,[0,2,1,3,5,4,9,10,6,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_365 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 40 1 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 40 1 5 0x7ffffd3f7fffffffefdffffdfffffffdbffbfdffffff5fffffffffffff7ffffffffffffffffffffffffff7bffffff7fffffffffff4fffff7ffffd7fffdffffffffffefffffefffffffffffffffffffffffeefffffffffffffffffff7fbfffff6ffff77ff7ffbf7ffcfdfdfdffffffffdffbffdf7ffdffffdffffcffffffffffffffffffbfffefffffffffffdffffbffffffffffffffbfeffdfff7f6fffffffffdffcffffffff3fdfeffffff7fff7fffdffffffeffffffffeff 0x240800000001020000200000002400402000000a000000000000080000000000000000000000000084000000800000000000b0000000000280002000000000010000010000000000000000000000011000000000000000000080400000900008800800408003020202000000002004002080020000200000000000000000000000400010000000000020000400000000000000401002000809000000000200300000000c0201000000800000000000000000000000100 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080002000000100000000000 r_365 g_365 [(2,[0,2,1,3,5,4,9,10,6,7,8,11,12]),(8,[0,2,1,3,5,4,9,11,10,6,7,8,12]),(154,[0,2,1,3,5,4,10,11,6,7,8,9,12]),(5,[0,2,1,3,5,4,10,11,6,7,8,9,12]),(4,[0,2,1,3,5,4,10,11,6,7,9,8,12]),(7,[0,2,1,3,5,4,9,10,11,6,7,8,12]),(3,[0,2,1,3,5,4,9,10,6,7,8,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_370 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 0 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 0 4 0x7fffffffffbffffffeffffffffffffffffffffdffffcffeffffdfffffeffffffffbfffff6ffff7ffff7fffffff7fbfffffffffffffffffffffffffffffff 0x400000010000000000000000000020000300000002000001000000004000009000080000800000000040000000000000000000000000000000 0x100000000000000000000000000000000000000000008000000000000000000000000000000000 r_370 g_370 [(222,[0,1,2,3,5,4,6,7,9,10,8,11,12]),(91,[0,1,2,3,5,4,6,7,9,8,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_403 : PLift (C0SliceCovered 6 16417 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,4,2,3],[0,1,5,4,3,2],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[4,5,2,3,0,1],[4,5,2,3,1,0],[5,4,2,3,0,1],[5,4,2,3,1,0],[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,4,5,3,2],[1,0,5,4,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 16417 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[0,1,4,5,2,3],[0,1,4,5,3,2],[0,1,5,4,2,3],[0,1,5,4,3,2],[1,0,2,3,5,4],[1,0,3,2,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5],[4,5,2,3,0,1],[4,5,2,3,1,0],[5,4,2,3,0,1],[5,4,2,3,1,0],[1,0,3,2,5,4],[1,0,4,5,2,3],[1,0,4,5,3,2],[1,0,5,4,2,3],[1,0,5,4,3,2],[2,3,0,1,5,4]] false 0 1 0x3fffffff7 0x8 0 r_403 g_403 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_407 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 0 2 0x7ffffffffffffffffffffffffff 0 0 r_407 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_409 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 3 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 3 4 0xfffeffff7fffffff7ffffffffffff7ffffffffffefe3ffdffffffffdffffffffffffffff 0x1000080000000800000000000080000000000101c0000000000020000000000000000 0x20000000000000000000000000 r_409 g_409 [(180,[12,8,11,5,4,0,7,2,1,9,10,6,3])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_412 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 8 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 8 10 0x1ff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff 0x8000000000000000000000000000000000800000000000000000000000000000000000000000000000 0 r_412 g_412 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_423 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 6 9) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 44 6 9 0x1fdffffbfffffffebffffffffffffefffffdffffffffffbf6dfffff 0x20000400000001400000000000010000020000000000409200000 0 r_423 g_423 [] = true by decide +kernel)⟩

end Vizing13
