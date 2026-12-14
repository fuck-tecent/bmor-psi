import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg35
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg36
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_269 : PLift (C1SliceCovered 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 48 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 48 0 2 0x7fff 0 0 r_269 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_270 : PLift (C1SliceCovered 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 48 2 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 51 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 48 2 11 0x1ffffffffffffffffff 0 0 r_270 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_282 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 50 2 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 50 2 3 0x7fffff7fffffdfffff7fff7fffffffffffffffffffffbfbbffdffffaff7f3fcfbdeffff6ffffffffff7fffbffffffffffffffffdfffffebdfffffffffdff 0x800000200000800080000000000000000000004044002000050080c030420000090000000000800040000000000000000200000142000000000200 0x1000000000000000000000000000000000000000000000000000000000 r_282 g_282 [(207,[0,2,1,4,3,5,8,6,7,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_287 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 5 6).1 5000 6215) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 275 [[0,2,1,4,3,5]] 50 5 6).1 5000 1215 false 0x1ffffff 0x2000000 0 r_287 g_287 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_290 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 49 7 40) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 49 7 40 0x3fffffffffffff7feffff7 0x80100008 0 r_290 g_290 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_304 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 5000 10000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 4 5).1 5000 5000 false 0x3ffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffffffffffffffff 0x2000000000000000000000000000000000000000000080000000000000800000000000000000 0 r_304 g_304 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_312 : PLift (C1SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 52 0 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] false 52 0 6 0x1fffffffffffffffffffffffffffffffffffff 0 0 r_312 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_315 : PLift (C1SliceCovered 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] 54 0 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 519 [[0,1,2,4,3,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[0,2,1,4,3,5],[1,0,2,4,3,5],[2,1,0,4,3,5],[1,2,0,4,3,5],[2,0,1,4,3,5]] false 54 0 7 0x7ffffffffffffffffffffffbffdf 0x40020 0 r_315 g_315 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_336 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2).1 2717 2857) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2).1 2717 140 false 0x1fffff7ff74fffff 0x8008b00000 0 r_336 g_336 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_341 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5).1 5000 6460) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 4 5).1 5000 1460 false 0xfff7fffffffffbfffffffffdffffeffffeffffffffff 0x80000000004000000000200001000010000000000 0 r_341 g_341 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_354 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 4235 [[0,2,1,3,5,4]] 42 2 3).1 3696 3968) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 4235 [[0,2,1,3,5,4]] 42 2 3).1 3696 272 false 0x3fffffffffffffffffffffffffeffffffe 0x10000001 0 r_354 g_354 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_371 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 50 4 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 50 4 5 0xfffffffffffffffffffffffbefffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffbfdffffffffffffffdffff7ffffffffffffdfefffeffffffffffff7fffffffffffffefffdf6fffffffffffffffffff7fffff7ffffeffffffffffffffffffffffffbfffffffffebfffdbfffffffffffffdffffffffffffffffffffffffffffffdfffffffff 0x4100000000000000000000000000000400000000000000000100000000000000000000000000000000000402000000000000002000080000000000002010001000000000000800000000000001000208000000000000000000080000080000100000000000000000000000040000000001400024000000000000020000000000000000000000000000002000000000 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_371 g_371 [(170,[1,0,3,2,5,4,6,10,7,8,9,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_381 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 46 12 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 46 12 14 0xf7fe7b9fff7fffff7ffffffffffffffffffffffdffffffdfffffffffff 0x801846000800000800000000000000000000002000000200000000000 0 r_381 g_381 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_387 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 4 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 4 5 0x3fffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffff 0x200000000000080000000001000000000000000000000000000000000000000000 0 r_387 g_387 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_395 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 42 5 8) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 42 5 8 0x7effffff7fffffffffbffffffdfffffbefffed 0x1000000800000000040000002000004100012 0 r_395 g_395 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_416 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 2 3).1 0 5000 false 0x3dfef83ffffffffdf7fffffffffffffffffffffaffffffffffffff79fffffdffdffffffbffbfffff7ecffffffdffffffffffefdfffffffffeffffe7fffffffffffdffffffffffffffffffffffeffffff7bfffffffffffffffffffffffffffffffffffffef 0x20104400000000208000000000000000000000100000000000000860000020020000004004000000130000002000000000010000000000000000180000000000020000000000000000000000100000084000000000000000000000000000000000000010 0x3800000000000000000000000000000000400000000000000000000000000000000000000008000000000000000000000200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_416 g_416 [(192,[1,3,0,2,5,4,11,9,10,6,8,7,12]),(90,[2,0,3,1,5,4,8,9,7,6,11,10,12]),(158,[11,8,7,1,0,4,10,5,9,2,3,12,6]),(107,[12,8,10,5,4,0,7,1,2,9,6,11,3]),(95,[11,8,7,1,0,4,10,5,9,2,3,12,6]),(183,[11,7,8,0,1,4,5,10,9,3,2,12,6]),(21,[11,8,7,1,0,4,9,5,10,2,3,12,6])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_425 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 11 22) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 44 11 22 0x1 0 0 r_425 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_430 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 40 4 19) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 40 4 19 0xfffff 0 0 r_430 #[] [] = true by decide +kernel)⟩

end Vizing13
