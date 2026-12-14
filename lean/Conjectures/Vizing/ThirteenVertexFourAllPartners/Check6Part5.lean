import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg33
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg34
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_261 : PLift (SeedCov 6 11) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 11 [[0,1,2,3,5,4],[0,1,3,2,4,5],[0,2,1,3,4,5],[0,3,2,1,4,5],[0,2,3,1,4,5],[0,3,1,2,4,5],[0,1,3,2,5,4],[0,2,1,3,5,4],[0,3,2,1,5,4],[0,2,3,1,5,4],[0,3,1,2,5,4]] false 0x7 0 0 r_261 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_263 : PLift (C0SliceCovered 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 19 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 0 1 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_267 : PLift (SeedCov 6 31) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 31 [[0,1,2,3,5,4],[0,1,3,2,4,5],[1,0,2,3,4,5],[0,1,3,2,5,4],[1,0,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 0x3ffeffbf 0x10040 0 r_267 g_267 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_274 : PLift (C1SliceCovered 6 139 [[0,1,3,2,4,5]] 42 0 5) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 139 [[0,1,3,2,4,5]] false 42 0 5 0x3fffff9fffffffbff7ffffffffffffffffffdffffffffbff 0x600000004008000000000000000000200000000400 0 r_274 g_274 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_296 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 0 1).1 5000 7554) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 0 1).1 5000 2554 false 0x1ffffffffffffbfffffffffffffffffffeffefffffbffffffffdfbfffffdfffffffffff7ffffffffffffffffffffffffffffffffbfffffff 0x400000000000000000001001000004000000002040000020000000000080000000000000000000000000000000040000000 0 r_296 g_296 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_300 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 0 5000 false 0x3fff7fffffffffffffffffffdffefdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffff7ffffffffffffffffffffbffbfeff7ffffffbfffff7ffffffffffffffffeffffffffffffffffffffffffdfffffffffffffffffffffffffefffffff 0x800000000000000000002001020040000000000000000000000000000000000000000000000000000000000008000010000000008000000000000000000004004010080000004000008000000000000000010000000000000000000000002000000000000000000000000010000000 0 r_300 g_300 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_306 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 5 6).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 5 6).1 0 5000 false 0x7ffffffffffffffff7ffffffffffbfffffff9fffffffffffffffffffffffffffffffffffffffffffffffff 0x800000000004000000060000000000000000000000000000000000000000000000000 0 r_306 g_306 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_314 : PLift (C0SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 3 27) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] false 3 27 0x1ffffffffe 0x1 0 r_314 g_314 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_326 : PLift (C1SliceCovered 6 655 [[1,0,2,4,3,5]] 36 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 655 [[1,0,2,4,3,5]] false 36 0 1 0x1ffffffffbffffffffffffffbffff9fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdffffdffffffffffffffffffffffffffffffffffeffffffffeffffff7fbfffffffffffffff 0x400000000000000400006000000000001000000000000000000000000000000000000000000000000000000000002000020000200000000000000000000000000000000001000000001000000804000000000000000 0 r_326 g_326 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_338 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3).1 4394 5469) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 2 3).1 4394 1075 false 0x7fdffffdffffbffffffefffffdfffffff7fbfffffffefffffeffffffffffffffffffffffffbeffffffff7fffff7fffffffffffffffffffffffffffdffffffffffffffffff 0x200002000040000000000002000000080400000001000001000000000000000000000000410000000080000080000000000000000000000000002000000000000000000 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_338 g_338 [(20,[3,4,1,2,0,5,9,6,7,8,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_349 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 43 0 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 43 0 10 0x7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffeffbffffffffffffdfffffffffffffff 0x20000000000000000000000000000000000010040000000000002000000000000000 0 r_349 g_349 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_359 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 10 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 10 14 0x3ffffffffffff7fffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffbffffbfffffffffff7ffedfffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffff7fffbfff77ffffffffdfffffffffffffffffffff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffbf 0x800000000000000000400000000000000000000000000000000000080000080000000000000000000000000000200000000000000000000000000000004000008000000000000000000000400004000000000008001200000000000004000000800000000000000000000000000000000000000080004000880000000020000000000000000000008000000000000000000080000000000000000000000000000000040 0 r_359 g_359 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_389 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 7 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 7 10 0x7ffffffffffffffff7ffffffffffffffffff 0x8000000000000000000 0 r_389 g_389 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_392 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 43 10 35) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 43 10 35 0x3ff 0 0 r_392 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_396 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 42 8 13) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 42 8 13 0xffffdffbffffbcfffffffffffdfff7ffffb 0x2004000043000000000002000800004 0 r_396 g_396 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_411 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 6 8) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 6 8 0x7fffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbffffffffffffff 0x20000000000000000400000000000000 0 r_411 g_411 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_413 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 46 10 13) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 46 10 13 0x3ffffffffffeffffffffffffffffffffff 0x10000000000000000000000 0 r_413 g_413 [] = true by decide +kernel)⟩

end Vizing13
