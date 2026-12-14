import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg16
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg17
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg18
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_93 : PLift (SeedCov 5 0) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 5 0 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[0,2,1,3,4],[0,3,2,1,4],[0,4,2,3,1],[1,0,2,3,4],[2,1,0,3,4],[3,1,2,0,4],[4,1,2,3,0],[0,1,3,4,2],[0,1,4,2,3],[0,2,3,1,4],[0,2,4,3,1],[0,3,1,2,4],[0,3,2,4,1],[0,4,1,3,2],[0,4,2,1,3],[1,2,0,3,4],[1,3,2,0,4],[1,4,2,3,0],[2,0,1,3,4],[2,1,3,0,4],[2,1,4,3,0]] false 0xffff 0 0 r_93 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_94 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 26 0 1 0x1ffffffffffffffffffff 0 0 r_94 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_98 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5).1 320 541) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5).1 320 221 false 0x1ffffffffffffbffffeffffffffffffffff 0x4000010000000000000000 0 r_98 g_98 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_110 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 21 1 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 21 1 3 0x7fffffffffff7ffffdfcfffffffffffffffffffbffffffffbeffdfff 0x80000203000000000000000000040000000041002000 0 r_110 g_110 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_112 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 20 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 20 0 1 0x7fffffffff7ffeffffffbfffffffffffffffffffffffffffffffffffffffffbe7ffffffffffffffffffffffffffffffffffffffbdf7fffffffffffffffffff3febbfff77fffffffefffffffbffffffffffffffffffffffffffffffff7fffffffffeffffffffffffffffffffffadfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff7fffffffffffff7ffffffffffffffffffffffffefffffffff7ffffffffffffeffffffffffffffffffffe3ff7ffffffffffffffffffff 0x80010000004000000000000000000000000000000000000000004180000000000000000000000000000000000000042080000000000000000000c014400088000000010000000400000000000000000000000000000000800000000010000000000000000000000520001000000000000000000000000000000000000000000000000000000000000000000000000000000000100800000000000008000000000000000000000000100000000080000000000001000000000000000000001c00800000000000000000000 0 r_112 g_112 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_124 : PLift (C0SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 2 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] false 2 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_130 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 0 71) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 0 71 false 0x74b7e7f7ddbff7fbff85fbdfffdf7fffeffffff20c2b0ffffffffffffbffffffffffb6d1ff6fbfdffffffffffffffbffffffef7fffffbffffff7fffc7ffeffdffffdff7ffdf99fffefffbfffffffffffffffffeffffffffffffffffffffffffffffffe937dfedffffffffffbfffffffffafeefffdffffffffffffffff9f7fff3fefffedffffffffffdffffffffffffff6ffffffffffffffff7ffffffff7fefffffffffffffdfffffff5dfff7f7fffffdbfdfffffbffbffffffffffffffffffdfffefffffffffffffffffffffefffbf5ffffff7fffffffffffffffffffffffff 0xb48180822400804007a0420002080001000000df3d4f00000000000040000000000492e0090402000000000000004000000108000004000000800038001002000020080020660001000400000000000000000100000000000000000000000000000016c8201200000000004000000000501100020000000000000000608000c0100012000000000020000000000000090000000000000000800000000801000000000000020000000a200080800000240200000400400000000000000000020001000000000000000000000100040a00000080000000000000000000000000 0 r_130 g_130 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_133 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 268 516) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 268 248 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa3fffffffffdffff7fdffffdffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x80000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000000000200008020000200000000000000000000400000000000000000000000000000000000000000000000000000000 0 r_133 g_133 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_137 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 320 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffeffffffffffffffffffffffffffffffffefffffffffffffffffff 0x2000000000000000000000000000000000000000000000000000000000000000000000000002002000000010000000000000000000000000000000010000000000000000000 0 r_137 g_137 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_142 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 0 320 false 0x7ffffff 0 0 r_142 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_146 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1280 1600) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1280 320 false 0x3ffffffffffffffffffff 0 0 r_146 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_153 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 640 320 false 0x3fffffffffffffffffffffff 0 0 r_153 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_159 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 2 3).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 2 3).1 0 320 false 0x3ffffff 0 0 r_159 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_166 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 7 15) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 19 [[1,0,3,2,4]] false 14 7 15 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_168 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 0 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_168 g_168 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_174 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 640 948) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 640 308 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfefffffffffffff7fffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffdffffffffffffffffff 0x2000000000000000000000000000000000000000000000000008000000000000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020100000000000008000000000000000200200000000000000000000000000000000000000000000000000000002000000000000000000 0x100000000000000000000000000000000 r_174 g_174 [(103,[1,0,3,2,4,7,8,6,5,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_183 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 640 910) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 640 270 false 0x7ffffffffffffffffdfffffffffffffffffffffffffffffefffffffffffeffffffffffffffffdffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffff3fffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffdbffffffffffffdfdfffeffffffff7fffffffffffffffffffffffffffff7ffffff7ff7ffffdffffffffffffffffffffffffffffffffffffff5ffffeffffffff 0x200000000000000000000000000000100000000000100000000000000002000000000040000000000000000000000000000000000002000000000000c000000000000000000000000000000000800001000000000000000000000000000000000000000480000000000000000000008000000000400000000000000000000000000000000000000000000000009000000000000000024000000000000202000100000000800000000000000000000000000000800000080080000200000000000000000000000000000000000000a0000100000000 0 r_183 g_183 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_192 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 960 320 false 0x1fffffffff7ffffffffffffffffffffbfffffffffafffffffb7ffffffefffffffdffffefffffffffffffffffffffff7fffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef5ffffffffffffdbdffffffffffffffffffffff 0x80000000000000000000040000000005000000048000000100000002000010000000000000000000000080000000200000040000000000000000000000000000000000000000000000000000000000000000001020000000000002020000000000000000000000 0x80000000000000400000000000000000000000 r_192 g_192 [(98,[2,3,0,1,4,7,8,5,6,10,11,9,12]),(98,[2,3,1,0,4,8,7,5,6,11,10,9,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_199 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 320 320 false 0x3ffffffffffffffffffffffffffffffffffdfbffffffffffffffffffffffffffff1fffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x2040000000000000000000000000000e000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_199 g_199 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_201 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 3 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 24 3 14 0xfffffffffffffffffffffffffff 0 0 r_201 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_215 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3).1 0 320 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_215 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_223 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1600 1920) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1600 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_223 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_227 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2880 2929) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2880 49 false 0x3 0 0 r_227 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_232 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 1280 1600) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 1280 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_232 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_233 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 1600 1627) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 1600 27 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_234 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 0 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_234 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_239 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1600 1920) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1600 320 false 0x7fffffffffffffffffffffffffffffffffffffffffff 0 0 r_239 #[] [] = true by decide +kernel)⟩

end Vizing13
