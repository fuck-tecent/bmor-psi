import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg20
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg21
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg22
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_95 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 1 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 26 1 3 0xfffffff7ffefffffffffffffffffffffffffffffffffffffffffffff 0x8001000000000000000000000000000000000000000000000 0 r_95 g_95 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_102 : PLift (C0SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 2 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 2 8 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_106 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 640 320 false 0x3fff 0 0 r_106 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_116 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1).1 0 320 false 0xfffffffffffffffffffffffffffffffffff 0 0 r_116 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_122 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 20 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] false 20 0 1 0x7ff7dffffffffffffffbfbbfffff7ffffffffffffbffffffffffffffffffe7ffdffff7ffffdfff7fff7fffffffffffffffffffffffffffffffffdf3ffffffffbffffffffffffffffffffffffffffdbfffffbfffffebff3fffffffffdfd6fffffef7dfffdff7eebfffffffffffffff77ffbffeffeffdfffffff 0x8200000000000000404400000800000000000040000000000000000001800200008000020008000800000000000000000000000000000000020c000000004000000000000000000000000000024000004000001400c00000000020290000010820002008114000000000000000880040010010020000000 0 r_122 g_122 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_123 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 20 1 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] false 20 1 12 0x1ffffffffffffffffffffbfdfdfbaffbffd7dffff7fffffdffffffffffffffffffdfebffbbbfeeffdfeff7ffffffffffffffffb7fffffffffffffffffffffffffffffff6ffdeffeff7fffbffffffffffffffffffffffffefffffffffffffffffffffff3fffaeffffefffffffffffffffffffffffefddefffbffffffffffffffffffffffffffffffffffffffffffffffffb7fdffffffffffe7e5ff4f7d7ffffffeffffffffffeffffffdfdfebffffff7ff79ffff 0x402020450040028200008000002000000000000000000201400444011002010080000000000000000480000000000000000000000000000000900210010080004000000000000000000000000100000000000000000000000c00051000010000000000000000000000010221000400000000000000000000000000000000000000000000000048020000000000181a00b0828000000100000000001000000202014000000800860000 0 r_123 g_123 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_132 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 142 268) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 142 126 false 0x7fffffffffffffffffffffb7fffffbffffffffffffffff7fffff7fffffffffffffdfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffffdfffffffffffffffffffffdfffffffe1effff7fff6e7faf7f7ffffffefffffff7feffefffffffffff7fffffffefffffffffffffffffffffff7fffffffffffefffffffdf7fffffffebfeffffffff7ffffffffffdfefe7fffffffffffffffebefffffff9effe63fffffffffffffffffdfffffbfefffff7fffffffffff8bfffff5ffff9fffff6ffffffffefff7bfbfffbeffcfbf 0x4800000000000000000000008000008000000000000020100000000000000000000000000000000000000000000000000000000000000000000000000004000100000002000000000000000000000200000001e100008000918050808000000100000008010010000000000080000000100000000000000000000000800000000000100000002080000000140100000000800000000002010180000000000000001410000000610019c00000000000000000200000401000008000000000007400000a00006000009000000001000840400041003040 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_132 g_132 [(243,[0,1,2,3,4,5,6,7,8,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_134 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 516 684) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 516 168 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffeffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffff 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000001000000000000000001000000400000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000 0 r_134 g_134 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_136 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 0 320 false 0x3fffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff 0x20000002000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000 0 r_136 g_136 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_144 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 640 320 false 0x3ffffffffffff 0 0 r_144 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_145 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 960 320 false 0x1fffffffffffffffffffffffffffffffff 0 0 r_145 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_158 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 2240 2486) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 2240 246 false 0xffff 0 0 r_158 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_165 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 14 5 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 19 [[1,0,3,2,4]] false 14 5 7 0x1f 0 0 r_165 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_173 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 320 320 false 0xffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdffffdfdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffe4fffefeff3feffffffff3ffffffffffffffffffff 0x2000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000100000000000000800000000000000020000000000000000000000000000100000000000000000000000000000000020000202000000000000000000000000000000000000400000000000000000000000000000000004200000000000000000000000000000000000000001b00010100c0100000000c00000000000000000000 0 r_173 g_173 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_186 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1547 1867) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1547 320 false 0xffffffffffffffffffffffffffffffffffffbffdfdfffffffcf7ffffffffffdff77ddffffffffffffffffffffffffffffffffffeffffffffffffffffff6fffbfff7fffffffffffefffffefffffffffffffffffffffffffff7ff7fffffffffbffffeffffffffffffffffffffffff7fefffffffffef7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff 0x400202000000030800000000002008822000000000000000000000000000000000010000000000000000009000400080000000000010000010000000000000000000000000008008000000000400001000000000000000000000000801000000000108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000 0 r_186 g_186 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_202 : PLift (C0SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 2 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 2 3 0x1ffffffff 0 0 r_202 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_205 : PLift (C0SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 4 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 4 8 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_208 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 640 320 false 0x3ffffffffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x10000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_208 g_208 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_219 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 320 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_219 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_222 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1280 1600) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1280 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_222 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_229 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 320 320 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_229 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_230 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 640 320 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_230 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_237 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 960 320 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_237 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_241 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 2240 2247) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 2240 7 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_245 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5).1 0 320 false 0xffffffffffffffffff 0 0 r_245 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_246 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5).1 320 411) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 4 5).1 320 91 false 0xffff 0 0 r_246 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_251 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 640 768) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 640 128 false 0x7fffffffffffffffffffffffffffffffffffffffff 0 0 r_251 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_252 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2).1 0 320 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_252 #[] [] = true by decide +kernel)⟩

end Vizing13
