import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg18
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg19
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg20
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_96 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 3 4) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 26 3 4 0x3fffffffffffffffffffffffffffffffff 0 0 r_96 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_99 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 5 15) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 26 5 15 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_100 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 24 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 24 0 2 0x3fffffffffffffffffffffffcffffffffffffffffffffffff 0x3000000000000000000000000 0 r_100 g_100 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_105 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 320 320 false 0x7ffffffffffffffffffffffffff 0 0 r_105 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_109 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 21 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 21 0 1 0x3fffffffbfeffffffffffff 0x401000000000000 0 r_109 g_109 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_111 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 21 3 18) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 21 3 18 0x3fffefffffffbdef7fffffffffffffffffeffffefffffffffffffffffffffffffffffffffff3ffbffdffffffffedfffefffffffffffffffbffffffffffffffffff7efffffffffffbfdfffffffffdffffffffffffffffffffffffefffffffcffffffffffffefffbfffffffff 0x10000000421080000000000000000010000100000000000000000000000000000000000c0040020000000012000100000000000000040000000000000000008100000000000402000000000200000000000000000000000010000000300000000000010004000000000 0 r_111 g_111 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_117 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1).1 320 593) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 0 1).1 320 273 false 0x3ffffffffff7ffffffffffffffffffffffffffffffffffffffdfeffffffffffffefffffffffffffdfbfffffffffffffffffffff 0x80000000000000000000000000000000000000020100000000000010000000000000204000000000000000000000 0 r_117 g_117 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_128 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 263 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 263 57 false 0xff5a7ff7fec55ffeffffffdf7fbfdfdafefe7fbffffff2ffef75fdffffff83fdbf7dfbbfffffffffffffdff3efeffffdfdffffffffffdfffffefffffffffffffffffddfffffffddf7fffffffffffffeffffffefffffffffbfdf7fffffffffdfffffffbfefffc7fdebffddff77ffffffcffdfefeaa7ffffbefffffbfffeefffbffffffff7ff3fff7ffffffbffefffffffffffffbfbffdaffffff8ebdfffffdd5bf7fffffffbffffedefffefeffffffeffffffffffffff7fffffddfffffffffffffffffbffffff7fffffdffffffffffffffffff97fffffffffffffffffffffffff7 0xa58008013aa00100000020804020250101804000000d00108a020000007c0240820440000000000000200c1010000202000000000020000010000000000000000022000000022080000000000000100000010000000004020800000000020000000401000380214002200880000003002010155800004100000400011000400000000800c000800000040010000000000000404002500000071420000022a4080000000400001210001010000001000000000000008000002200000000000000000400000080000020000000000000000006800000000000000000000000008 0 r_128 g_128 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_140 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 1 2).1 320 410) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 1 2).1 320 90 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_140 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_141 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 16 2 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 19 [[1,0,3,2,4]] false 16 2 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_151 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 0 320 false 0x1ffffffffffffffffffffffffffffffffffffffffffff 0 0 r_151 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_157 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1920 2240) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1920 320 false 0x1fffffffffffffff 0 0 r_157 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_161 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 3 4).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 3 4).1 0 320 false 0xfff 0 0 r_161 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_176 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 0 320 false 0xfffffffefffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1000200000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000 0 r_176 g_176 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_181 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 0 320 false 0x3ffffffdfffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfafffffffffffffffffffffffffffffffff7ffdfffffffffffffffff7fffffffffffffffffffffffffffe7fffffffffffffff7fffff7ffffffffeffffffffffffffffffffffffffefffefffffffffffffffdffffffffffffffffefffffffffefffffffffff7fffefffffbdffffffffffefffffffffffffffffffffff 0x20000000000080000000000000000000000000000000000080000000000020000000000000000000000000000000000000000000000000405000000000000000000000000000000000800200000000000000000800000000000000000000000000018000000000000000800000800000000100000000000000000000000000100010000000000000002000000000000000010000000001000000000008000100000420000000000100000000000000000000000 0 r_181 g_181 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_185 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1227 1547) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1227 320 false 0xfffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffeffffff3bffffffffffffffffeff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x8000000000000000000000000000800000000000000000000001000000c40000000000000000100800000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000 0 r_185 g_185 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_187 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1867 1892) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 1867 25 false 0x7ffffffffff 0 0 r_187 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_188 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 4 12) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 26 4 12 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_191 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 640 320 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffffffffffffffeffffffffff 0x40000000000000000000000000000000000000000000000000400004000000000000000010000000000 0 r_191 g_191 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_198 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 0 320 false 0x17effffffffffffffffffffdfff9ffffffffffebfffffbfffffb8fffeffff7fffffffffffffffbc7ffefffffffffffffffffffffffbffffff5fffd1fff77fffefffeffffffffffffffefebffffffffffffff7ddf3fbfffffffffdfffffffffff7fffffbffffefbffffffffffffffdfffffffffffffff9fff39fffffffffffd7d 0x8100000000000000000000200060000000000140000040000047000100008000000000000000438001000000000000000000000004000000a0002e0008800010001000000000000001014000000000000008220c04000000000200000000000800000400001040000000000000020000000000000006000c600000000000282 0 r_198 g_198 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_206 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 0 320 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffbf 0x100000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000040 0 r_206 g_206 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_207 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 320 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_207 g_207 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_209 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 960 320 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_209 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_216 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3).1 320 413) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 2 3).1 320 93 false 0x1fffffffffffff 0 0 r_216 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_218 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 0 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_218 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_221 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 960 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_221 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_235 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 320 320 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_235 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_247 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 5 8) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 14 5 8 0xf 0 0 r_247 #[] [] = true by decide +kernel)⟩

end Vizing13
