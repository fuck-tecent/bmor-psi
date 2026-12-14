import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg23
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg24
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg25
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_113 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 20 1 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 20 1 2 0x7ffffffe7ffffffffffffff7bffffff9ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffcffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefff75bfffffffffffffffffffffffffffffffffffffffffff 0x180000000000000084000000600000000000000008000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000300000010040000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000004000010008a40000000000000000000000000000000000000000000 0 r_113 g_113 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_114 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 20 2 16) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 20 2 16 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_114 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_118 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2).1 0 320 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_118 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_120 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 2 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] false 22 2 3 0x7ffffffd3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31fffffffffffffffef3fff7fffffffffffffffffffbffffffffffffff777fffffffffffeffffddfcfbfffffffeffafd7ff7fffffffbffffff7fff7fffffffffffffffffffffffffffffba7 0x2c000000000000000000000000000000000000000000000000000000000000ce00000000000000010c00080000000000000000000400000000000000888000000000001000022030400000001005028008000000040000008000800000000000000000000000000000458 0 r_120 g_120 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_129 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 320 388) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 320 68 false 0x3fffffffffffffbefffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf3fffffffff7efffffbf79effffffbffeeffffff6ffffffefbc5fbfffffffffdbf5ff7fffffffffffbbffdfffffebffebfffffffffffbfffffffffffb7fffafffffdffffd5fb7fffffdfffbfffeffffbbffffffffffffffffeff477ffffffbfffffdffffffffffffffffffffdffa7fffffdf4ffffffffffffffffffffbfedffffffffbfbbe7ffeffffff7ffff77fffffb3ff7ffffffffffdff7ffbbfffffcfffffffffffdfd7fffffebffff7f 0x410000000800000000000000000000000000000000000000000000000000000000020c0000000008100000408610000004001100000090000001043a04000000000240a0080000000000044002000001400140000000000040000000000048000500000200002a048000002000400010000440000000000000000100b88000000400000200000000000000000000200580000020b000000000000000000004012000000004044180010000008000088000004c0080000000000200800440000030000000000020280000014000080 0 r_129 g_129 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_131 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 71 142) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 1 2).1 71 71 false 0x22fff79f7c11f9ebfffff7eac7f3fffdefbfbffffffffffffde6cfdfffffbbffffffffbffffffffffffffffef77da7fffffffffe7fffffbfff5ffffffffbf77f2bf3bfffffef2cff9ffff7fffffb7ffbfffffffffffff7ffff2effffcdedffffdffffffffffffffeebfffffefffffffffffbfffbfffffffffbfcffd6f30fffdfdf8dffffef0ffff5ffaffbfffffffffffd9ffdffffffffbfffeffffeffffebf7fffffff7fff1fffe3fffff20fa0bfffafffffffe7fff8ff79f7ffffffffbff3fffffff7fffffffbdfffffffffffffff7fdefffeffbfffbffffffdfffff 0x1d00086083ee061400000815380c00021040400000000000021930200000440000000040000000000000000108825800000000018000004000a0000000040880d40c40000010d3006000080000048004000000000000080000d1000032120000200000000000000114000001000000000004000400000000040300290cf000202072000010f0000a00500400000000000260020000000040001000010000140800000008000e0001c00000df05f40005000000018000700860800000000400c00000008000000042000000000000000802100010040004000000200000 0 r_131 g_131 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_138 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 640 699) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 0 1).1 640 59 false 0x7ffffffffffffffffffffbffbffbfffffdfbfeffffff 0x40040040000020401000000 0 r_138 g_138 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_139 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 16 1 2).1 0 320 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_139 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_149 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 2240 2560) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 2240 320 false 0x1fffff 0 0 r_149 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_154 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 960 320 false 0x1fffffffffffffffffff 0 0 r_154 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_156 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1600 1920) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1600 320 false 0x3ffffffff 0 0 r_156 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_169 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 320 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_169 g_169 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_171 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 960 1226) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 960 266 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xc0000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_171 g_171 [(0,[2,3,1,0,4,8,5,6,7,10,11,9,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_175 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 948 1050) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 948 102 false 0x3fffffffffffffffffffffffffffff 0 0 r_175 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_178 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 640 320 false 0x3fffffffffffffffffffffffff7ffffffffffffffffffffff7ffffebfffffffffffffffffffffffffffbfafffffffffffffffffffffffffffffffffffffbfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffafff7ff77fffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffdffffffffffffffffffeffffffffffffff7ff3ffffefffffffbfffffffffffffffffffffff 0x80000000000000000000000800001400000000000000000000000000040500000000000000000000000000000000000004000000040000000000000000000000000000000000000000000000000000000000000000010000000000000004000000008008800000000000000000002000800000000000000000000000000000000100000000001000000000000002000000000000000000100000000000000800c000010000000400000000000000000000000 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_178 g_178 [(139,[2,3,1,0,4,8,5,6,7,11,9,10,12]),(153,[2,3,1,0,4,8,5,6,7,11,9,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_180 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 1280 1524) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 1280 244 false 0x7ffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffdfffffdfffffffef7ffdfffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffdfffffffffdffffffffffffffbffffffffffffffefffffffffffffffffffffff7bfffffdfffffffff7ffffff7ffff 0x800000000000000000000000000000800000000000000002000002000000010800200000000000000020000000000000000000000000000000000100000000200000000020000000000000040000000000000010000000000000000000000084000002000000000800000080000 0 r_180 g_180 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_182 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 320 320 false 0x3ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffbfffffffffffffffffffffffffff 0x400000000000000000000000000000000000000000000000000000000020000000000000002000000000004000000000000000000000000000 0 r_182 g_182 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_189 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 0 320 false 0x1fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdffffffffffeffffffff 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000020000000000100000000 0 r_189 g_189 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_200 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 640 715) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 2 3).1 640 75 false 0x1fffffffffffffffffff 0 0 r_200 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_210 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 1280 1507) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 0 1).1 1280 227 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_210 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_211 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 0 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_211 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_213 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 640 320 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_213 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_228 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 0 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_228 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_240 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1920 2240) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1920 320 false 0x3fffffffffffffffffffffffffffffffff 0 0 r_240 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_248 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 8 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 14 8 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_249 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 0 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_249 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_256 : PLift (C0SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 3 6) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 3 6 0x3ffff 0 0 r_256 #[] [] = true by decide +kernel)⟩

end Vizing13
