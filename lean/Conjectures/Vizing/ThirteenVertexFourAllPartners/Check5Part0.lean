import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg13
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg14
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg15
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg16
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_97 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 26 4 5).1 0 320 false 0x3fffffbfffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x40000000000048000000000000000000000000000000000000000000000000000000000000 0 r_97 g_97 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_101 : PLift (C1SliceCovered 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] 24 2 10) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 1 [[0,1,2,4,3],[0,1,3,2,4],[0,1,4,3,2],[1,0,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,0,3,4,2],[1,0,4,2,3]] false 24 2 10 0x3fdffffff7fffdbffe3ffffffffffff 0x2000000800024001c000000000000 0 r_101 g_101 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_103 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 22 0 1 0x7fffffbffffffffffffffffffffffffffffffffffff7ffffffffffffff 0x4000000000000000000000000000000000000800000000000000 0 r_103 g_103 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_125 : PLift (C0SliceCovered 5 19 [[1,0,3,2,4]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 19 [[1,0,3,2,4]] false 0 1 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_126 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 0 149) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 0 149 false 0xfffffffbfbffffffffffffdfbfffffffffffffffffffffffffff7ffffffffffffbfffffffffff73ff7ffffffffffffffffffffffe1ffffbfffffdffffffffffffdfffffffffffffbffbfffffbfffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffe7ffffffff7fffffffdfffbffffffffffffffffffffffffffffeffffffff7f7bfffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffdfffffffffffffbffffdffd7f9dbfffffffffff7ffffeffffffffffffffffff 0x40400000000000020400000000000000000000000000080000000000004000000000008c00800000000000000000000001e0000400000200000000000020000000000000400400000400000000000000000000000000024000000000000000000000000000000001000000000000000000000000040000000000000180000000080000000200040000000000000000000000000000100000000808400000000000000000000000000000000000000000004000000000400000000000000200000000000004000020028062400000000000800001000000000000000000 0 r_126 g_126 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_127 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 149 263) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 18 0 1).1 149 114 false 0xfeffffffffffffffffffffffffffffffbffffffffbbfffeffffffffffbffbfffdffbdfffffffffffffffffffffffffdffbfffffffffffb7ffffff7fffffffbdfffffffffffffbfffffffffefffffffffffffffffffefffffffffffffffbfffffffffffffffffdffffffdffbfbffeffffffffffffffffffffffffffffffffffffffdfffffffbff7efffffffdfffffffefffffffffff9fffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffdfdfffffffffffffffffdfffeffffffff7ffffeffeffffde7ffdffffffffffffffffffffffffffff 0x1000000000000000000000000000000400000000440001000000000040040002004200000000000000000000000002004000000000004800000080000000420000000000000400000000010000000000000000000100000000000000040000000000000000020000002004040010000000000000000000000000000000000000020000000400810000000200000001000000000006000000000000000000000000000000000000000200000000200000000020200000000000000000200010000000080000100100002180020000000000000000000000000000 0 r_127 g_127 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_148 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1920 2240) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1920 320 false 0x3fffffffffffffffffff 0 0 r_148 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_150 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 2560 2848) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 2560 288 false 0x7ff 0 0 r_150 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_152 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 320 320 false 0xffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_152 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_155 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1280 1600) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 1 2).1 1280 320 false 0xfffffffff 0 0 r_155 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_160 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 2 3).1 320 632) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 2 3).1 320 312 false 0x7 0 0 r_160 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_162 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 3 4).1 320 550) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 3 4).1 320 230 false 0x1fff 0 0 r_162 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_163 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 4 5).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 4 5).1 0 320 false 0x3ffff 0 0 r_163 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_167 : PLift (C0SliceCovered 5 19 [[1,0,3,2,4]] 4 12) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 19 [[1,0,3,2,4]] false 4 12 0x3f 0 0 r_167 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_170 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 0 1).1 640 320 false 0xfffffffefffffffffffffbfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffbffff7fffffffffffffffffffffffffffffffffffffffffffffff 0x100000000000004000000000002000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000100040000800000000000000000000000000000000000000000000000 0 r_170 g_170 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_172 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 1 2).1 0 320 false 0x3ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ff9fffffffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffffffffffbfffffffffffffffffffffbfffffffffff7ffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffffbffffffffffffff 0x80000000000000000000000800600000000000000000000000000000000000000000000000000000280000000000000000004000000000000000000000400000000000800000000000000000080000000000000000000000000000000000000000002200000000000000000000000400000000000000 0 r_172 g_172 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_184 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 910 1227) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 3 4).1 910 317 false 0x1ffffffffff7fffffffffffffffffcffffffffffaffffffffffffffffff3f7ffffffffffffffffffff7fff7bffffffbffffeff7fffffffc75fff7dfff7bfbbbffffffffffffeffffffffdffffeffffffffffdffefff7ffbffffffffffffdfbff7ffffffdfff7ffffffffff67ffbffffffffdfbf7ffeff7ffffff7fffffffdffffffffffffffffffdfffffffddffff5efffffffffff7ffcffffffff7fffffffffffffffffffffbfffffffffffffdffbfffffffffff7ffffffbffffffffffffffffafffdfeffffffffffffffffffffff7fffffffffffffffdffffffffffffff 0x800000000000000000300000000005000000000000000000c0800000000000000000000800084000000400001008000000038a0008200084044400000000000010000000020000100000000002001000800400000000000020400800000020008000000000098004000000002040800100800000080000000200000000000000000020000000220000a100000000000800300000000800000000000000000000040000000000000200400000000000800000040000000000000000500020100000000000000000000008000000000000000200000000000000 0 r_184 g_184 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_190 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 320 320 false 0x3fffffffffffffffffffffffffffffffff7ffffffffffffffffffff5fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffff 0x800000000000000000000a000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000004000000000 0 r_190 g_190 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_193 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 1280 1346) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 0 1).1 1280 66 false 0x1ffffffffffffffffffff 0 0 r_193 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_194 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 0 194) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 0 194 false 0x1ffffffffffffffbefffdffffffffffefdd9ffffffffffffffffff7fff9fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffdfffffb7fff7efff6fffffffef7fffbfffffffffeeeffdfbfffbfffffff7fe7ffe7fffffffefffff7fffffff7ffffffe6bffffffffffffffbfffffffffffdfd7ffefeffff3ffe9ff7ffffffffff7fffffffffffffffffffffbffffffffffdfefffffbfffffffffffff7ff7fbffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffff 0x410000000000000010226000000000000000000800060000000000000000000000000000000000000000000000000004000000000000000000020020000048000810009000000010800040000000001110020400040000000801800180000000100000800000008000000194000000000000004000000000000008001010000c0016008000000000080000000000000000000004000000000020100000400000000000008008040000000040000000000000000000000400000000000000000000000000000001000000000000000020000000000000000 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_194 g_194 [(129,[3,2,0,1,4,7,6,5,11,10,9,8,12]),(78,[3,2,0,1,4,7,6,5,11,10,9,8,12]),(96,[2,3,0,1,4,7,5,6,10,8,9,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_204 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 14 1 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 14 1 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_212 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 320 320 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_212 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_214 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 960 1253) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 1 2).1 960 293 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_214 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_225 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2240 2560) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2240 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_225 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_238 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1280 1600) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 1280 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_238 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_250 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 0 1).1 320 320 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_250 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_253 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2).1 320 335) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 1 2).1 320 15 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
