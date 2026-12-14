import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg25
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg26
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg27
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen1

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_104 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 0 320 false 0xffffffffffffff 0 0 r_104 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_107 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 960 1107) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 1 2).1 960 147 false 0x3fffffffffff 0 0 r_107 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_108 : PLift (C1SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 22 2 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 22 2 14 0xfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdefffffffffffbfffffffffffffffffffdffffffeffeffffffffffffffffffffffffffffffffffffff7ef7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffbffe7fffffffffffffffffffffffffdfffffffdfffffffffffdeffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffefffffffffffffffffffffffffffffff 0x40000000000000000000000000000000000000000021000000000004000000000000000000020000001001000000000000000000000000000000000000008108000000000400000000000000000000000000000000000000000000004001800000000000000000000000002000000020000000000021000000000000000000000000000000000000000000400000000800000000800000000000000000000000040000000000000000000000000000000000800000080000000000000000000000000010000000000000000000000000000000 0 r_108 g_108 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_115 : PLift (C0SliceCovered 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] 3 11) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 5 3 [[0,1,2,4,3],[0,2,1,3,4],[0,2,1,4,3]] false 3 11 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_119 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2).1 320 582) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 1 2).1 320 262 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_119 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_121 : PLift (C1SliceCovered 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] 22 3 14) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 7 [[0,1,2,4,3],[0,2,1,3,4],[1,0,2,3,4],[2,1,0,3,4],[1,2,0,3,4],[2,0,1,3,4],[0,2,1,4,3],[1,0,2,4,3],[2,1,0,4,3],[1,2,0,4,3],[2,0,1,4,3]] false 22 3 14 0xc13ff9ffffffffffddffffdffff4d7ffafeefe0fa7bfffffffffffffffffffefffffbed33fffffffefebfffdfffffdffffffffffffffffffffffefffffffffffffffffdffffffffffffeffdbfff9f3affffefff72ffd7ffff7baffffffffdffffefffffffffffff7ff7ffff7fffffcffffffffffffff7ffcfdb45fffebfff1ffffdbffdffffffffffeffffbffffffff2777ff5fbfffffffffffffffffffffffffffffffffffeffffffffffefeffffbfbefbdfffcffe7ffffffbfffffffeff5bfff7ff5ffb7beffffedffffffdfffff7fffefffeffffffffffabfbffd5 0x3ec006000000000022000020000b2800501101f05840000000000000000000100000412cc000000010140002000002000000000000000000000010000000000000000020000000000001002400060c5000010008d00280000845000000002000010000000000000800800008000003000000000000008003024ba00014000e000024002000000000010000400000000d88800a040000000000000000000000000000000000010000000000101000040410420003001800000040000000100a4000800a00484100001200000020000080001000100000000005404002a 0 r_121 g_121 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_135 : PLift (C1SliceCovered 5 19 [[1,0,3,2,4]] 18 2 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 19 [[1,0,3,2,4]] false 18 2 17 0x7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdbffffffbfffffffffffffffffffff7fffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffdfdfffffffeffffefffffdfffefffffffffffffffffffffffffff77bfffffffbfbffffffffffffffffffffffddffffffffffffffffffffffffffff 0x80000000000000000000000000000000000000000000000000002400000040000000000000000000008000000000000000001000000000000000002000000000000000000000000000000002020000000100001000002000100000000000000000000000000088400000004040000000000000000000000220000000000000000000000000000 0 r_135 g_135 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_143 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 320 320 false 0x1ffffffffffffffff 0 0 r_143 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_147 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1600 1920) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 0 1).1 1600 320 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_147 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_164 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 4 5).1 320 498) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 19 [[1,0,3,2,4]] 14 4 5).1 320 178 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_177 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 320 320 false 0xffffffffffffffbfffffffffffffffffffffffffeffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffeff7ffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefdffffffffeffffffffffbffffffffffffffffffffffdfffffffffffffffffffffbfefffffffffffffffffffeffffffffffffffffdfefffffffffdffffffffffffffffffffffffffffffffeffffffffffffffff7 0x4000000000000000000000000010000000000000010000000000000000000000000000100000000000000001008000000001004000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000001020000000010000000000400000000000000000000002000000000000000000000401000000000000000000010000000000000000201000000000200000000000000000000000000000000100000000000000008 0 r_177 g_177 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_179 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 26 2 3).1 960 320 false 0xfffffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffdfffffffeffffeffeefbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffefffffbffffffffffffffffffffffffbffffffffefffff7fffffff77fffffffff 0x800000000000000000000080000000000000000000000000200000001000010011040000000000000000000000000000000000000000000000000000000400000800000000000010000040000000000000000000000004000000001000008000000088000000000 0 r_179 g_179 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_195 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 194 514) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 194 320 false 0x1fffffffffffbfffffeffffffffffffffffefffffffffffbfffffffffffffffffffbffffffeffffffffffffdffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffdfffffffffffffff7ffffefffefffffff7ffffffffffffbffffffffbefffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffefffbfffefffffefffffffffffdfffffffffffffffefbffffffb3ffffaffffdffffffffdfffffffcfffffffffffe7fffeffffffffff 0x40000010000000000000000100000000000400000000000000000004000000100000000000020000000000000000000000000000200000000020000000000000000000000000000200000000000000080000100010000000800000000000040000000041000000000001000000000000000002000000000000000000000000000001000400010000010000000000020000000000000001040000004c000010000200000000200000003000000000001800010000000000 0x40000000000000000000000000000000000000000000000000 r_195 g_195 [(197,[3,2,1,0,4,6,5,7,11,9,10,8,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_196 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 514 834) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 514 320 false 0x3ffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfbfffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x1000000000000000000000000000000000000000000000000000000000000000040400000000000000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000010000400000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_196 g_196 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_197 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 834 993) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 24 1 2).1 834 159 false 0x1ffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffd5fbffffefffffffffffffdffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffff 0x4000000000000000000000000000000000000002000000000000000000000000000002a04000010000000000000200000000000000000000000000000000002000004000000000000000000000000000000 0 r_197 g_197 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_203 : PLift (C1SliceCovered 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] 14 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 33 [[0,1,3,2,4],[1,0,2,3,4],[1,0,3,2,4],[2,3,0,1,4],[2,3,1,0,4],[3,2,0,1,4],[3,2,1,0,4]] false 14 0 1 0x1 0 0 r_203 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_217 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 16 3 6) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 16 3 6 0x7fffffffff 0 0 r_217 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_220 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 640 320 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_220 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_224 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1920 2240) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 1920 320 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_224 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_226 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2560 2880) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 0 1).1 2560 320 false 0x1ffffffffffffffffffffffffffff 0 0 r_226 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_231 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 960 1280) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 1 2).1 960 320 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_231 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_236 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 640 960) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 2 3).1 640 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_236 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_242 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 0 320) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 0 320 false 0xfffffffffffffffffffffffffffffffffffffffff 0 0 r_242 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_243 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 320 640) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 320 320 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_243 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_244 : PLift (MidRangeCovered 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 640 728) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 5 (collectMidC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 14 3 4).1 640 88 false 0x1f 0 0 r_244 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_254 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 2 3) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 12 2 3 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_254 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_255 : PLift (C1SliceCovered 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] 12 3 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 5 51 [[0,2,1,3,4],[3,1,2,0,4],[1,0,3,2,4],[1,3,0,2,4],[2,0,3,1,4],[2,3,0,1,4],[3,2,1,0,4]] false 12 3 7 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
