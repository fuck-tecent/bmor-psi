import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 16 32) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 16 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_1 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_4 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 64 80) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 64 16 false 0x1ffffffffffffffffffffffffffffffffffff 0 0 r_4 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_12 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 32 48) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 32 16 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_12 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_21 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 126 129) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 126 3 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_21 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_22 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 129 137) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 129 8 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_22 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_32 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 197 213) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 197 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_32 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_34 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 220 223) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 220 3 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_34 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_36 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 231 234) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 231 3 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_36 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_37 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 234 238) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 234 4 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_37 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_49 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 289 301) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 289 12 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_49 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_51 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 312 328) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 312 16 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff 0x800000000000000000000000 0 r_51 g_51 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_52 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 328 339) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 328 11 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_52 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_60 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 388 390) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 388 2 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_60 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_61 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 390 395) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 390 5 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_61 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_62 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 395 405) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 395 10 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_62 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_65 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 409 417) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 409 8 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7f 0x180 0 r_65 g_65 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_70 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 455 471) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 455 16 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_70 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_73 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 493 509) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 493 16 false 0x3fffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_73 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_76 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 541 557) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 541 16 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_82 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 637 646) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 637 9 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_82 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_85 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 663 666) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 663 3 false 0xfffff7ffffffff7fffff7f7ffffffdfe7ffbfffffffffffffffffffffffffffffffffcfdf3ffffffffc7ffffffffffe7fffffffffffff7ffffffffffffffb7fffffffffffffffffffffffffffffffffffdffffffbfffffffffffff3fffffffffffbfffffffffffffffbffffffff7fffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffff 0x80000000080000080800000020180040000000000000000000000000000000003020c000000003800000000001800000000000008000000000000004800000000000000000000000000000000000200000040000000000000c0000000000040000000000000004000000008000001000800000000000000000000000000000000000000000000000000000 0 r_85 g_85 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_86 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 666 682) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 666 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff8dfff1f7ffffffdf5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x400072000e0800000020a0000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_86 g_86 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_92 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 736 744) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 736 8 false 0x1ffffffffffffff 0 0 r_92 #[] [] = true by decide +kernel)⟩

end Vizing13
