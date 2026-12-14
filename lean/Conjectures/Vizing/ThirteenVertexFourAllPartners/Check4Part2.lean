import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg6
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg7
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg8
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg9
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg10
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_2 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 32 48) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 32 16 false 0x7fffffffffffffffffffffff 0 0 r_2 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_3 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 48 64) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 48 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_3 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_6 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 96 112) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 96 16 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_6 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_11 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 16 32) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 16 16 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_11 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_13 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 48 64) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 48 16 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_13 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_15 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 79 91) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 79 12 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffbfffffbfffffffffffff7fffd9ffffcbffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff7 0x80000000000000000000000040000000000000000400000400000000000008000260000340000000000000000002000000000000000000000000000000000000000000000000040000000000000000000008 0 r_15 g_15 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_18 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 118 119) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 118 1 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_18 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_19 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 119 121) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 119 2 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_19 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_23 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 137 142) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 137 5 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_23 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_27 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 156 171) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 156 15 false 0x1ffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff9ffff 0x2000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000001000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000060000 0 r_27 g_27 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_28 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 171 174) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 171 3 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_28 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_40 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 253 254) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 253 1 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_40 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_47 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 271 273) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 271 2 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_47 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_54 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 343 348) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 343 5 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_54 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_59 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 386 388) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 386 2 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_59 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_66 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 417 422) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 417 5 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_66 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_72 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 477 493) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 477 16 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_72 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_74 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 509 525) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 509 16 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_77 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 557 573) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 557 16 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_77 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_79 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 589 605) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 589 16 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffdffcffffffffffffffffcff7fffffffffffffffffffffffffffffff7fffffdfffffffffffffffffffffffdfffffffffff7ffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3fffffffffffdfffffffffffffffffffffeffffffffffffffffffffdffffffffffffffffff7fffffffdfffffff 0x20030000000000000000300800000000000000000000000000000008000002000000000000000000000002000000000008000000000000000000200000000800000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000200000000000000000000010000000000000000000020000000000000000008000000020000000 0 r_79 g_79 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_83 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 646 655) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 646 9 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_83 g_83 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_84 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 655 663) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 655 8 false 0xfffffffffffdffffe7fffffffffffffffffbebfffffdaffffffffffffffffffffffffffff7c7fffffffffffffffffffffffffffffffffffffffffffefffffcf3ff6d6fcffffffffffffffffffffffffffffeffffffffeff7ffffffffffffffffffffe5ffb5fffdfbffffffffffffffffffffffffffffff742fffffffbfffffffffffffffffbb7fffffffffffffffffffffffffff10fff29e5effffff7fbfbffffdffff 0x20000180000000000000000041400000250000000000000000000000000000838000000000000000000000000000000000000000000010000030c009290300000000000000000000000000001000000001008000000000000000000001a004a0002040000000000000000000000000000008bd0000000400000000000000000448000000000000000000000000000ef000d61a100000080404000020000 0 r_84 g_84 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_87 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 682 688) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 682 6 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_87 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_90 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 704 720) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 704 16 false 0x3fffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffeffffbfff3ffffffffffffffffffdfffffffff7ffffffffeffffffffffffcfffffffffffffffffffffffffffffffffffdffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffff 0x4000000000000000000000100000000000040000040000000000000000000000000000000000000000100004000c00000000000000000020000000008000000001000000000000300000000000000000000000000000000000200200010000000000000000000000000000000000000000000000000000 0 r_90 g_90 [] = true by decide +kernel)⟩

end Vizing13
