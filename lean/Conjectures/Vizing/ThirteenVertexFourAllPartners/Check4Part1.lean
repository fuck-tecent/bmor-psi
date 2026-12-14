import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg3
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg4
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg5
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg6
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen0

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_0 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 0 16) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 0 16 false 0x7fffffffffffffffffffffffffffffffffffffffff 0 0 r_0 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_8 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 128 144) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 128 16 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_8 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_9 : PLift (MidRangeCovered 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 144 153) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]] (validC0s 4 0 [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2],[1,0,3,2],[1,2,3,0],[1,3,0,2],[2,0,3,1],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,2,0,1],[3,2,1,0]])).1 144 9 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_10 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 0 16) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 0 16 false 0x1fffffffffffffffffffff 0 0 r_10 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_25 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 144 147) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 144 3 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_25 g_25 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_30 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 177 183) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 177 6 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_30 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_31 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 183 197) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 183 14 false 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffdfffffffffffffffffffffffffffdfbffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x30000000000020000000000000000000000000002040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 r_31 g_31 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_33 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 213 220) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 213 7 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_33 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_38 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 238 248) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 238 10 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff67bfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x200000000009840000000000000800000000000000000000000000000000000000000000020000000000400002000000000000000000000000000000000000000000000000000000000000000000000 0 r_38 g_38 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_39 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 248 253) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 248 5 false 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_39 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_41 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 254 255) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 254 1 false 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_41 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_44 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 261 262) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 261 1 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_44 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_48 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 273 289) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 273 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_48 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_50 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 301 312) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 301 11 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_50 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_53 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 339 343) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 339 4 false 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_53 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_55 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 348 363) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 348 15 false 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x10000000000000000000000000000000000000000100000600000000000000000000000000000000000000000000000000000000000000000000000 0 r_55 g_55 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_58 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 384 386) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 384 2 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_58 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_63 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 405 408) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 405 3 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_63 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_67 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 422 426) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 422 4 false 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_67 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_78 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 573 589) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 573 16 false 0x3ffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffff7ffbbfefbfbfffffffffffffffff 0x2000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000008004401040400000000000000000 0 r_78 g_78 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_80 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 605 621) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 605 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_80 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_89 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 697 704) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 697 7 false 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_89 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_91 : PLift (MidRangeCovered 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 720 736) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 4 (collectMidC0List 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]] (validC0s 4 1 [[0,1,3,2],[1,0,2,3],[1,0,3,2]])).1 720 16 false 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 r_91 #[] [] = true by decide +kernel)⟩

end Vizing13
