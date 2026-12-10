import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def v2_8 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (194800460, 205868668, 257702954, 279498089)
noncomputable def v2_9 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (205868668, 216936876, 246634746, 268429881)
noncomputable def v2_10 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (216936876, 228005084, 235566538, 257361673)
noncomputable def v2_11 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (228005084, 239073291, 224498331, 246293465)
noncomputable def pChunkPsi15BankProds3 := Psi14.listK (chunkOut4 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec0 : pChunkPsi15BankProds3.val.getD 0 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 0).trans (chunkOut4_getD_0 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec1 : pChunkPsi15BankProds3.val.getD 1 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 1).trans (chunkOut4_getD_1 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec2 : pChunkPsi15BankProds3.val.getD 2 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 2).trans (chunkOut4_getD_2 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec3 : pChunkPsi15BankProds3.val.getD 3 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 3).trans (chunkOut4_getD_3 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec4 : pChunkPsi15BankProds3.val.getD 4 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 4).trans (chunkOut4_getD_4 v2_8 v2_9 v2_10 v2_11)
theorem chunkPsi15BankProds3_sec5 : pChunkPsi15BankProds3.val.getD 5 0 = Psi14.secSum [v2_8, v2_9, v2_10, v2_11] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 5).trans (chunkOut4_getD_5 v2_8 v2_9 v2_10 v2_11)
theorem v2_8_top : pChunkPsi15BankProds3.val.getD 6 0 = Nat.shiftRight v2_8 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 6).trans (chunkOut4_getD_6 v2_8 v2_9 v2_10 v2_11)
theorem v2_8_pos_flag : 1 ≤ pChunkPsi15BankProds3.val.getD 6 0 := by decide +kernel
theorem v2_8_pos : 1 ≤ v2_8 := Psi14.top_pos' v2_8_top v2_8_pos_flag
theorem v2_9_top : pChunkPsi15BankProds3.val.getD 7 0 = Nat.shiftRight v2_9 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 7).trans (chunkOut4_getD_7 v2_8 v2_9 v2_10 v2_11)
theorem v2_9_pos_flag : 1 ≤ pChunkPsi15BankProds3.val.getD 7 0 := by decide +kernel
theorem v2_9_pos : 1 ≤ v2_9 := Psi14.top_pos' v2_9_top v2_9_pos_flag
theorem v2_10_top : pChunkPsi15BankProds3.val.getD 8 0 = Nat.shiftRight v2_10 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 8).trans (chunkOut4_getD_8 v2_8 v2_9 v2_10 v2_11)
theorem v2_10_pos_flag : 1 ≤ pChunkPsi15BankProds3.val.getD 8 0 := by decide +kernel
theorem v2_10_pos : 1 ≤ v2_10 := Psi14.top_pos' v2_10_top v2_10_pos_flag
theorem v2_11_top : pChunkPsi15BankProds3.val.getD 9 0 = Nat.shiftRight v2_11 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds3.sound 9).trans (chunkOut4_getD_9 v2_8 v2_9 v2_10 v2_11)
theorem v2_11_pos_flag : 1 ≤ pChunkPsi15BankProds3.val.getD 9 0 := by decide +kernel
theorem v2_11_pos : 1 ≤ v2_11 := Psi14.top_pos' v2_11_top v2_11_pos_flag

end M69c.Psi15
