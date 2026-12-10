import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def v2_0 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (106254796, 117323004, 346248618, 368043753)
noncomputable def v2_1 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (117323004, 128391212, 335180410, 356975545)
noncomputable def v2_2 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (128391212, 139459420, 324112202, 345907337)
noncomputable def v2_3 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (139459420, 150527628, 313043994, 334839129)
noncomputable def pChunkPsi15BankProds1 := Psi14.listK (chunkOut4 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec0 : pChunkPsi15BankProds1.val.getD 0 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 0).trans (chunkOut4_getD_0 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec1 : pChunkPsi15BankProds1.val.getD 1 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 1).trans (chunkOut4_getD_1 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec2 : pChunkPsi15BankProds1.val.getD 2 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 2).trans (chunkOut4_getD_2 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec3 : pChunkPsi15BankProds1.val.getD 3 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 3).trans (chunkOut4_getD_3 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec4 : pChunkPsi15BankProds1.val.getD 4 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 4).trans (chunkOut4_getD_4 v2_0 v2_1 v2_2 v2_3)
theorem chunkPsi15BankProds1_sec5 : pChunkPsi15BankProds1.val.getD 5 0 = Psi14.secSum [v2_0, v2_1, v2_2, v2_3] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 5).trans (chunkOut4_getD_5 v2_0 v2_1 v2_2 v2_3)
theorem v2_0_top : pChunkPsi15BankProds1.val.getD 6 0 = Nat.shiftRight v2_0 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 6).trans (chunkOut4_getD_6 v2_0 v2_1 v2_2 v2_3)
theorem v2_0_pos_flag : 1 ≤ pChunkPsi15BankProds1.val.getD 6 0 := by decide +kernel
theorem v2_0_pos : 1 ≤ v2_0 := Psi14.top_pos' v2_0_top v2_0_pos_flag
theorem v2_1_top : pChunkPsi15BankProds1.val.getD 7 0 = Nat.shiftRight v2_1 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 7).trans (chunkOut4_getD_7 v2_0 v2_1 v2_2 v2_3)
theorem v2_1_pos_flag : 1 ≤ pChunkPsi15BankProds1.val.getD 7 0 := by decide +kernel
theorem v2_1_pos : 1 ≤ v2_1 := Psi14.top_pos' v2_1_top v2_1_pos_flag
theorem v2_2_top : pChunkPsi15BankProds1.val.getD 8 0 = Nat.shiftRight v2_2 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 8).trans (chunkOut4_getD_8 v2_0 v2_1 v2_2 v2_3)
theorem v2_2_pos_flag : 1 ≤ pChunkPsi15BankProds1.val.getD 8 0 := by decide +kernel
theorem v2_2_pos : 1 ≤ v2_2 := Psi14.top_pos' v2_2_top v2_2_pos_flag
theorem v2_3_top : pChunkPsi15BankProds1.val.getD 9 0 = Nat.shiftRight v2_3 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds1.sound 9).trans (chunkOut4_getD_9 v2_0 v2_1 v2_2 v2_3)
theorem v2_3_pos_flag : 1 ≤ pChunkPsi15BankProds1.val.getD 9 0 := by decide +kernel
theorem v2_3_pos : 1 ≤ v2_3 := Psi14.top_pos' v2_3_top v2_3_pos_flag

end M69c.Psi15
