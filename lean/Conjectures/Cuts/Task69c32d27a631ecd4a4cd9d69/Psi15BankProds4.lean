import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def v3a_0 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (106254796, 132818495, 330753127, 368043753)
noncomputable def v3a_1 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (132818495, 159382194, 304189428, 341480054)
noncomputable def v3a_2 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (159382194, 185945893, 277625729, 314916355)
noncomputable def pChunkPsi15BankProds4 := Psi14.listK (chunkOut3 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec0 : pChunkPsi15BankProds4.val.getD 0 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 0).trans (chunkOut3_getD_0 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec1 : pChunkPsi15BankProds4.val.getD 1 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 1).trans (chunkOut3_getD_1 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec2 : pChunkPsi15BankProds4.val.getD 2 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 2).trans (chunkOut3_getD_2 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec3 : pChunkPsi15BankProds4.val.getD 3 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 3).trans (chunkOut3_getD_3 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec4 : pChunkPsi15BankProds4.val.getD 4 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 4).trans (chunkOut3_getD_4 v3a_0 v3a_1 v3a_2)
theorem chunkPsi15BankProds4_sec5 : pChunkPsi15BankProds4.val.getD 5 0 = Psi14.secSum [v3a_0, v3a_1, v3a_2] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 5).trans (chunkOut3_getD_5 v3a_0 v3a_1 v3a_2)
theorem v3a_0_top : pChunkPsi15BankProds4.val.getD 6 0 = Nat.shiftRight v3a_0 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 6).trans (chunkOut3_getD_6 v3a_0 v3a_1 v3a_2)
theorem v3a_0_pos_flag : 1 ≤ pChunkPsi15BankProds4.val.getD 6 0 := by decide +kernel
theorem v3a_0_pos : 1 ≤ v3a_0 := Psi14.top_pos' v3a_0_top v3a_0_pos_flag
theorem v3a_1_top : pChunkPsi15BankProds4.val.getD 7 0 = Nat.shiftRight v3a_1 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 7).trans (chunkOut3_getD_7 v3a_0 v3a_1 v3a_2)
theorem v3a_1_pos_flag : 1 ≤ pChunkPsi15BankProds4.val.getD 7 0 := by decide +kernel
theorem v3a_1_pos : 1 ≤ v3a_1 := Psi14.top_pos' v3a_1_top v3a_1_pos_flag
theorem v3a_2_top : pChunkPsi15BankProds4.val.getD 8 0 = Nat.shiftRight v3a_2 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds4.sound 8).trans (chunkOut3_getD_8 v3a_0 v3a_1 v3a_2)
theorem v3a_2_pos_flag : 1 ≤ pChunkPsi15BankProds4.val.getD 8 0 := by decide +kernel
theorem v3a_2_pos : 1 ≤ v3a_2 := Psi14.top_pos' v3a_2_top v3a_2_pos_flag

end M69c.Psi15
