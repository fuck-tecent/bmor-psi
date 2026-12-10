import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def v3b_0 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (185945893, 204857026, 258714596, 288352656)
noncomputable def v3b_1 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (204857026, 223768159, 239803463, 269441523)
noncomputable def v3b_2 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (223768159, 242679292, 220892330, 250530390)
noncomputable def v3b_3 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN (242679292, 261590425, 212509592, 231619257)
noncomputable def pChunkPsi15BankProds5 := Psi14.listK (chunkOut4 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec0 : pChunkPsi15BankProds5.val.getD 0 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 0).trans (chunkOut4_getD_0 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec1 : pChunkPsi15BankProds5.val.getD 1 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 1).trans (chunkOut4_getD_1 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec2 : pChunkPsi15BankProds5.val.getD 2 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 2).trans (chunkOut4_getD_2 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec3 : pChunkPsi15BankProds5.val.getD 3 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 3).trans (chunkOut4_getD_3 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec4 : pChunkPsi15BankProds5.val.getD 4 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 4).trans (chunkOut4_getD_4 v3b_0 v3b_1 v3b_2 v3b_3)
theorem chunkPsi15BankProds5_sec5 : pChunkPsi15BankProds5.val.getD 5 0 = Psi14.secSum [v3b_0, v3b_1, v3b_2, v3b_3] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 5).trans (chunkOut4_getD_5 v3b_0 v3b_1 v3b_2 v3b_3)
theorem v3b_0_top : pChunkPsi15BankProds5.val.getD 6 0 = Nat.shiftRight v3b_0 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 6).trans (chunkOut4_getD_6 v3b_0 v3b_1 v3b_2 v3b_3)
theorem v3b_0_pos_flag : 1 ≤ pChunkPsi15BankProds5.val.getD 6 0 := by decide +kernel
theorem v3b_0_pos : 1 ≤ v3b_0 := Psi14.top_pos' v3b_0_top v3b_0_pos_flag
theorem v3b_1_top : pChunkPsi15BankProds5.val.getD 7 0 = Nat.shiftRight v3b_1 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 7).trans (chunkOut4_getD_7 v3b_0 v3b_1 v3b_2 v3b_3)
theorem v3b_1_pos_flag : 1 ≤ pChunkPsi15BankProds5.val.getD 7 0 := by decide +kernel
theorem v3b_1_pos : 1 ≤ v3b_1 := Psi14.top_pos' v3b_1_top v3b_1_pos_flag
theorem v3b_2_top : pChunkPsi15BankProds5.val.getD 8 0 = Nat.shiftRight v3b_2 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 8).trans (chunkOut4_getD_8 v3b_0 v3b_1 v3b_2 v3b_3)
theorem v3b_2_pos_flag : 1 ≤ pChunkPsi15BankProds5.val.getD 8 0 := by decide +kernel
theorem v3b_2_pos : 1 ≤ v3b_2 := Psi14.top_pos' v3b_2_top v3b_2_pos_flag
theorem v3b_3_top : pChunkPsi15BankProds5.val.getD 9 0 = Nat.shiftRight v3b_3 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds5.sound 9).trans (chunkOut4_getD_9 v3b_0 v3b_1 v3b_2 v3b_3)
theorem v3b_3_pos_flag : 1 ≤ pChunkPsi15BankProds5.val.getD 9 0 := by decide +kernel
theorem v3b_3_pos : 1 ≤ v3b_3 := Psi14.top_pos' v3b_3_top v3b_3_pos_flag

end M69c.Psi15
