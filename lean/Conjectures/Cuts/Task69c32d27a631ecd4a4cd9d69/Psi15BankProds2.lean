import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def v2_4 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (150527628, 161595836, 301975786, 323770921)
noncomputable def v2_5 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (161595836, 172664044, 290907578, 312702713)
noncomputable def v2_6 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (172664044, 183732252, 279839370, 301634505)
noncomputable def v2_7 : ℕ := Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN (183732252, 194800460, 268771162, 290566297)
noncomputable def pChunkPsi15BankProds2 := Psi14.listK (chunkOut4 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec0 : pChunkPsi15BankProds2.val.getD 0 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 0).trans (chunkOut4_getD_0 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec1 : pChunkPsi15BankProds2.val.getD 1 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 1).trans (chunkOut4_getD_1 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec2 : pChunkPsi15BankProds2.val.getD 2 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 2).trans (chunkOut4_getD_2 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec3 : pChunkPsi15BankProds2.val.getD 3 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 3).trans (chunkOut4_getD_3 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec4 : pChunkPsi15BankProds2.val.getD 4 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 4).trans (chunkOut4_getD_4 v2_4 v2_5 v2_6 v2_7)
theorem chunkPsi15BankProds2_sec5 : pChunkPsi15BankProds2.val.getD 5 0 = Psi14.secSum [v2_4, v2_5, v2_6, v2_7] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 5).trans (chunkOut4_getD_5 v2_4 v2_5 v2_6 v2_7)
theorem v2_4_top : pChunkPsi15BankProds2.val.getD 6 0 = Nat.shiftRight v2_4 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 6).trans (chunkOut4_getD_6 v2_4 v2_5 v2_6 v2_7)
theorem v2_4_pos_flag : 1 ≤ pChunkPsi15BankProds2.val.getD 6 0 := by decide +kernel
theorem v2_4_pos : 1 ≤ v2_4 := Psi14.top_pos' v2_4_top v2_4_pos_flag
theorem v2_5_top : pChunkPsi15BankProds2.val.getD 7 0 = Nat.shiftRight v2_5 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 7).trans (chunkOut4_getD_7 v2_4 v2_5 v2_6 v2_7)
theorem v2_5_pos_flag : 1 ≤ pChunkPsi15BankProds2.val.getD 7 0 := by decide +kernel
theorem v2_5_pos : 1 ≤ v2_5 := Psi14.top_pos' v2_5_top v2_5_pos_flag
theorem v2_6_top : pChunkPsi15BankProds2.val.getD 8 0 = Nat.shiftRight v2_6 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 8).trans (chunkOut4_getD_8 v2_4 v2_5 v2_6 v2_7)
theorem v2_6_pos_flag : 1 ≤ pChunkPsi15BankProds2.val.getD 8 0 := by decide +kernel
theorem v2_6_pos : 1 ≤ v2_6 := Psi14.top_pos' v2_6_top v2_6_pos_flag
theorem v2_7_top : pChunkPsi15BankProds2.val.getD 9 0 = Nat.shiftRight v2_7 (Nat.mul 16 WN) :=
  (Psi14.getD_of pChunkPsi15BankProds2.sound 9).trans (chunkOut4_getD_9 v2_4 v2_5 v2_6 v2_7)
theorem v2_7_pos_flag : 1 ≤ pChunkPsi15BankProds2.val.getD 9 0 := by decide +kernel
theorem v2_7_pos : 1 ≤ v2_7 := Psi14.top_pos' v2_7_top v2_7_pos_flag

end M69c.Psi15
