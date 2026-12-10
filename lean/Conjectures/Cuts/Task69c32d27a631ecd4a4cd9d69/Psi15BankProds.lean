import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds0
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds1
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds2
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds3
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds4
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds5
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankProds6

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def lv2_5 : List ℕ := [v2_0, v2_1, v2_2, v2_3, v2_4, v2_5, v2_6, v2_7, v2_8, v2_9, v2_10, v2_11]
theorem lv2_5_eq : lv2_5 = pl2_5.map (Psi14.pieceVal mhi5 msel5 bankV5 slVV5 KS WN) := rfl
theorem lv2_5_vals : lv2_5 = vals2_5 := by
  unfold vals2_5; rw [lv2_5_eq, bankV5_eq, slVV5_eq]
noncomputable def lv3a_5 : List ℕ := [v3a_0, v3a_1, v3a_2]
theorem lv3a_5_eq : lv3a_5 = pl3a_5.map (Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN) := rfl
theorem lv3a_5_vals : lv3a_5 = vals3a_5 := by
  unfold vals3a_5; rw [lv3a_5_eq, bankV5_eq, slQV5_eq]
noncomputable def lv3b_5 : List ℕ := [v3b_0, v3b_1, v3b_2, v3b_3]
theorem lv3b_5_eq : lv3b_5 = pl3b_5.map (Psi14.pieceVal mhi5 msel5 bankV5 slQV5 KS WN) := rfl
theorem lv3b_5_vals : lv3b_5 = vals3b_5 := by
  unfold vals3b_5; rw [lv3b_5_eq, bankV5_eq, slQV5_eq]
noncomputable def lv4_5 : List ℕ := [v4_0, v4_1, v4_2]
theorem lv4_5_eq : lv4_5 = pl4_5.map (Psi14.pieceVal mhi5 msel5 slQ2V5 slQ2V5 KS WN) := rfl
theorem lv4_5_vals : lv4_5 = vals4_5 := by
  unfold vals4_5; rw [lv4_5_eq, slQ2V5_eq]

noncomputable def tp2_5 : List ℕ := [pChunkPsi15BankProds1.val.getD 6 0, pChunkPsi15BankProds1.val.getD 7 0, pChunkPsi15BankProds1.val.getD 8 0, pChunkPsi15BankProds1.val.getD 9 0, pChunkPsi15BankProds2.val.getD 6 0, pChunkPsi15BankProds2.val.getD 7 0, pChunkPsi15BankProds2.val.getD 8 0, pChunkPsi15BankProds2.val.getD 9 0, pChunkPsi15BankProds3.val.getD 6 0, pChunkPsi15BankProds3.val.getD 7 0, pChunkPsi15BankProds3.val.getD 8 0, pChunkPsi15BankProds3.val.getD 9 0]
theorem tp2_5_eq : tp2_5 = lv2_5.map (fun v => Nat.shiftRight v (Nat.mul 16 WN)) := (Psi14.topl_cons v2_0_top (Psi14.topl_cons v2_1_top (Psi14.topl_cons v2_2_top (Psi14.topl_cons v2_3_top (Psi14.topl_cons v2_4_top (Psi14.topl_cons v2_5_top (Psi14.topl_cons v2_6_top (Psi14.topl_cons v2_7_top (Psi14.topl_cons v2_8_top (Psi14.topl_cons v2_9_top (Psi14.topl_cons v2_10_top (Psi14.topl_cons v2_11_top (Psi14.topl_nil (Nat.mul 16 WN))))))))))))))
theorem tp2_5_pos : ∀ v ∈ lv2_5, 1 ≤ v := (Psi14.all_cons (P := fun v => 1 ≤ v) v2_0_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_1_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_2_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_3_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_4_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_5_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_6_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_7_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_8_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_9_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_10_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v2_11_pos (Psi14.all_nil (fun v => 1 ≤ v))))))))))))))
theorem vals2_5_pos : ∀ v ∈ vals2_5, 1 ≤ v := lv2_5_vals ▸ tp2_5_pos
noncomputable def tp3a_5 : List ℕ := [pChunkPsi15BankProds4.val.getD 6 0, pChunkPsi15BankProds4.val.getD 7 0, pChunkPsi15BankProds4.val.getD 8 0]
theorem tp3a_5_eq : tp3a_5 = lv3a_5.map (fun v => Nat.shiftRight v (Nat.mul 16 WN)) := (Psi14.topl_cons v3a_0_top (Psi14.topl_cons v3a_1_top (Psi14.topl_cons v3a_2_top (Psi14.topl_nil (Nat.mul 16 WN)))))
theorem tp3a_5_pos : ∀ v ∈ lv3a_5, 1 ≤ v := (Psi14.all_cons (P := fun v => 1 ≤ v) v3a_0_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v3a_1_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v3a_2_pos (Psi14.all_nil (fun v => 1 ≤ v)))))
theorem vals3a_5_pos : ∀ v ∈ vals3a_5, 1 ≤ v := lv3a_5_vals ▸ tp3a_5_pos
noncomputable def tp3b_5 : List ℕ := [pChunkPsi15BankProds5.val.getD 6 0, pChunkPsi15BankProds5.val.getD 7 0, pChunkPsi15BankProds5.val.getD 8 0, pChunkPsi15BankProds5.val.getD 9 0]
theorem tp3b_5_eq : tp3b_5 = lv3b_5.map (fun v => Nat.shiftRight v (Nat.mul 16 WN)) := (Psi14.topl_cons v3b_0_top (Psi14.topl_cons v3b_1_top (Psi14.topl_cons v3b_2_top (Psi14.topl_cons v3b_3_top (Psi14.topl_nil (Nat.mul 16 WN))))))
theorem tp3b_5_pos : ∀ v ∈ lv3b_5, 1 ≤ v := (Psi14.all_cons (P := fun v => 1 ≤ v) v3b_0_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v3b_1_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v3b_2_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v3b_3_pos (Psi14.all_nil (fun v => 1 ≤ v))))))
theorem vals3b_5_pos : ∀ v ∈ vals3b_5, 1 ≤ v := lv3b_5_vals ▸ tp3b_5_pos
noncomputable def tp4_5 : List ℕ := [qdAll5.val.getD 12 0, qdAll5.val.getD 13 0, qdAll5.val.getD 14 0]
theorem tp4_5_eq : tp4_5 = lv4_5.map (fun v => Nat.shiftRight v (Nat.mul 16 WN)) := (Psi14.topl_cons v4_0_top (Psi14.topl_cons v4_1_top (Psi14.topl_cons v4_2_top (Psi14.topl_nil (Nat.mul 16 WN)))))
theorem tp4_5_pos : ∀ v ∈ lv4_5, 1 ≤ v := (Psi14.all_cons (P := fun v => 1 ≤ v) v4_0_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v4_1_pos (Psi14.all_cons (P := fun v => 1 ≤ v) v4_2_pos (Psi14.all_nil (fun v => 1 ≤ v)))))
theorem vals4_5_pos : ∀ v ∈ vals4_5, 1 ≤ v := lv4_5_vals ▸ tp4_5_pos
noncomputable def sv2_5_0 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 0 0) (Nat.add (pChunkPsi15BankProds2.val.getD 0 0) (pChunkPsi15BankProds3.val.getD 0 0))
theorem sv2_5_0_eq : sv2_5_0 = sec2_5 0 := sec2_of5 0 (sec_two5 chunkPsi15BankProds1_sec0 (sec_two5 chunkPsi15BankProds2_sec0 chunkPsi15BankProds3_sec0 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_0 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 0 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 0 0))
theorem sv3_5_0_eq : sv3_5_0 = sec3_5 0 := sec3_of5 0 chunkPsi15BankProds4_sec0 lv3a_5_vals chunkPsi15BankProds5_sec0 lv3b_5_vals
noncomputable def sv4_5_0 : ℕ := qdAll5.val.getD 6 0
theorem sv4_5_0_eq : sv4_5_0 = sec4_5 0 := sec4_of5 0 v4_sec0 lv4_5_vals
noncomputable def sv2_5_1 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 1 0) (Nat.add (pChunkPsi15BankProds2.val.getD 1 0) (pChunkPsi15BankProds3.val.getD 1 0))
theorem sv2_5_1_eq : sv2_5_1 = sec2_5 1 := sec2_of5 1 (sec_two5 chunkPsi15BankProds1_sec1 (sec_two5 chunkPsi15BankProds2_sec1 chunkPsi15BankProds3_sec1 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_1 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 1 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 1 0))
theorem sv3_5_1_eq : sv3_5_1 = sec3_5 1 := sec3_of5 1 chunkPsi15BankProds4_sec1 lv3a_5_vals chunkPsi15BankProds5_sec1 lv3b_5_vals
noncomputable def sv4_5_1 : ℕ := qdAll5.val.getD 7 0
theorem sv4_5_1_eq : sv4_5_1 = sec4_5 1 := sec4_of5 1 v4_sec1 lv4_5_vals
noncomputable def sv2_5_2 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 2 0) (Nat.add (pChunkPsi15BankProds2.val.getD 2 0) (pChunkPsi15BankProds3.val.getD 2 0))
theorem sv2_5_2_eq : sv2_5_2 = sec2_5 2 := sec2_of5 2 (sec_two5 chunkPsi15BankProds1_sec2 (sec_two5 chunkPsi15BankProds2_sec2 chunkPsi15BankProds3_sec2 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_2 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 2 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 2 0))
theorem sv3_5_2_eq : sv3_5_2 = sec3_5 2 := sec3_of5 2 chunkPsi15BankProds4_sec2 lv3a_5_vals chunkPsi15BankProds5_sec2 lv3b_5_vals
noncomputable def sv4_5_2 : ℕ := qdAll5.val.getD 8 0
theorem sv4_5_2_eq : sv4_5_2 = sec4_5 2 := sec4_of5 2 v4_sec2 lv4_5_vals
noncomputable def sv2_5_3 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 3 0) (Nat.add (pChunkPsi15BankProds2.val.getD 3 0) (pChunkPsi15BankProds3.val.getD 3 0))
theorem sv2_5_3_eq : sv2_5_3 = sec2_5 3 := sec2_of5 3 (sec_two5 chunkPsi15BankProds1_sec3 (sec_two5 chunkPsi15BankProds2_sec3 chunkPsi15BankProds3_sec3 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_3 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 3 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 3 0))
theorem sv3_5_3_eq : sv3_5_3 = sec3_5 3 := sec3_of5 3 chunkPsi15BankProds4_sec3 lv3a_5_vals chunkPsi15BankProds5_sec3 lv3b_5_vals
noncomputable def sv4_5_3 : ℕ := qdAll5.val.getD 9 0
theorem sv4_5_3_eq : sv4_5_3 = sec4_5 3 := sec4_of5 3 v4_sec3 lv4_5_vals
noncomputable def sv2_5_4 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 4 0) (Nat.add (pChunkPsi15BankProds2.val.getD 4 0) (pChunkPsi15BankProds3.val.getD 4 0))
theorem sv2_5_4_eq : sv2_5_4 = sec2_5 4 := sec2_of5 4 (sec_two5 chunkPsi15BankProds1_sec4 (sec_two5 chunkPsi15BankProds2_sec4 chunkPsi15BankProds3_sec4 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_4 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 4 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 4 0))
theorem sv3_5_4_eq : sv3_5_4 = sec3_5 4 := sec3_of5 4 chunkPsi15BankProds4_sec4 lv3a_5_vals chunkPsi15BankProds5_sec4 lv3b_5_vals
noncomputable def sv4_5_4 : ℕ := qdAll5.val.getD 10 0
theorem sv4_5_4_eq : sv4_5_4 = sec4_5 4 := sec4_of5 4 v4_sec4 lv4_5_vals
noncomputable def sv2_5_5 : ℕ := Nat.add (pChunkPsi15BankProds1.val.getD 5 0) (Nat.add (pChunkPsi15BankProds2.val.getD 5 0) (pChunkPsi15BankProds3.val.getD 5 0))
theorem sv2_5_5_eq : sv2_5_5 = sec2_5 5 := sec2_of5 5 (sec_two5 chunkPsi15BankProds1_sec5 (sec_two5 chunkPsi15BankProds2_sec5 chunkPsi15BankProds3_sec5 rfl) rfl) lv2_5_vals
noncomputable def sv3_5_5 : ℕ := Nat.add (pChunkPsi15BankProds4.val.getD 5 0) (Nat.mul 3 (pChunkPsi15BankProds5.val.getD 5 0))
theorem sv3_5_5_eq : sv3_5_5 = sec3_5 5 := sec3_of5 5 chunkPsi15BankProds4_sec5 lv3a_5_vals chunkPsi15BankProds5_sec5 lv3b_5_vals
noncomputable def sv4_5_5 : ℕ := qdAll5.val.getD 11 0
theorem sv4_5_5_eq : sv4_5_5 = sec4_5 5 := sec4_of5 5 v4_sec5 lv4_5_vals
noncomputable def secV2_5 (s : ℕ) : ℕ := Psi14.lk1 [sv2_5_0, sv2_5_1, sv2_5_2, sv2_5_3, sv2_5_4, sv2_5_5] s (sec2_5 s)
theorem secV2_5_eq : secV2_5 = sec2_5 := funext fun s => Psi14.lk1_eq (Psi14.tab1_cons sv2_5_0_eq rfl (Psi14.tab1_cons sv2_5_1_eq rfl (Psi14.tab1_cons sv2_5_2_eq rfl (Psi14.tab1_cons sv2_5_3_eq rfl (Psi14.tab1_cons sv2_5_4_eq rfl (Psi14.tab1_cons sv2_5_5_eq rfl (Psi14.tab1_nil sec2_5 6))))))) s
noncomputable def secV3_5 (s : ℕ) : ℕ := Psi14.lk1 [sv3_5_0, sv3_5_1, sv3_5_2, sv3_5_3, sv3_5_4, sv3_5_5] s (sec3_5 s)
theorem secV3_5_eq : secV3_5 = sec3_5 := funext fun s => Psi14.lk1_eq (Psi14.tab1_cons sv3_5_0_eq rfl (Psi14.tab1_cons sv3_5_1_eq rfl (Psi14.tab1_cons sv3_5_2_eq rfl (Psi14.tab1_cons sv3_5_3_eq rfl (Psi14.tab1_cons sv3_5_4_eq rfl (Psi14.tab1_cons sv3_5_5_eq rfl (Psi14.tab1_nil sec3_5 6))))))) s
noncomputable def secV4_5 (s : ℕ) : ℕ := Psi14.lk1 [sv4_5_0, sv4_5_1, sv4_5_2, sv4_5_3, sv4_5_4, sv4_5_5] s (sec4_5 s)
theorem secV4_5_eq : secV4_5 = sec4_5 := funext fun s => Psi14.lk1_eq (Psi14.tab1_cons sv4_5_0_eq rfl (Psi14.tab1_cons sv4_5_1_eq rfl (Psi14.tab1_cons sv4_5_2_eq rfl (Psi14.tab1_cons sv4_5_3_eq rfl (Psi14.tab1_cons sv4_5_4_eq rfl (Psi14.tab1_cons sv4_5_5_eq rfl (Psi14.tab1_nil sec4_5 6))))))) s

noncomputable def st0K5 := Psi14.natK (st0X5 (tot2T5 cumBK5.val tp2_5) (tot3T5 cumBK5.val cumQK5.val tp3a_5 tp3b_5) (tot4T5 cumQ2K5.val tp4_5))
theorem st0K5_eq : st0K5.val = st0_5 :=
  st0K5.sound.trans ((st0T5_congr cumBK5_eq cumQK5_eq (Psi14.tpm tp2_5_eq lv2_5_vals)
    (Psi14.tpm tp3a_5_eq lv3a_5_vals) (Psi14.tpm tp3b_5_eq lv3b_5_vals) cumQ2K5_eq
    (Psi14.tpm tp4_5_eq lv4_5_vals)).trans st0T5_eq)

end M69c.Psi15
