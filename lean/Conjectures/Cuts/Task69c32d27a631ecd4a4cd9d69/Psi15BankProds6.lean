import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15BankQ

noncomputable section

namespace M69c.Psi15

open Psi14 (linkTy linkLM linkPM LMem PM)
open scoped Classical

noncomputable def rAAv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 TA (Nat.sub HQ1_5 TA)) (bankV5 TA (Nat.sub HQ1_5 TA))
noncomputable def rABv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 TA (Nat.sub HQ1_5 TA)) (bankV5 HQ1_5 (Nat.sub HQ2_5 HQ1_5))
noncomputable def rACv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 TA (Nat.sub HQ1_5 TA)) (bankV5 HQ2_5 (Nat.sub TQ5 HQ2_5))
noncomputable def rBBv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankV5 HQ1_5 (Nat.sub HQ2_5 HQ1_5))
noncomputable def rBCv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankV5 HQ2_5 (Nat.sub TQ5 HQ2_5))
noncomputable def rCCv5 : ℕ := Psi14.pfull mhi5 msel5 (bankV5 HQ2_5 (Nat.sub TQ5 HQ2_5)) (bankV5 HQ2_5 (Nat.sub TQ5 HQ2_5))
noncomputable def slQ2V5 (t len : ℕ) : ℕ := Psi14.six rAAv5 rABv5 rACv5 rBBv5 rBCv5 rCCv5 TA HQ1_5 HQ2_5 t len
noncomputable def v4_0 : ℕ := Psi14.pieceVal mhi5 msel5 slQ2V5 slQ2V5 KS WN (212509592, 228936047, 234635575, 261788957)
noncomputable def v4_1 : ℕ := Psi14.pieceVal mhi5 msel5 slQ2V5 slQ2V5 KS WN (228936047, 245362502, 218209120, 245362502)
noncomputable def v4_2 : ℕ := Psi14.pieceVal mhi5 msel5 slQ2V5 slQ2V5 KS WN (245362502, 261788957, 212509592, 228936047)
noncomputable def qdAllList5 : List ℕ := [cond (Nat.ble 1 rAAv5) 1 0, cond (Nat.ble 1 rABv5) 1 0, cond (Nat.ble 1 rACv5) 1 0, cond (Nat.ble 1 rBBv5) 1 0, cond (Nat.ble 1 rBCv5) 1 0, cond (Nat.ble 1 rCCv5) 1 0, Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 0) (secLen5 0), Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 1) (secLen5 1), Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 2) (secLen5 2), Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 3) (secLen5 3), Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 4) (secLen5 4), Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 5) (secLen5 5), Nat.shiftRight v4_0 (Nat.mul 16 WN), Nat.shiftRight v4_1 (Nat.mul 16 WN), Nat.shiftRight v4_2 (Nat.mul 16 WN), Psi14.stS1 slQ2V5 0 212509592 212509592, Psi14.stS2 slQ2V5 0 212509592 212509592, Psi14.stSf slQ2V5 212509592 212509592, Psi14.stS1 slQ2V5 1424882 212509592 218209120, Psi14.stS2 slQ2V5 1424882 212509592 218209120, Psi14.stSf slQ2V5 212509592 218209120, Psi14.stS1 slQ2V5 2681732 218209120 228936047, Psi14.stS2 slQ2V5 2681732 218209120 228936047, Psi14.stSf slQ2V5 218209120 228936047, Psi14.stS1 slQ2V5 1424882 228936047 234635575, Psi14.stS2 slQ2V5 1424882 228936047 234635575, Psi14.stSf slQ2V5 228936047 234635575, Psi14.stS1 slQ2V5 2681732 234635575 245362502, Psi14.stS2 slQ2V5 2681732 234635575 245362502, Psi14.stSf slQ2V5 234635575 245362502, Psi14.stS1 slQ2V5 4106614 245362502 261788957, Psi14.stS2 slQ2V5 4106614 245362502 261788957, Psi14.stSf slQ2V5 245362502 261788957]
noncomputable def qdAll5 := Psi14.listK qdAllList5

theorem rAA5_eq : rAAv5 = rAA5 := pfull_at5 (bankV5_at TA (Nat.sub HQ1_5 TA)) (bankV5_at TA (Nat.sub HQ1_5 TA))
theorem rAB5_eq : rABv5 = rAB5 := pfull_at5 (bankV5_at TA (Nat.sub HQ1_5 TA)) (bankV5_at HQ1_5 (Nat.sub HQ2_5 HQ1_5))
theorem rAC5_eq : rACv5 = rAC5 := pfull_at5 (bankV5_at TA (Nat.sub HQ1_5 TA)) (bankV5_at HQ2_5 (Nat.sub TQ5 HQ2_5))
theorem rBB5_eq : rBBv5 = rBB5 := pfull_at5 (bankV5_at HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankV5_at HQ1_5 (Nat.sub HQ2_5 HQ1_5))
theorem rBC5_eq : rBCv5 = rBC5 := pfull_at5 (bankV5_at HQ1_5 (Nat.sub HQ2_5 HQ1_5)) (bankV5_at HQ2_5 (Nat.sub TQ5 HQ2_5))
theorem rCC5_eq : rCCv5 = rCC5 := pfull_at5 (bankV5_at HQ2_5 (Nat.sub TQ5 HQ2_5)) (bankV5_at HQ2_5 (Nat.sub TQ5 HQ2_5))
theorem slQ2V5_eq : slQ2V5 = slQ2_5 := by
  funext t len; unfold slQ2V5 slQ2_5; rw [rAA5_eq, rAB5_eq, rAC5_eq, rBB5_eq, rBC5_eq, rCC5_eq]

theorem rAA5_flag : qdAll5.val.getD 0 0 = 1 := by decide +kernel
theorem rAA5_pos : 1 ≤ rAA5 := by
  have hf : cond (Nat.ble 1 rAAv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 0).trans (Psi14.getD_at0 _ _)).symm.trans rAA5_flag
  exact rAA5_eq ▸ Psi14.pos_of_flag hf
theorem rAB5_flag : qdAll5.val.getD 1 0 = 1 := by decide +kernel
theorem rAB5_pos : 1 ≤ rAB5 := by
  have hf : cond (Nat.ble 1 rABv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 1).trans (Psi14.getD_at1 _ _ _)).symm.trans rAB5_flag
  exact rAB5_eq ▸ Psi14.pos_of_flag hf
theorem rAC5_flag : qdAll5.val.getD 2 0 = 1 := by decide +kernel
theorem rAC5_pos : 1 ≤ rAC5 := by
  have hf : cond (Nat.ble 1 rACv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 2).trans (Psi14.getD_at2 _ _ _ _)).symm.trans rAC5_flag
  exact rAC5_eq ▸ Psi14.pos_of_flag hf
theorem rBB5_flag : qdAll5.val.getD 3 0 = 1 := by decide +kernel
theorem rBB5_pos : 1 ≤ rBB5 := by
  have hf : cond (Nat.ble 1 rBBv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 3).trans (Psi14.getD_at3 _ _ _ _ _)).symm.trans rBB5_flag
  exact rBB5_eq ▸ Psi14.pos_of_flag hf
theorem rBC5_flag : qdAll5.val.getD 4 0 = 1 := by decide +kernel
theorem rBC5_pos : 1 ≤ rBC5 := by
  have hf : cond (Nat.ble 1 rBCv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 4).trans (Psi14.getD_at4 _ _ _ _ _ _)).symm.trans rBC5_flag
  exact rBC5_eq ▸ Psi14.pos_of_flag hf
theorem rCC5_flag : qdAll5.val.getD 5 0 = 1 := by decide +kernel
theorem rCC5_pos : 1 ≤ rCC5 := by
  have hf : cond (Nat.ble 1 rCCv5) 1 0 = 1 := ((Psi14.getD_of qdAll5.sound 5).trans (Psi14.getD_at5 _ _ _ _ _ _ _)).symm.trans rCC5_flag
  exact rCC5_eq ▸ Psi14.pos_of_flag hf
theorem rQ2_reads5 : Psi14.Reads slQ2_5 (Psi14.cv (Psi14.cutF hB5 0 TQ5) (Psi14.cutF hB5 0 TQ5)) :=
  readsQ2_5' data_cfg5 rAA5_pos rAB5_pos rAC5_pos rBB5_pos rBC5_pos rCC5_pos

theorem v4_sec0 : qdAll5.val.getD 6 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 0) (secLen5 0) :=
  (Psi14.getD_of qdAll5.sound 6).trans (Psi14.getD_at6 _ _ _ _ _ _ _ _)
theorem v4_sec1 : qdAll5.val.getD 7 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 1) (secLen5 1) :=
  (Psi14.getD_of qdAll5.sound 7).trans (Psi14.getD_at7 _ _ _ _ _ _ _ _ _)
theorem v4_sec2 : qdAll5.val.getD 8 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 2) (secLen5 2) :=
  (Psi14.getD_of qdAll5.sound 8).trans (Psi14.getD_at8 _ _ _ _ _ _ _ _ _ _)
theorem v4_sec3 : qdAll5.val.getD 9 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 3) (secLen5 3) :=
  (Psi14.getD_of qdAll5.sound 9).trans (Psi14.getD_at9 _ _ _ _ _ _ _ _ _ _ _)
theorem v4_sec4 : qdAll5.val.getD 10 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 4) (secLen5 4) :=
  (Psi14.getD_of qdAll5.sound 10).trans (Psi14.getD_at10 _ _ _ _ _ _ _ _ _ _ _ _)
theorem v4_sec5 : qdAll5.val.getD 11 0 = Psi14.secSum [v4_0, v4_1, v4_2] (Psi14.secOff 5) (secLen5 5) :=
  (Psi14.getD_of qdAll5.sound 11).trans (Psi14.getD_at11 _ _ _ _ _ _ _ _ _ _ _ _ _)
theorem v4_0_top : qdAll5.val.getD 12 0 = Nat.shiftRight v4_0 (Nat.mul 16 WN) := (Psi14.getD_of qdAll5.sound 12).trans (Psi14.getD_at12 _ _ _ _ _ _ _ _ _ _ _ _ _ _)
theorem v4_0_pos_flag : 1 ≤ qdAll5.val.getD 12 0 := by decide +kernel
theorem v4_0_pos : 1 ≤ v4_0 := Psi14.top_pos' v4_0_top v4_0_pos_flag
theorem v4_1_top : qdAll5.val.getD 13 0 = Nat.shiftRight v4_1 (Nat.mul 16 WN) := (Psi14.getD_of qdAll5.sound 13).trans (Psi14.getD_at13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
theorem v4_1_pos_flag : 1 ≤ qdAll5.val.getD 13 0 := by decide +kernel
theorem v4_1_pos : 1 ≤ v4_1 := Psi14.top_pos' v4_1_top v4_1_pos_flag
theorem v4_2_top : qdAll5.val.getD 14 0 = Nat.shiftRight v4_2 (Nat.mul 16 WN) := (Psi14.getD_of qdAll5.sound 14).trans (Psi14.getD_at14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
theorem v4_2_pos_flag : 1 ≤ qdAll5.val.getD 14 0 := by decide +kernel
theorem v4_2_pos : 1 ≤ v4_2 := Psi14.top_pos' v4_2_top v4_2_pos_flag

theorem tu5_f_30 : qdAll5.val.getD 32 0 = 1 := by decide +kernel
theorem tu5_f_27 : qdAll5.val.getD 29 0 = 1 := by decide +kernel
theorem tu5_f_24 : qdAll5.val.getD 26 0 = 1 := by decide +kernel
theorem tu5_f_21 : qdAll5.val.getD 23 0 = 1 := by decide +kernel
theorem tu5_f_18 : qdAll5.val.getD 20 0 = 1 := by decide +kernel
theorem tu5_f_15 : qdAll5.val.getD 17 0 = 1 := by decide +kernel
noncomputable def tuT5 : List (ℕ × ℕ × ℕ × ℕ) := [(212509592, 212509592, qdAll5.val.getD 15 0, qdAll5.val.getD 16 0), (212509592, 218209120, qdAll5.val.getD 18 0, qdAll5.val.getD 19 0), (218209120, 228936047, qdAll5.val.getD 21 0, qdAll5.val.getD 22 0), (228936047, 234635575, qdAll5.val.getD 24 0, qdAll5.val.getD 25 0), (234635575, 245362502, qdAll5.val.getD 27 0, qdAll5.val.getD 28 0), (245362502, 261788957, qdAll5.val.getD 30 0, qdAll5.val.getD 31 0)]
noncomputable def tuV5 (p g : ℕ) : ℕ × ℕ := Psi14.lkp tuT5 p g (Psi14.stepTot slQ2V5 p g)
noncomputable def cumQ2K5 := Psi14.natK (Psi14.cumTabL tuV5 gridQ25 (gridQ25.headD 0) 0 0)
theorem tuV5_eq : tuV5 = Psi14.stepTot slQ2_5 := Psi14.stepV_eq slQ2V5_eq (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 212509592 212509592 0 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 15).trans (Psi14.getD_at15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ((Psi14.getD_of qdAll5.sound 16).trans (Psi14.getD_at16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ((Psi14.getD_of qdAll5.sound 17).trans (Psi14.getD_at17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) tu5_f_15) (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 212509592 218209120 1424882 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 18).trans (Psi14.getD_at18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ((Psi14.getD_of qdAll5.sound 19).trans (Psi14.getD_at19 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ((Psi14.getD_of qdAll5.sound 20).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0).trans (Psi14.getD_at0 _ _))) tu5_f_18) (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 218209120 228936047 2681732 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 21).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1).trans (Psi14.getD_at1 _ _ _))) ((Psi14.getD_of qdAll5.sound 22).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2).trans (Psi14.getD_at2 _ _ _ _))) ((Psi14.getD_of qdAll5.sound 23).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3).trans (Psi14.getD_at3 _ _ _ _ _))) tu5_f_21) (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 228936047 234635575 1424882 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 24).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4).trans (Psi14.getD_at4 _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 25).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5).trans (Psi14.getD_at5 _ _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 26).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 6).trans (Psi14.getD_at6 _ _ _ _ _ _ _ _))) tu5_f_24) (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 234635575 245362502 2681732 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 27).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 7).trans (Psi14.getD_at7 _ _ _ _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 28).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 8).trans (Psi14.getD_at8 _ _ _ _ _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 29).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 9).trans (Psi14.getD_at9 _ _ _ _ _ _ _ _ _ _ _))) tu5_f_27) (Psi14.tabp_cons (Psi14.stS_of rQ2_reads5 245362502 261788957 4106614 (by decide) (by decide) (by decide) (by decide) slQ2V5_eq ((Psi14.getD_of qdAll5.sound 30).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 10).trans (Psi14.getD_at10 _ _ _ _ _ _ _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 31).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 11).trans (Psi14.getD_at11 _ _ _ _ _ _ _ _ _ _ _ _ _))) ((Psi14.getD_of qdAll5.sound 32).trans ((getD_drop20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 12).trans (Psi14.getD_at12 _ _ _ _ _ _ _ _ _ _ _ _ _ _))) tu5_f_30) (Psi14.tabp_nil (Psi14.stepTot slQ2_5))))))))
theorem cumQ2K5_eq : cumQ2K5.val = cumQ2_5 := Psi14.cum_of gridQ25 tuV5_eq cumQ2K5.sound

end M69c.Psi15
