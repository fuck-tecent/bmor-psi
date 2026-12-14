import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
section
noncomputable section
namespace CutSound.SplitRecB2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c3s {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3s co eis tau cs g V I
      (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ a _ _ => a))
      (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ _ a _ => a))
      (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ _ _ a => a)) (fun a => a) =
      Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I (fun _ a => a) := by
  simp only [Pilot.ChainS.bodyC3s, Pilot.ChainS.bodyC3m, Pilot.ChainS.bodyC3c, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3s_L3c {α : Type} (co eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg)
    (V I Mr Mi Mx : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyC3s co eis tau (Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g V I Mr Mi Mx k =
      Pilot.ChainS.bodyC3s co eis tau (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g V I Mr Mi Mx k := by
  simp only [Pilot.ChainS.bodyC3s, Pilot.ChainS.cstL3c, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyC3s_cps {α : Type} (co eis : Bool) (tau : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (V I Mr Mi Mx : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyC3s co eis tau cs g V I Mr Mi Mx k =
      k (Pilot.ChainS.bodyC3s co eis tau cs g V I Mr Mi Mx (fun a => a)) := by
  simp only [Pilot.ChainS.bodyC3s, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC3s {vM vX v3r v3i NM NX N3r N3i EM KM XM aM1 EX KX XX E3 E3' h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau
    VR VI : ℕ} {C3r C3i CS6 : List ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hM : vM = Pilot.ChainS.bodyC3m true tau h w g re im
      (fun ok Mr Mi _ => Pilot.CheckP.recB2 EM KM (ok && Pilot.ChainS.fitW KM [Mr, Mi]) XM [Mr, Mi]))
    (hX : vX = Pilot.ChainS.bodyC3m true tau h w g re im
      (fun ok _ _ Mx => Pilot.CheckP.recB2 EX KX (ok && Pilot.ChainS.fitW KX [Mx]) XX [Mx]))
    (h3r : v3r = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3s false true tau cs g VR VI
      (Pilot.CheckP.fldAt EM KM vM) (Pilot.CheckP.fldAt aM1 KM vM) (Pilot.CheckP.fldAt EX KX vX)
      (fun v => Pilot.CheckP.withChk E3 true (Pilot.CheckP.extW lb hs ww nW C3r [v]))))
    (h3i : v3i = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3s true true tau cs g VR VI
      (Pilot.CheckP.fldAt EM KM vM) (Pilot.CheckP.fldAt aM1 KM vM) (Pilot.CheckP.fldAt EX KX vX)
      (fun v => Pilot.CheckP.withChk E3' true (Pilot.CheckP.extW lb hs ww nW C3i [v]))))
    (kM : Pilot.CheckP.ckTop NM vM = true) (kX : Pilot.CheckP.ckTop NX vX = true)
    (k3r : Pilot.CheckP.ckTop N3r v3r = true) (k3i : Pilot.CheckP.ckTop N3i v3i = true)
    (hVR : VR = SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (nM : NM = EM + 2 * KM) (nX : NX = EX + 1 * KX) (xM : XM < 2^EM) (xX : XX < 2^EX) (eM1 : aM1 = EM + 1 * KM)
    (n3r : N3r = E3) (n3i : N3i = E3') (h3w : 3 * ww ≤ 128) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE3' : (lb * nW + 256 * hs) * 1 ≤ E3') (hC3r : C3r = [CS6.getD 1 0]) (hC3i : C3i = [CS6.getD 1 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C3r.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3r =
      NdRecG.recC lb hs ww nW C (C3r.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 2 0)) ∧
    (∃ C, C3i.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3i =
      NdRecG.recC lb hs ww nW C (C3i.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 3 0)) := by
  subst hC3r hC3i
  have eM := hM.trans (SplitGX.bodyC3m_cps ht h w g re im _)
  have okM := SplitG.ok_of_recB2 kM eM (nM.trans rfl)
  obtain ⟨-, -, rbM, -⟩ := NdRecG.recB2_dec eM kM (nM.trans rfl) xM
    (SplitG.fitW_lt (ChainCXS.band_split okM).2)
  have rM0 := rbM 0 (by norm_num : 0 < 2)
  have rM1 := rbM 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rM0
  rw [← eM1, SplitRec.gd1] at rM1
  have eX := hX.trans (SplitGX.bodyC3m_cps ht h w g re im _)
  have okX := SplitG.ok_of_recB2 kX eX (nX.trans rfl)
  obtain ⟨-, -, rbX, -⟩ := NdRecG.recB2_dec eX kX (nX.trans rfl) xX
    (SplitG.fitW_lt (ChainCXS.band_split okX).2)
  have rX0 := rbX 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rX0
  rw [rM0, rM1, rX0, hVR, hVI] at h3r h3i
  have e3r := ((h3r.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3s_L3c false true tau h w m2 m3 m4 m5 m6 m7 g _ _ _ _ _ _)).trans
    (bodyC3s_cps false true tau _ g _ _ _ _ _ _)
  rw [e_c3s false ht h w _ g re im _ _] at e3r
  have f3r := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 2) 0) e3r
    (by rw [← n3r]; exact k3r) hE3 h3w rfl rfl
    (fun i hi => by
      rw [SplitRecB.obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).1)
  have e3i := ((h3i.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3s_L3c true true tau h w m2 m3 m4 m5 m6 m7 g _ _ _ _ _ _)).trans
    (bodyC3s_cps true true tau _ g _ _ _ _ _ _)
  rw [e_c3s true ht h w _ g re im _ _] at e3i
  have f3i := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 3) 0) e3i
    (by rw [← n3i]; exact k3i) hE3' h3w rfl rfl
    (fun i hi => by
      rw [SplitRecB.obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).2)
  exact ⟨f3r 0 (by norm_num), f3i 0 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC67 {v67 N67 E67 E4 K4 E4' K4' E5 K5 E5' K5' v4r v4i v5r v5i h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau
    VR VI : ℕ} {C67 CS6 : List ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (h67 : v67 = Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC6 true tau h cs w VR VI
      (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4' K4' v4i) (fun re6 im6 =>
        Pilot.ChainS.chainC7 true tau h cs w VR VI (Pilot.CheckP.fldAt E5 K5 v5r) (Pilot.CheckP.fldAt E5' K5' v5i)
          (fun re7 im7 => Pilot.CheckP.withChk E67 true
            (Pilot.CheckP.extW lb hs ww nW C67 [re6, im6, re7, im7])))))
    (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (hVR : VR = SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (r4r : Pilot.CheckP.fldAt E4 K4 v4r = SplitRecB.c4s false tau h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im))
    (r4i : Pilot.CheckP.fldAt E4' K4' v4i = SplitRecB.c4s true tau h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im))
    (r5r : Pilot.CheckP.fldAt E5 K5 v5r = (SplitRecB.c5s false tau h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im
      (SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7))
    (r5i : Pilot.CheckP.fldAt E5' K5' v5i = (SplitRecB.c5s true tau h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im
      (SplitRecB.vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (SplitRecB.vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7))
    (n67 : N67 = E67) (h3w : 3 * ww ≤ 128) (hE67 : (lb * nW + 256 * hs) * 4 ≤ E67)
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 4 0, CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) ∧
    (∃ C, C67.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 2 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C67.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 3 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) := by
  subst hC67
  rw [hVR, hVI, r4r, r4i, r5r, r5i] at h67
  have e67 := (((((h67.trans (SplitG.cstL47_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRecB.chainC6_L47 true tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans
    (SplitRecB.chainC6_cps ht h _ w _ _ _ _ _)).trans
    (SplitRecB.chainC7_L47 true tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans
    (SplitRecB.c7_mask true tau h _ w _ _ _ _ _)).trans
    (SplitRecB.chainC7_cps ht h _ w _ _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 8) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl rfl
    (fun i hi => by
      rw [SplitRecB.obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 4 (by norm_num)).1, (htop 4 (by norm_num)).2, (htop 5 (by norm_num)).1,
        (htop 5 (by norm_num)).2])
  exact ⟨f67 0 (by norm_num), f67 1 (by norm_num), f67 2 (by norm_num), f67 3 (by norm_num)⟩
end CutSound.SplitRecB2
end
end
section
noncomputable section
namespace CutSound.SplitRec57
theorem tJ : Pilot.Check95.p57.t.J = 6 := by decide
theorem enW : Pilot.Nd57.pP.nW = 106616 := rfl
theorem ehs : Pilot.Check95.p57.hs = 6 := rfl
theorem twE3 : ChainPXS.TwOK true 3 (-1) (-1) := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
theorem ob0 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 0 [] = (Pilot.Q57.wr 1).A ::
    SplitRec.obG 6 29 25 81 29 1037642 863499 689356 515214 341070 166928 1037643 863501 689359 515218 341075
      166934 (Pilot.Q57.wr 1) (Pilot.Q57.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 1 [] = (Pilot.Q57.wr 2).A ::
    SplitRec.obR 0 6 27 1037643 863501 689359 515218 341075 166934 true false true (Pilot.Q57.wr 2) := rfl
theorem ob2 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 2 [] = (Pilot.Q57.wr 3).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false,
        false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4)) := rfl
theorem ob3 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 3 [] = (Pilot.Q57.wr 4).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false,
        false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4)) := rfl
theorem ob4 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 4 [] = (Pilot.Q57.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false,
        false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p57.outs Pilot.Q57.o57).getD 5 [] = (Pilot.Q57.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false,
        false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6)) := rfl
theorem gx (i : ℕ) : Pilot.Nd57.XsP.getD i 0 = [Pilot.Nd57.xGrL2.val, Pilot.Nd57.xGrL3.val, Pilot.Nd57.xGrL45.val,
    Pilot.Nd57.xGrL67.val, Pilot.Nd57.xR1L2v.val, Pilot.Nd57.xR1L3.val, Pilot.Nd57.xR1L45v.val,
    Pilot.Nd57.xR1L67.val, Pilot.Nd57.xC2L2x.val, Pilot.Nd57.xC2L3rs.val, Pilot.Nd57.xC2L3is.val,
    Pilot.Nd57.xC2L4rv.val, Pilot.Nd57.xC2L4iv.val, Pilot.Nd57.xC2L5rv.val, Pilot.Nd57.xC2L5iv.val,
    Pilot.Nd57.xC2L67.val, Pilot.Nd57.xC3L2x.val, Pilot.Nd57.xC3L3rs.val, Pilot.Nd57.xC3L3is.val,
    Pilot.Nd57.xC3L4rv.val, Pilot.Nd57.xC3L4iv.val, Pilot.Nd57.xC3L5rv.val, Pilot.Nd57.xC3L5iv.val,
    Pilot.Nd57.xC3L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd57.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd57.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd57.pP Pilot.Nd57.XsP k j = Pilot.NodesU.fld (324 * 106616 + 256 * 6) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd57.pP.E1 b (Pilot.Nd57.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd57.pP.E1 = 324 * 106616 + 256 * 6 from rfl]
theorem top57 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) {j L : ℕ} (hj : j < 6)
    (hL : Pilot.Check95.p57.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p57 Pilot.Q57.o57 j (i + 2) < 2 ^ (L * (Pilot.Nd57.pP.cs.getD i 0 + 106616)) := by
  have hj' : j < Pilot.LinT.t57.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j < 6) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (324 * 106616 + 256 * 6) i v = NdRecG.recC 324 6 27 106616 Cc c X)
    (hc : c = Pilot.Nd57.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p57 Pilot.Q57.o57 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd57.pP Pilot.Nd57.XsP k j = Pilot.NodesU.fld (324 * 106616 + 256 * 6) i v) :
    NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k j := by
  have hj' : j < Pilot.LinT.t57.J := by
    rw [← C.ht, tJ]
    exact hj6
  have hlb : Pilot.Check95.p57.lb.getD j 0 = 324 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p57.w.getD j 0 = 27 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd57.pP.lay.getD j (0, 0) = (Pilot.Check95.p57.hs * 27, 27) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 324) (w := 27) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (348 * 106616 + 256 * 6) i v = NdRecG.recC 348 6 29 106616 Cc c X)
    (hc : c = Pilot.Nd57.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p57 Pilot.Q57.o57 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd57.pP Pilot.Nd57.XsP k 0 =
      Pilot.NodesPK.reG 348 324 6 29 106616 17 (Pilot.NodesU.fld (348 * 106616 + 256 * 6) i v)) :
    NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 348) (L2 := 324) (wG := 29) (dd := 17) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd57.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p57 Pilot.Q57.o57 0 (i + 2)) :
    Pilot.NodesPK.reG 348 324 6 29 106616 17 (NdRecG.recC 348 6 29 106616 Cc (Pilot.Nd57.pP.cs.getD i 0) X) <
      2 ^ (324 * 106616 + 256 * 6) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 348) (L2 := 324) (wG := 29) (dd := 17) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 6 29 25 81 29 1037642 863499 689356 515214 341070 166928 1037643 863501
      689359 515218 341075 166934 (Pilot.Q57.wr 1) (Pilot.Q57.wr 0)).getD i 0 <
      2 ^ (348 * (Pilot.Nd57.pP.cs.getD i 0 + 106616)) := fun i hi => by
    have h := top57 C hl (j := 0) (L := 348) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRecB.recG4 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xGL2.property
    Pilot.Nd57.xGL3.property Pilot.Nd57.xGL45.property Pilot.Nd57.xGL67.property Pilot.Nd57.kGL2 Pilot.Nd57.kGL3
    Pilot.Nd57.kGL45 Pilot.Nd57.kGL67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  have hlA : ∀ j < 1, Pilot.NodesPK.reG 348 324 6 29 106616 17
      (Pilot.NodesU.fld (348 * 106616 + 256 * 6) j (Pilot.CheckP.fldAt 0 37103904 Pilot.Nd57.xGL2.val)) <
      2 ^ (324 * 106616 + 256 * 6) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g2
    rw [he]
    exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
  have hlB : ∀ j < 1, Pilot.NodesPK.reG 348 324 6 29 106616 17
      (Pilot.NodesU.fld (348 * 106616 + 256 * 6) j Pilot.Nd57.xGL3.val) < 2 ^ (324 * 106616 + 256 * 6) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g3
    rw [he]
    exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlC : ∀ j < 2, Pilot.NodesPK.reG 348 324 6 29 106616 17
      (Pilot.NodesU.fld (348 * 106616 + 256 * 6) j (Pilot.CheckP.fldAt 0 74207808 Pilot.Nd57.xGL45.val)) <
      2 ^ (324 * 106616 + 256 * 6) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g4
      rw [he]
      exact regLt C hl (i := 2) (by norm_num) hC (SplitRec.xo_cons ob0 2).symm
    · obtain ⟨Cc, hC, he⟩ := g5
      rw [he]
      exact regLt C hl (i := 3) (by norm_num) hC (SplitRec.xo_cons ob0 3).symm
  have hlD : ∀ j < 2, Pilot.NodesPK.reG 348 324 6 29 106616 17
      (Pilot.NodesU.fld (348 * 106616 + 256 * 6) j Pilot.Nd57.xGL67.val) < 2 ^ (324 * 106616 + 256 * 6) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g6
      rw [he]
      exact regLt C hl (i := 4) (by norm_num) hC (SplitRec.xo_cons ob0 4).symm
    · obtain ⟨Cc, hC, he⟩ := g7
      rw [he]
      exact regLt C hl (i := 5) (by norm_num) hC (SplitRec.xo_cons ob0 5).symm
  intro k hk2 hk7
  interval_cases k
  · refine rpG C hl (by norm_num) (by norm_num) g2 rfl (SplitRec.xo_cons ob0 0).symm ?_
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd57.xGrL2.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 1 0 rfl ((gx 1).trans Pilot.Nd57.xGrL3.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 2 0 rfl ((gx 2).trans Pilot.Nd57.xGrL45.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlC
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 2 1 rfl ((gx 2).trans Pilot.Nd57.xGrL45.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlC
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 3 0 rfl ((gx 3).trans Pilot.Nd57.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlD
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 3 1 rfl ((gx 3).trans Pilot.Nd57.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec1 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 1 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 6 27 1037643 863501 689359 515218 341075 166934 true false true
      (Pilot.Q57.wr 2)).getD i 0 < 2 ^ (324 * (Pilot.Nd57.pP.cs.getD i 0 + 106616)) := fun i hi => by
    have h := top57 C hl (j := 1) (L := 324) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob1] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecB.recR4 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xR1L2.property
    Pilot.Nd57.xR1L3.property Pilot.Nd57.xR1L45.property Pilot.Nd57.xR1L67.property Pilot.Nd57.kR1L2
    Pilot.Nd57.kR1L3 Pilot.Nd57.kR1L45 Pilot.Nd57.kR1L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob1 0).symm
      (hK 2 1 4 0 rfl ((gx 4).trans Pilot.Nd57.xR1L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob1 1).symm
      (hK 3 1 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob1 2).symm
      (hK 4 1 6 0 rfl ((gx 6).trans Pilot.Nd57.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob1 3).symm
      (hK 5 1 6 1 rfl ((gx 6).trans Pilot.Nd57.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob1 4).symm
      (hK 6 1 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob1 5).symm
      (hK 7 1 7 1 rfl (gx 7))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec23 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 2 ∧
      NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 3 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false,
        false, true, false, true, true, false, true, false, true, false, true, false, false, true, false⟩
      (Pilot.Q57.wr 3) (Pilot.Q57.wr 4))
    (B := fun i => 2 ^ (324 * (Pilot.Nd57.pP.cs.getD i 0 + 106616)))
    (fun i hi => by
      have h := top57 C hl (j := 2) (L := 324) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
    (fun i hi => by
      have h := top57 C hl (j := 3) (L := 324) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob3] at h
      exact h)
  obtain ⟨hV0, hV1⟩ := SplitRecB.lev2e twE3 Pilot.Nd57.xC2PF01.property Pilot.Nd57.xC2PF2.property
    Pilot.Nd57.xC2PG01Vr.property Pilot.Nd57.xC2PG2Vi.property Pilot.Nd57.kC2PF01 Pilot.Nd57.kC2PF2
    Pilot.Nd57.kC2PG01Vr Pilot.Nd57.kC2PG2Vi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c0, c1⟩ := SplitRecB.recC2x twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC2L2x.property Pilot.Nd57.kC2L2x
    hV0 hV1 (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c2, c3⟩ := SplitRecB2.recC3s twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC2L3m.property
    Pilot.Nd57.xC2L3mx.property Pilot.Nd57.xC2L3rs.property Pilot.Nd57.xC2L3is.property Pilot.Nd57.kC2L3m
    Pilot.Nd57.kC2L3mx Pilot.Nd57.kC2L3rs Pilot.Nd57.kC2L3is hV0 hV1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl htop
  obtain ⟨c4, c5, c6, c7, r4r, r4i, r5r, r5i⟩ := SplitRecB.recC45 twE3 (CS6 := Pilot.Nd57.pP.cs)
    Pilot.Nd57.xC2L4r.property Pilot.Nd57.xC2L4i.property Pilot.Nd57.xC2L5r.property Pilot.Nd57.xC2L5i.property
    Pilot.Nd57.kC2L4r Pilot.Nd57.kC2L4i Pilot.Nd57.kC2L5r Pilot.Nd57.kC2L5i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    rfl htop
  obtain ⟨c8, c9, c10, c11⟩ := SplitRecB2.recC67 twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC2L67.property
    Pilot.Nd57.kC2L67 hV0 hV1 r4r r4i r5r r5i (by norm_num) (by norm_num) (by norm_num) rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob2 0)
      (hK 2 2 8 0 rfl (gx 8)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob3 0)
      (hK 2 3 8 1 rfl (gx 8))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob2 1)
      (hK 3 2 9 0 rfl (gx 9)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob3 1)
      (hK 3 3 10 0 rfl (gx 10))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob2 2)
      (hK 4 2 11 0 rfl ((gx 11).trans Pilot.Nd57.xC2L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob3 2)
      (hK 4 3 12 0 rfl ((gx 12).trans Pilot.Nd57.xC2L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob2 3)
      (hK 5 2 13 0 rfl ((gx 13).trans Pilot.Nd57.xC2L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob3 3)
      (hK 5 3 14 0 rfl ((gx 14).trans Pilot.Nd57.xC2L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob2 4)
      (hK 6 2 15 0 rfl (gx 15)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob3 4)
      (hK 6 3 15 1 rfl (gx 15))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob2 5)
      (hK 7 2 15 2 rfl (gx 15)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob3 5)
      (hK 7 3 15 3 rfl (gx 15))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec45 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 4 ∧
      NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k 5 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 3 6 27 1037643 863501 689359 515218 341075 166934
      ⟨false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false,
        false, false, true, false, false, true, true, true, true, false, false, false, false, false, true⟩
      (Pilot.Q57.wr 5) (Pilot.Q57.wr 6))
    (B := fun i => 2 ^ (324 * (Pilot.Nd57.pP.cs.getD i 0 + 106616)))
    (fun i hi => by
      have h := top57 C hl (j := 4) (L := 324) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
    (fun i hi => by
      have h := top57 C hl (j := 5) (L := 324) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob5] at h
      exact h)
  obtain ⟨hV0, hV1⟩ := SplitRecB.lev2e twE3 Pilot.Nd57.xC3PF01.property Pilot.Nd57.xC3PF2.property
    Pilot.Nd57.xC3PG01Vr.property Pilot.Nd57.xC3PG2Vi.property Pilot.Nd57.kC3PF01 Pilot.Nd57.kC3PF2
    Pilot.Nd57.kC3PG01Vr Pilot.Nd57.kC3PG2Vi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c0, c1⟩ := SplitRecB.recC2x twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC3L2x.property Pilot.Nd57.kC3L2x
    hV0 hV1 (by norm_num) (by norm_num) (by norm_num) rfl htop
  obtain ⟨c2, c3⟩ := SplitRecB2.recC3s twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC3L3m.property
    Pilot.Nd57.xC3L3mx.property Pilot.Nd57.xC3L3rs.property Pilot.Nd57.xC3L3is.property Pilot.Nd57.kC3L3m
    Pilot.Nd57.kC3L3mx Pilot.Nd57.kC3L3rs Pilot.Nd57.kC3L3is hV0 hV1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl htop
  obtain ⟨c4, c5, c6, c7, r4r, r4i, r5r, r5i⟩ := SplitRecB.recC45 twE3 (CS6 := Pilot.Nd57.pP.cs)
    Pilot.Nd57.xC3L4r.property Pilot.Nd57.xC3L4i.property Pilot.Nd57.xC3L5r.property Pilot.Nd57.xC3L5i.property
    Pilot.Nd57.kC3L4r Pilot.Nd57.kC3L4i Pilot.Nd57.kC3L5r Pilot.Nd57.kC3L5i hV0 hV1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    rfl htop
  obtain ⟨c8, c9, c10, c11⟩ := SplitRecB2.recC67 twE3 (CS6 := Pilot.Nd57.pP.cs) Pilot.Nd57.xC3L67.property
    Pilot.Nd57.kC3L67 hV0 hV1 r4r r4i r5r r5i (by norm_num) (by norm_num) (by norm_num) rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob4 0)
      (hK 2 4 16 0 rfl (gx 16)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob5 0)
      (hK 2 5 16 1 rfl (gx 16))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob4 1)
      (hK 3 4 17 0 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob5 1)
      (hK 3 5 18 0 rfl (gx 18))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob4 2)
      (hK 4 4 19 0 rfl ((gx 19).trans Pilot.Nd57.xC3L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob5 2)
      (hK 4 5 20 0 rfl ((gx 20).trans Pilot.Nd57.xC3L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob4 3)
      (hK 5 4 21 0 rfl ((gx 21).trans Pilot.Nd57.xC3L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob5 3)
      (hK 5 5 22 0 rfl ((gx 22).trans Pilot.Nd57.xC3L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob4 4)
      (hK 6 4 23 0 rfl (gx 23)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob5 4)
      (hK 6 5 23 1 rfl (gx 23))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob4 5)
      (hK 7 4 23 2 rfl (gx 23)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob5 5)
      (hK 7 5 23 3 rfl (gx 23))⟩
theorem hrec57 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t57.J,
        NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj6 : j < 6 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact rec1 C hl k hk2 hk7
  · exact (rec23 C hl k hk2 hk7).1
  · exact (rec23 C hl k hk2 hk7).2
  · exact (rec45 C hl k hk2 hk7).1
  · exact (rec45 C hl k hk2 hk7).2
end CutSound.SplitRec57
end
end
section
namespace CutSound.LowQ57F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P Kc KA) : LowCert 57 :=
  Inst57G.lowCert57 C (SplitRec57.hrec57 C)
    ⟨SplitB57.hG57, SplitB57.pos2, SplitB57.ok34, SplitB57.okA34, SplitB57.ok56, SplitB57.okA56⟩
theorem lowCert : LowCert 57 := lowCert_of Inst57N.C57
end CutSound.LowQ57F
end
section
namespace CutSound.ChainBW
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW
theorem strictL_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) : Pilot.ChainB.strictL xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show Pilot.natStrict x (fun v => Pilot.ChainB.strictL xs (fun vs => k (v :: vs))) = k (x :: xs)
    simp only [natStrict_eq, ih]
def bmv (p l : ℕ) (s : Pilot.ChainB.Sch) (xs ys : List ℕ) : List ℕ :=
  s.os.map (Pilot.ChainB.lin p l
    (s.fs.map (fun f => (Pilot.ChainB.lin p l xs f * Pilot.ChainB.lin p l ys f) &&& l)))
theorem bmul_eval {α : Type} (p l : ℕ) (s : Pilot.ChainB.Sch) (xs ys : List ℕ) (k : List ℕ → α) :
    Pilot.ChainB.bmul p l s xs ys k = k (bmv p l s xs ys) := by
  simp only [Pilot.ChainB.bmul, strictL_eq, bmv]
theorem bsq_eval {α : Type} (p l : ℕ) (s : Pilot.ChainB.Sch) (xs : List ℕ) (k : List ℕ → α) :
    Pilot.ChainB.bsq p l s xs k = k (bmv p l s xs xs) := by
  simp only [Pilot.ChainB.bsq, natStrict_eq, strictL_eq, bmv]
def tz (t : ℕ × ℕ × Bool) : ℤ := bif t.2.2 then -((t.2.1 : ℕ) : ℤ) else ((t.2.1 : ℕ) : ℤ)
def fz (xs : List ℕ) (ts : List (ℕ × ℕ × Bool)) : ℤ := (ts.map (fun t => tz t * ((xs.getD t.1 0 : ℕ) : ℤ))).sum
def Fv (ts : List (ℕ × ℕ × Bool)) (a : ℕ → ℕ → ℤ) : ℕ → ℤ := fun L => (ts.map (fun t => tz t * a t.1 L)).sum
theorem lsum1_eq (L : List ℕ) : Pilot.ChainB.lsum1 L = L.sum := by
  induction L with
  | nil => simp [Pilot.ChainB.lsum1]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Pilot.ChainB.lsum1]
    | cons y ys =>
      show x + Pilot.ChainB.lsum1 (y :: ys) = (x :: y :: ys).sum
      rw [ih]
      simp only [List.sum_cons]
theorem kmul_eqB (x k : ℕ) : Pilot.ChainH.kmul x k = x * k := by
  unfold Pilot.ChainH.kmul
  by_cases hk : k = 1
  · rw [ite_eq_left hk, hk, Nat.mul_one]
  · rw [ite_eq_right hk]
theorem tval_mk (xs : List ℕ) (i c : ℕ) (n : Bool) : Pilot.ChainB.tval xs (i, c, n) = xs.getD i 0 * c :=
  kmul_eqB (xs.getD i 0) c
theorem fz_cons (xs : List ℕ) (i c : ℕ) (n : Bool) (ts : List (ℕ × ℕ × Bool)) :
    fz xs ((i, c, n) :: ts) = tz (i, c, n) * ((xs.getD i 0 : ℕ) : ℤ) + fz xs ts := by
  simp only [fz, List.map_cons, List.sum_cons]
theorem fz_split (xs : List ℕ) (ts : List (ℕ × ℕ × Bool)) :
    fz xs ts = ((((ts.filter (fun t => !t.2.2)).map (Pilot.ChainB.tval xs)).sum : ℕ) : ℤ) -
      ((((ts.filter (fun t => t.2.2)).map (Pilot.ChainB.tval xs)).sum : ℕ) : ℤ) := by
  induction ts with
  | nil => simp [fz]
  | cons t ts ih =>
    obtain ⟨i, c, n⟩ := t
    rw [fz_cons, ih]
    cases n
    · have e1 : ((i, c, false) :: ts).filter (fun t => !t.2.2) = (i, c, false) :: ts.filter (fun t => !t.2.2) :=
        rfl
      have e2 : ((i, c, false) :: ts).filter (fun t => t.2.2) = ts.filter (fun t => t.2.2) := rfl
      rw [e1, e2, List.map_cons, List.sum_cons, tval_mk, Nat.cast_add]
      simp only [tz, cond_false]
      push_cast
      ring
    · have e1 : ((i, c, true) :: ts).filter (fun t => !t.2.2) = ts.filter (fun t => !t.2.2) := rfl
      have e2 : ((i, c, true) :: ts).filter (fun t => t.2.2) = (i, c, true) :: ts.filter (fun t => t.2.2) := rfl
      rw [e1, e2, List.map_cons, List.sum_cons, tval_mk, Nat.cast_add]
      simp only [tz, cond_true]
      push_cast
      ring
theorem nopos_val (xs : List ℕ) (ts : List (ℕ × ℕ × Bool)) (hn : ts.filter (fun t => t.2.2) = []) :
    (((ts.map (Pilot.ChainB.tval xs)).sum : ℕ) : ℤ) = fz xs ts := by
  induction ts with
  | nil => simp [fz]
  | cons t ts ih =>
    obtain ⟨i, c, n⟩ := t
    cases n
    · have e2 : ((i, c, false) :: ts).filter (fun t => t.2.2) = ts.filter (fun t => t.2.2) := rfl
      rw [e2] at hn
      have ih' := ih hn
      rw [List.map_cons, List.sum_cons, fz_cons, Nat.cast_add, ih', tval_mk]
      simp only [tz, cond_false]
      push_cast
      ring
    · have e2 : ((i, c, true) :: ts).filter (fun t => t.2.2) = (i, c, true) :: ts.filter (fun t => t.2.2) := rfl
      rw [e2] at hn
      exact absurd hn (List.cons_ne_nil _ _)
theorem neg_le (xs : List ℕ) (ts : List (ℕ × ℕ × Bool)) (p : ℕ)
    (hneg : ∀ t ∈ ts, t.2.2 = true → xs.getD t.1 0 < p) :
    ((ts.filter (fun t => t.2.2)).map (Pilot.ChainB.tval xs)).sum ≤
      ((ts.filter (fun t => t.2.2)).map (fun t => t.2.1)).sum * p := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨i, c, n⟩ := t
    have ih' := ih (fun u hu ht => hneg u (List.mem_cons.mpr (Or.inr hu)) ht)
    cases n
    · have e : ((i, c, false) :: ts).filter (fun t => t.2.2) = ts.filter (fun t => t.2.2) := rfl
      rw [e]
      exact ih'
    · have e : ((i, c, true) :: ts).filter (fun t => t.2.2) = (i, c, true) :: ts.filter (fun t => t.2.2) := rfl
      have hx : xs.getD i 0 < p := hneg (i, c, true) (List.mem_cons.mpr (Or.inl rfl)) rfl
      have h1 : xs.getD i 0 * c ≤ c * p := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul (le_refl c) (le_of_lt hx)
      rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tval_mk, Nat.add_mul]
      exact Nat.add_le_add h1 ih'
theorem zl_of {w K p l : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) : l = zl w K := by
  rw [hl, hp, ← pw_eq]
  rfl
theorem mask_mod {w K p l : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) (V : ℕ) :
    ((V &&& l : ℕ) : ℤ) ≡ (V : ℤ) [ZMOD (2:ℤ)^(w*K)] := by
  have hm : ((2^(w*K) : ℕ) : ℤ) = (2:ℤ)^(w*K) := by push_cast; ring
  have h1 : ((Nat.mod V (2^(w*K)) : ℕ) : ℤ) = Int.emod (V : ℤ) (((2^(w*K) : ℕ)) : ℤ) :=
    Int.natCast_mod V (2^(w*K))
  rw [zl_of hp hl, and_zl, h1, hm]
  exact Int.mod_modEq _ _
theorem and_lt {w K p l : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) (V : ℕ) : V &&& l < p := by
  rw [zl_of hp hl, hp]
  exact zl_lt V w K
theorem rep_and {w K p l V : ℕ} {v : ℕ → ℤ} (hp : p = 2^(w*K)) (hl : l = p - 1) (hr : Rep w K V v) :
    Rep w K (V &&& l) v :=
  (mask_mod hp hl V).trans hr
theorem lin_neg_val (A C Bn p w K : ℕ) (hB : Bn ≤ C * p) (hp : p = 2^(w*K)) :
    (((A + C * p - Bn : ℕ)) : ℤ) ≡ (A : ℤ) - (Bn : ℤ) [ZMOD (2:ℤ)^(w*K)] := by
  have hle : Bn ≤ A + C * p := le_trans hB (Nat.le_add_left _ _)
  have hc : ((A + C * p - Bn : ℕ) : ℤ) = (A : ℤ) - (Bn : ℤ) + (C : ℤ) * (p : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hp' : ((p : ℕ) : ℤ) = (2:ℤ)^(w*K) := by
    rw [hp]
    push_cast
    ring
  rw [hc, hp']
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(C : ℤ), by ring⟩
theorem lin_mod {w K p l : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) (xs : List ℕ) (ts : List (ℕ × ℕ × Bool))
    (hneg : ∀ t ∈ ts, t.2.2 = true → xs.getD t.1 0 < p) :
    ((Pilot.ChainB.lin p l xs ts : ℕ) : ℤ) ≡ fz xs ts [ZMOD (2:ℤ)^(w*K)] := by
  unfold Pilot.ChainB.lin
  cases hs : Pilot.ChainB.single ts
  · simp only [cond_false]
    generalize hn : List.filter (fun t : ℕ × ℕ × Bool => t.2.2) ts = ns
    cases ns with
    | nil =>
      dsimp only
      unfold Int.ModEq
      rw [lsum1_eq, nopos_val xs ts hn]
    | cons n0 ns' =>
      dsimp only
      simp only [lsum1_eq]
      have hB : ((n0 :: ns').map (Pilot.ChainB.tval xs)).sum ≤ ((n0 :: ns').map (fun t => t.2.1)).sum * p := by
        rw [← hn]
        exact neg_le xs ts p hneg
      refine (mask_mod hp hl _).trans ?_
      rw [fz_split, hn]
      exact lin_neg_val _ _ _ p w K hB hp
  · simp only [cond_true]
    rcases ts with _ | ⟨⟨i, c, n⟩, _ | ⟨t2, ts⟩⟩
    · exact absurd hs (by decide)
    · have h1 : (c == 1 && !n) = true := hs
      simp at h1
      obtain ⟨rfl, rfl⟩ := h1
      have e : fz xs [(i, 1, false)] = ((xs.getD i 0 : ℕ) : ℤ) := by simp [fz, tz]
      show ((xs.getD i 0 : ℕ) : ℤ) ≡ fz xs [(i, 1, false)] [ZMOD (2:ℤ)^(w*K)]
      unfold Int.ModEq
      rw [e]
    · have e : Pilot.ChainB.single ((i, c, n) :: t2 :: ts) = false := rfl
      rw [e] at hs
      cases hs
theorem fz_rep {w K : ℕ} (xs : List ℕ) (a : ℕ → ℕ → ℤ) (ts : List (ℕ × ℕ × Bool))
    (hx : ∀ t ∈ ts, Rep w K (xs.getD t.1 0) (a t.1)) :
    fz xs ts ≡ gword ((2:ℤ)^w) K (Fv ts a) [ZMOD (2:ℤ)^(w*K)] := by
  induction ts with
  | nil =>
    have e : fz xs [] = gword ((2:ℤ)^w) K (Fv [] a) := by
      have e0 : Fv [] a = fun _ => (0:ℤ) := by
        funext L
        simp [Fv]
      have e1 : fz xs [] = 0 := by simp [fz]
      rw [e0, gword_zero, e1]
    unfold Int.ModEq
    rw [e]
  | cons t ts ih =>
    obtain ⟨i, c, n⟩ := t
    have ht : ((xs.getD i 0 : ℕ) : ℤ) ≡ gword ((2:ℤ)^w) K (a i) [ZMOD (2:ℤ)^(w*K)] :=
      hx (i, c, n) (List.mem_cons.mpr (Or.inl rfl))
    have hr := ih (fun u hu => hx u (List.mem_cons.mpr (Or.inr hu)))
    have e3 : Fv ((i, c, n) :: ts) a = fun L => tz (i, c, n) * a i L + Fv ts a L := by
      funext L
      simp only [Fv, List.map_cons, List.sum_cons]
    rw [fz_cons, e3, gword_add, ← gword_smul]
    exact (ht.mul_left _).add hr
theorem lin_rep {w K p l : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) (xs : List ℕ) (ts : List (ℕ × ℕ × Bool))
    (a : ℕ → ℕ → ℤ) (hx : ∀ t ∈ ts, Rep w K (xs.getD t.1 0) (a t.1))
    (hneg : ∀ t ∈ ts, t.2.2 = true → xs.getD t.1 0 < p) :
    Rep w K (Pilot.ChainB.lin p l xs ts) (Fv ts a) :=
  (lin_mod hp hl xs ts hneg).trans (fz_rep xs a ts hx)
theorem getD_map_lt {β γ : Type} (F : β → γ) (L : List β) (d : γ) (d' : β) (j : ℕ) (hj : j < L.length) :
    (L.map F).getD j d = F (L.getD j d') := by
  induction L generalizing j with
  | nil => exact absurd hj (by simp)
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by simp at hj; omega)
theorem getD_mem {β : Type} (L : List β) (d : β) (j : ℕ) (hj : j < L.length) : L.getD j d ∈ L := by
  induction L generalizing j with
  | nil => exact absurd hj (by simp)
  | cons x xs ih =>
    cases j with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ j => exact List.mem_cons.mpr (Or.inr (ih j (by simp at hj; omega)))
theorem getD_zipWith_lt (F : ℕ → ℕ → ℕ) (A B : List ℕ) (j : ℕ) (hA : j < A.length) (hB : j < B.length) :
    (List.zipWith F A B).getD j 0 = F (A.getD j 0) (B.getD j 0) := by
  induction A generalizing B j with
  | nil => exact absurd hA (by simp)
  | cons x xs ih =>
    cases B with
    | nil => exact absurd hB (by simp)
    | cons y ys =>
      cases j with
      | zero => rfl
      | succ j => exact ih ys j (by simp at hA; omega) (by simp at hB; omega)
def RepL (w K : ℕ) (xs : List ℕ) (a : ℕ → ℕ → ℤ) : Prop := ∀ i < xs.length, Rep w K (xs.getD i 0) (a i)
structure SchOK (s : Pilot.ChainB.Sch) (r : ℕ) : Prop where
  fi : ∀ f ∈ s.fs, ∀ t ∈ f, t.1 < r
  fp : ∀ f ∈ s.fs, ∀ t ∈ f, t.2.2 = false
  oi : ∀ g ∈ s.os, ∀ t ∈ g, t.1 < s.fs.length
  ol : s.os.length = r
def bm (s : Pilot.ChainB.Sch) (a b : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun c =>
  Fv (s.os.getD c []) (fun j => cv (Fv (s.fs.getD j []) a) (Fv (s.fs.getD j []) b))
theorem bmv_len {p l r : ℕ} {s : Pilot.ChainB.Sch} (hs : SchOK s r) (xs ys : List ℕ) :
    (bmv p l s xs ys).length = r := by
  simp only [bmv, List.length_map]
  exact hs.ol
theorem bmv_rep {w K p l r : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) {s : Pilot.ChainB.Sch} (hs : SchOK s r)
    {xs ys : List ℕ} {a b : ℕ → ℕ → ℤ} (hx : RepL w K xs a) (lx : r ≤ xs.length) (hy : RepL w K ys b)
    (ly : r ≤ ys.length) : RepL w K (bmv p l s xs ys) (bm s a b) := by
  have hP : ∀ j < s.fs.length,
      Rep w K ((s.fs.map (fun f => (Pilot.ChainB.lin p l xs f * Pilot.ChainB.lin p l ys f) &&& l)).getD j 0)
        (cv (Fv (s.fs.getD j []) a) (Fv (s.fs.getD j []) b)) ∧
      (s.fs.map (fun f => (Pilot.ChainB.lin p l xs f * Pilot.ChainB.lin p l ys f) &&& l)).getD j 0 < p := by
    intro j hj
    rw [getD_map_lt _ s.fs 0 [] j hj]
    have hf := hs.fi _ (getD_mem s.fs [] j hj)
    have hq := hs.fp _ (getD_mem s.fs [] j hj)
    have r1 := lin_rep hp hl xs (s.fs.getD j []) a (fun t ht => hx t.1 (by have := hf t ht; omega))
      (fun t ht hn => by simp [hq t ht] at hn)
    have r2 := lin_rep hp hl ys (s.fs.getD j []) b (fun t ht => hy t.1 (by have := hf t ht; omega))
      (fun t ht hn => by simp [hq t ht] at hn)
    exact ⟨rep_and hp hl (rep_mul r1 r2), and_lt hp hl _⟩
  intro c hc
  have hc' : c < s.os.length := by
    have e := bmv_len (p := p) (l := l) hs xs ys
    rw [hs.ol]
    omega
  have hg := hs.oi _ (getD_mem s.os [] c hc')
  show Rep w K ((s.os.map (Pilot.ChainB.lin p l
    (s.fs.map (fun f => (Pilot.ChainB.lin p l xs f * Pilot.ChainB.lin p l ys f) &&& l)))).getD c 0) (bm s a b c)
  rw [getD_map_lt _ s.os 0 [] c hc']
  exact lin_rep hp hl _ (s.os.getD c []) (fun j => cv (Fv (s.fs.getD j []) a) (Fv (s.fs.getD j []) b))
    (fun t ht => (hP t.1 (hg t ht)).1) (fun t ht _ => (hP t.1 (hg t ht)).2)
theorem repL_mono {w K K' : ℕ} (hK : K' ≤ K) {xs : List ℕ} {a : ℕ → ℕ → ℤ} (hx : RepL w K xs a) :
    RepL w K' xs a :=
  fun i hi => rep_mono hK (hx i hi)
theorem mask_repL {w K K' p l : ℕ} (hp : p = 2^(w*K')) (hl : l = p - 1) (hK : K' ≤ K) {xs : List ℕ}
    {a : ℕ → ℕ → ℤ} (hx : RepL w K xs a) : RepL w K' (xs.map (fun x => x &&& l)) a := by
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  rw [getD_map_lt _ xs 0 0 i hi']
  exact rep_and hp hl (rep_mono hK (hx i hi'))
def lsB (a : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun i => lsZ (a i)
theorem shl_repL {w K : ℕ} {xs : List ℕ} {a : ℕ → ℕ → ℤ} (hx : RepL w K xs a) :
    RepL w K (xs.map (fun x => x <<< w)) (lsB a) := by
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  rw [getD_map_lt _ xs 0 0 i hi']
  exact rep_shl (hx i hi')
theorem zip_rep {w K p l r : ℕ} (hp : p = 2^(w*K)) (hl : l = p - 1) {A B : List ℕ} {a b : ℕ → ℕ → ℤ}
    (hA : RepL w K A a) (lA : A.length = r) (hB : RepL w K B b) (lB : B.length = r) :
    RepL w K (List.zipWith (fun x y => (x + (y <<< w)) &&& l) A B) (fun i L => a i L + lsZ (b i) L) := by
  intro i hi
  have hz : (List.zipWith (fun x y => (x + (y <<< w)) &&& l) A B).length = r := by
    simp [List.length_zipWith, lA, lB]
  rw [getD_zipWith_lt _ A B i (by omega) (by omega)]
  exact rep_and hp hl (rep_add (hA i (by omega)) (rep_shl (hB i (by omega))))
structure BIn where
  u0 : ℕ → ℕ → ℤ
  uw : ℕ → ℕ → ℤ
  ur : ℕ → ℕ → ℤ
  ua : ℕ → ℕ → ℤ
  um : ℕ → ℕ → ℤ
def B2 (s : Pilot.ChainB.Sch) (I : BIn) : ℕ → ℕ → ℤ := fun i L => bm s I.u0 I.uw i L + lsZ (bm s I.ur I.ur i) L
def L3 (s : Pilot.ChainB.Sch) (X am : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bm s X am
def L4 (s : Pilot.ChainB.Sch) (X : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bm s X X
def L5 (s : Pilot.ChainB.Sch) (X ua : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bm s (L4 s X) (lsB ua)
def L6 (s : Pilot.ChainB.Sch) (X : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bm s (L4 s X) X
def L7 (s : Pilot.ChainB.Sch) (X ua : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := bm s (L5 s X ua) X
theorem chainB2_spec {α : Type} (w m2 r : ℕ) (s : Pilot.ChainB.Sch) (hs : SchOK s r) (P0 W R1 : List ℕ)
    (I : BIn) (k : List ℕ → α)
    (h0 : RepL w m2 P0 I.u0) (l0 : r ≤ P0.length) (hw : RepL w m2 W I.uw) (lw : r ≤ W.length)
    (hr : RepL w m2 R1 I.ur) (lr : r ≤ R1.length) :
    ∃ c2 : List ℕ, Pilot.ChainB.chainB2 w m2 s P0 W R1 k = k c2 ∧ c2.length = r ∧ RepL w m2 c2 (B2 s I) := by
  have hp2 : 1 <<< (m2 * w) = 2^(w*m2) := pw_eq w m2
  have ra := bmv_rep hp2 rfl hs h0 l0 hw lw
  have rb := bmv_rep hp2 rfl hs hr lr hr lr
  simp only [Pilot.ChainB.chainB2, natStrict_eq, bmul_eval, bsq_eval, strictL_eq]
  refine ⟨_, rfl, ?_, zip_rep hp2 rfl ra (bmv_len hs _ _) rb (bmv_len hs _ _)⟩
  simp only [List.length_zipWith, bmv_len hs, min_self]
theorem chainB3_spec {α : Type} (w m2 m3 r : ℕ) (s : Pilot.ChainB.Sch) (hs : SchOK s r) (o3 : m3 ≤ m2)
    (c2 Am : List ℕ) (X am : ℕ → ℕ → ℤ) (k : List ℕ → α)
    (h2 : RepL w m2 c2 X) (l2 : r ≤ c2.length) (hm : RepL w m2 Am am) (lm : r ≤ Am.length) :
    ∃ c3 : List ℕ, Pilot.ChainB.chainB3 w m3 s c2 Am k = k c3 ∧ c3.length = r ∧ RepL w m3 c3 (L3 s X am) := by
  have hp3 : 1 <<< (m3 * w) = 2^(w*m3) := pw_eq w m3
  have d3 := mask_repL hp3 rfl o3 h2
  have ld3 : r ≤ (c2.map (fun x => x &&& ((1 <<< (m3 * w)) - 1))).length := by
    simp only [List.length_map]
    exact l2
  have c3 := bmv_rep hp3 rfl hs d3 ld3 (repL_mono o3 hm) lm
  simp only [Pilot.ChainB.chainB3, natStrict_eq, bmul_eval, strictL_eq]
  exact ⟨_, rfl, bmv_len hs _ _, c3⟩
theorem chainB47_spec {α : Type} (w m2 m4 m5 m6 m7 r : ℕ) (s : Pilot.ChainB.Sch) (hs : SchOK s r)
    (o4 : m4 ≤ m2) (o5 : m5 ≤ m4) (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5)
    (c2 A : List ℕ) (X ua : ℕ → ℕ → ℤ) (k : List ℕ → List ℕ → List ℕ → List ℕ → α)
    (h2 : RepL w m2 c2 X) (l2 : r ≤ c2.length) (ha : RepL w m2 A ua) (la : r ≤ A.length) :
    ∃ c4 c5 c6 c7 : List ℕ, Pilot.ChainB.chainB47 w m4 m5 m6 m7 s c2 A k = k c4 c5 c6 c7 ∧
      c4.length = r ∧ RepL w m4 c4 (L4 s X) ∧ c5.length = r ∧ RepL w m5 c5 (L5 s X ua) ∧
      c6.length = r ∧ RepL w m6 c6 (L6 s X) ∧ c7.length = r ∧ RepL w m7 c7 (L7 s X ua) := by
  have hp4 : 1 <<< (m4 * w) = 2^(w*m4) := pw_eq w m4
  have hp5 : 1 <<< (m5 * w) = 2^(w*m5) := pw_eq w m5
  have hp6 : 1 <<< (m6 * w) = 2^(w*m6) := pw_eq w m6
  have hp7 : 1 <<< (m7 * w) = 2^(w*m7) := pw_eq w m7
  have d4 := mask_repL hp4 rfl o4 h2
  have ld4 : r ≤ (c2.map (fun x => x &&& ((1 <<< (m4 * w)) - 1))).length := by
    simp only [List.length_map]
    exact l2
  have c4 := bmv_rep hp4 rfl hs d4 ld4 d4 ld4
  have As := shl_repL (repL_mono (o5.trans o4) ha)
  have lAs : r ≤ (A.map (fun x => x <<< w)).length := by
    simp only [List.length_map]
    exact la
  have c5 := bmv_rep hp5 rfl hs (repL_mono o5 c4) (le_of_eq (bmv_len hs _ _).symm) As lAs
  have e4 := mask_repL hp6 rfl o6 c4
  have e2 := mask_repL hp6 rfl o6 d4
  have le4 : r ≤ ((bmv (1 <<< (m4 * w)) ((1 <<< (m4 * w)) - 1) s
      (c2.map (fun x => x &&& ((1 <<< (m4 * w)) - 1))) (c2.map (fun x => x &&& ((1 <<< (m4 * w)) - 1)))).map
      (fun x => x &&& ((1 <<< (m6 * w)) - 1))).length := by
    simp only [List.length_map, bmv_len hs, le_refl]
  have le2 : r ≤ ((c2.map (fun x => x &&& ((1 <<< (m4 * w)) - 1))).map
      (fun x => x &&& ((1 <<< (m6 * w)) - 1))).length := by
    simp only [List.length_map]
    exact l2
  have c6 := bmv_rep hp6 rfl hs e4 le4 e2 le2
  have f5 := mask_repL hp7 rfl o75 c5
  have f2 := mask_repL hp7 rfl (o7.trans o6) d4
  have lf2 : r ≤ ((c2.map (fun x => x &&& ((1 <<< (m4 * w)) - 1))).map
      (fun x => x &&& ((1 <<< (m7 * w)) - 1))).length := by
    simp only [List.length_map]
    exact l2
  have c7 := bmv_rep hp7 rfl hs f5 (by simp only [List.length_map, bmv_len hs, le_refl]) f2 lf2
  simp only [Pilot.ChainB.chainB47, natStrict_eq, bmul_eval, bsq_eval, strictL_eq]
  exact ⟨_, _, _, _, rfl, bmv_len hs _ _, c4, bmv_len hs _ _, c5, bmv_len hs _ _, c6, bmv_len hs _ _, c7⟩
theorem chainB_spec {α : Type} (w m2 m3 m4 m5 m6 m7 r : ℕ) (s : Pilot.ChainB.Sch) (hs : SchOK s r)
    (hm : ULen m2 m3 m4 m5 m6 m7) (P0 W R1 A Am : List ℕ) (I : BIn) (k : List ℕ → α)
    (h0 : RepL w m2 P0 I.u0) (l0 : r ≤ P0.length) (hw : RepL w m2 W I.uw) (lw : r ≤ W.length)
    (hr : RepL w m2 R1 I.ur) (lr : r ≤ R1.length) (ha : RepL w m2 A I.ua) (la : r ≤ A.length)
    (hmm : RepL w m2 Am I.um) (lm : r ≤ Am.length) :
    ∃ c2 c3 c4 c5 c6 c7 : List ℕ,
      Pilot.ChainB.chainB w m2 m3 m4 m5 m6 m7 s P0 W R1 A Am k = k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) ∧
      c2.length = r ∧ RepL w m2 c2 (B2 s I) ∧ c3.length = r ∧ RepL w m3 c3 (L3 s (B2 s I) I.um) ∧
      c4.length = r ∧ RepL w m4 c4 (L4 s (B2 s I)) ∧ c5.length = r ∧ RepL w m5 c5 (L5 s (B2 s I) I.ua) ∧
      c6.length = r ∧ RepL w m6 c6 (L6 s (B2 s I)) ∧ c7.length = r ∧ RepL w m7 c7 (L7 s (B2 s I) I.ua) := by
  obtain ⟨c2, e2, l2, r2⟩ := chainB2_spec (α := α) w m2 r s hs P0 W R1 I
    (fun c2 => Pilot.ChainB.chainB3 w m3 s c2 Am fun c3 =>
      Pilot.ChainB.chainB47 w m4 m5 m6 m7 s c2 A fun c4 c5 c6 c7 => k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7))
    h0 l0 hw lw hr lr
  obtain ⟨c3, e3, l3, r3⟩ := chainB3_spec (α := α) w m2 m3 r s hs hm.o3 c2 Am (B2 s I) I.um
    (fun c3 => Pilot.ChainB.chainB47 w m4 m5 m6 m7 s c2 A fun c4 c5 c6 c7 => k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7))
    r2 (by omega) hmm lm
  obtain ⟨c4, c5, c6, c7, e47, l4, r4, l5, r5, l6, r6, l7, r7⟩ := chainB47_spec (α := α) w m2 m4 m5 m6 m7 r s hs
    hm.o4 hm.o5 hm.o6 hm.o7 hm.o75 c2 A (B2 s I) I.ua (fun c4 c5 c6 c7 => k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7))
    r2 (by omega) ha la
  refine ⟨c2, c3, c4, c5, c6, c7, ?_, l2, r2, l3, r3, l4, r4, l5, r5, l6, r6, l7, r7⟩
  show Pilot.ChainB.chainB2 w m2 s P0 W R1 (fun c2 => Pilot.ChainB.chainB3 w m3 s c2 Am fun c3 =>
      Pilot.ChainB.chainB47 w m4 m5 m6 m7 s c2 A fun c4 c5 c6 c7 => k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)) = _
  rw [e2]
  show Pilot.ChainB.chainB3 w m3 s c2 Am (fun c3 =>
      Pilot.ChainB.chainB47 w m4 m5 m6 m7 s c2 A fun c4 c5 c6 c7 => k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)) = _
  rw [e3]
  exact e47
def coef (f : List (ℕ × ℕ × Bool)) (i : ℕ) : ℤ := (f.map (fun t => if t.1 = i then tz t else 0)).sum
theorem Fv_coef {r : ℕ} (f : List (ℕ × ℕ × Bool)) (a : ℕ → ℕ → ℤ) (hf : ∀ t ∈ f, t.1 < r) (L : ℕ) :
    Fv f a L = ∑ i ∈ range r, coef f i * a i L := by
  induction f with
  | nil => simp [Fv, coef]
  | cons t f ih =>
    have ht : t.1 < r := hf t (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun u hu => hf u (List.mem_cons.mpr (Or.inr hu)))
    have e1 : Fv (t :: f) a L = tz t * a t.1 L + Fv f a L := by
      simp only [Fv, List.map_cons, List.sum_cons]
    have e2 : ∀ i, coef (t :: f) i = (if t.1 = i then tz t else 0) + coef f i := by
      intro i
      simp only [coef, List.map_cons, List.sum_cons]
    have e3 : ∑ i ∈ range r, (if t.1 = i then tz t else 0) * a i L = tz t * a t.1 L := by
      rw [Finset.sum_eq_single t.1]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hn
        exact absurd (Finset.mem_range.mpr ht) hn
    rw [e1, ih']
    simp only [e2, add_mul, Finset.sum_add_distrib, e3]
theorem cv_sum (r : ℕ) (α β : ℕ → ℤ) (a b : ℕ → ℕ → ℤ) (L : ℕ) :
    cv (fun L => ∑ i ∈ range r, α i * a i L) (fun L => ∑ i ∈ range r, β i * b i L) L =
      ∑ i ∈ range r, ∑ i2 ∈ range r, α i * β i2 * cv (a i) (b i2) L := by
  simp only [cv]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i2 _
  apply Finset.sum_congr rfl
  intro q _
  ring
def SchId (s : Pilot.ChainB.Sch) (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ i < r, ∀ i2 < r, ∀ c < r,
    ∑ j ∈ range s.fs.length, coef (s.os.getD c []) j * (coef (s.fs.getD j []) i * coef (s.fs.getD j []) i2) =
      T i i2 c
theorem bm_struct {r : ℕ} {s : Pilot.ChainB.Sch} (hs : SchOK s r) {T : ℕ → ℕ → ℕ → ℤ} (hT : SchId s r T)
    (a b : ℕ → ℕ → ℤ) (c : ℕ) (hc : c < r) (L : ℕ) :
    bm s a b c L = ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * cv (a i) (b i2) L := by
  have hc' : c < s.os.length := by rw [hs.ol]; exact hc
  have hg : ∀ t ∈ s.os.getD c [], t.1 < s.fs.length := hs.oi _ (getD_mem s.os [] c hc')
  have e1 : bm s a b c L = ∑ j ∈ range s.fs.length, coef (s.os.getD c []) j *
      cv (Fv (s.fs.getD j []) a) (Fv (s.fs.getD j []) b) L := Fv_coef _ _ hg L
  rw [e1]
  have e2 : ∀ j ∈ range s.fs.length, coef (s.os.getD c []) j * cv (Fv (s.fs.getD j []) a) (Fv (s.fs.getD j []) b) L =
      ∑ i ∈ range r, ∑ i2 ∈ range r,
        coef (s.os.getD c []) j * (coef (s.fs.getD j []) i * coef (s.fs.getD j []) i2) * cv (a i) (b i2) L := by
    intro j hj
    have hf : ∀ t ∈ s.fs.getD j [], t.1 < r := hs.fi _ (getD_mem s.fs [] j (Finset.mem_range.mp hj))
    have ea : Fv (s.fs.getD j []) a = fun L => ∑ i ∈ range r, coef (s.fs.getD j []) i * a i L :=
      funext (Fv_coef _ a hf)
    have eb : Fv (s.fs.getD j []) b = fun L => ∑ i ∈ range r, coef (s.fs.getD j []) i * b i L :=
      funext (Fv_coef _ b hf)
    rw [ea, eb, cv_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i2 _
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i2 hi2
  rw [← Finset.sum_mul, hT i (Finset.mem_range.mp hi) i2 (Finset.mem_range.mp hi2) c hc]
end CutSound.ChainBW
end
section
noncomputable section
namespace CutSound.UBox
open Finset CutSound.Word
theorem withChk_true (E x : ℕ) : Pilot.CheckP.withChk E true x = x := rfl
theorem ok_box {E v x : ℕ} {ok : Bool} (hT : Pilot.CheckP.ckTop E v = true)
    (hv : v = Pilot.CheckP.withChk E ok x) : ok = true ∧ v = x := by
  have hok : ok = true := by
    unfold Pilot.CheckP.ckTop at hT
    simp only [beq_iff_eq] at hT
    cases ok with
    | true => rfl
    | false =>
      exfalso
      have e : v = x + 2^E := by
        rw [hv]
        show (bif false then x else x + (1 <<< E)) = x + 2^E
        rw [cond_false, Nat.one_shiftLeft]
      rw [Nat.shiftRight_eq_div_pow, e] at hT
      have h3 : 0 < (x + 2^E) / 2^E := Nat.div_pos (Nat.le_add_left _ _) (Nat.two_pow_pos _)
      rw [hT] at h3
      exact Nat.lt_irrefl 0 h3
  refine ⟨hok, ?_⟩
  subst hok
  exact hv.trans (withChk_true E x)
theorem getD_app_left : ∀ (l l' : List ℕ) (n : ℕ), n < l.length → (l ++ l').getD n 0 = l.getD n 0
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp only [List.cons_append, List.getD_cons_zero]
  | _ :: l, l', n + 1, h => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_app_left l l' n (by simp only [List.length_cons] at h; omega)
theorem getD_app_right : ∀ (l l' : List ℕ) (n : ℕ), (l ++ l').getD (l.length + n) 0 = l'.getD n 0
  | [], l', n => by simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: l, l', n => by
    simp only [List.cons_append, List.length_cons]
    rw [show l.length + 1 + n = (l.length + n) + 1 by omega, List.getD_cons_succ]
    exact getD_app_right l l' n
theorem getD_six {r : ℕ} {c2 c3 c4 c5 c6 c7 : List ℕ} (l2 : c2.length = r) (l3 : c3.length = r)
    (l4 : c4.length = r) (l5 : c5.length = r) (l6 : c6.length = r) (l7 : c7.length = r) {i c : ℕ} (hi : i < 6)
    (hc : c < r) :
    (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7).getD (r * i + c) 0 = ([c2, c3, c4, c5, c6, c7].getD i []).getD c 0 := by
  simp only [List.append_assoc]
  interval_cases i
  · rw [show r * 0 + c = c by omega]
    exact getD_app_left c2 _ c (by omega)
  · rw [show r * 1 + c = c2.length + c by omega, getD_app_right]
    exact getD_app_left c3 _ c (by omega)
  · rw [show r * 2 + c = c2.length + (c3.length + c) by omega, getD_app_right, getD_app_right]
    exact getD_app_left c4 _ c (by omega)
  · rw [show r * 3 + c = c2.length + (c3.length + (c4.length + c)) by omega, getD_app_right, getD_app_right,
      getD_app_right]
    exact getD_app_left c5 _ c (by omega)
  · rw [show r * 4 + c = c2.length + (c3.length + (c4.length + (c5.length + c))) by omega, getD_app_right,
      getD_app_right, getD_app_right, getD_app_right]
    exact getD_app_left c6 _ c (by omega)
  · rw [show r * 5 + c = c2.length + (c3.length + (c4.length + (c5.length + (c6.length + c)))) by omega,
      getD_app_right, getD_app_right, getD_app_right, getD_app_right]
    exact getD_app_right c6 c7 c
def tL (TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) : List ℕ :=
  let ws := ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am
  [ws.t2, ws.t3, ws.t4, ws.t5, ws.t6, ws.t7]
def dL (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) : List ℕ :=
  let ws := ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am
  let th := ChainT.thiW TW B m2
  [ChainT.tchk TW th P0, ChainT.tchk TW th W, ChainT.tchk TW th R1, ChainT.tchk TW th A, ChainT.tchk TW th Am,
   ChainT.tchk TW th ws.t2, ChainT.tchk TW th ws.t3, ChainT.tchk TW th ws.t4, ChainT.tchk TW th ws.t5,
   ChainT.tchk TW th ws.t6, ChainT.tchk TW th ws.t7]
def zL (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) : List ℕ :=
  let Z := ChainUW.zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am
  [Z.t2, Z.t3, Z.t4, Z.t5, Z.t6, Z.t7]
def eL (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) : List ℕ :=
  let E := ChainUW.ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami
  [E.c2r, E.c2i, E.c3r, E.c3i, E.c4r, E.c4i, E.c5r, E.c5i, E.c6r, E.c6i, E.c7r, E.c7i]
theorem tL_length (TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) :
    (tL TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).length = 6 := rfl
theorem zL_length (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) :
    (zL w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).length = 6 := rfl
theorem eL_length (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) :
    (eL w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).length = 12 := rfl
theorem chainT_cps {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      k (tL TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am) (dL TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am) := by
  rw [EngineLink.chainT_eq, ChainT.chainT_eval]
  rfl
theorem boxT {v E TW B nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs : List ℕ}
    (hv : v = Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun Ts D =>
      Pilot.CheckP.withChk E (D.all (fun d => d == 0)) (Pilot.NodesU.extT TW nW cs Ts))
    (hk : Pilot.CheckP.ckTop E v = true) :
    (dL TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am).all (fun d => d == 0) = true ∧
      v = Pilot.NodesU.extT TW nW cs (tL TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am) :=
  ok_box hk (hv.trans (chainT_cps TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am _))
theorem boxZ {v E w nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs ms : List ℕ}
    (hv : v = Pilot.ChainU.chainZ w m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) :
    v = Pilot.NodesU.extC w nW cs ms (zL w m2 m3 m4 m5 m6 m7 P0 W R1 A Am) :=
  (ok_box hk (hv.trans (ChainUW.chainZ_eval w m2 m3 m4 m5 m6 m7 P0 W R1 A Am _))).2
theorem boxE {v E w nW m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ} {cs ms : List ℕ}
    (hv : v = Pilot.ChainU.chainE w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) :
    v = Pilot.NodesU.extC w nW cs ms (eL w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami) :=
  (ok_box hk (hv.trans (ChainUW.chainE_eval w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami _))).2
theorem dL_zero {TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ}
    (h : (dL TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am).all (fun d => d == 0) = true) :
    ChainT.tchk TW (ChainT.thiW TW B m2) P0 = 0 ∧ ChainT.tchk TW (ChainT.thiW TW B m2) W = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) R1 = 0 ∧ ChainT.tchk TW (ChainT.thiW TW B m2) A = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) Am = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t2 = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t3 = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t4 = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t5 = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t6 = 0 ∧
    ChainT.tchk TW (ChainT.thiW TW B m2) (ChainT.words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t7 = 0 := by
  unfold dL at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h
theorem fldT {v TW nW : ℕ} {cs Ts : List ℕ} (hv : v = Pilot.NodesU.extT TW nW cs Ts) (hTW : 0 < TW)
    (h128 : TW ≤ 128) {i : ℕ} (h1 : i < cs.length) (h2 : i < Ts.length) :
    Pilot.NodesU.fld (TW * nW + 256) i v = Pilot.NodesU.recT TW nW (cs.getD i 0) (Ts.getD i 0) := by
  rw [hv]
  exact PagesU3.extT_fld hTW h128 h1 h2
theorem fldC {v w nW : ℕ} {cs ms Vs : List ℕ} (hv : v = Pilot.NodesU.extC w nW cs ms Vs) (hw : 0 < w)
    (h42 : 3 * w ≤ 128) {e : ℕ} (h1 : e < cs.length) (h2 : e < ms.length) (h3 : e < Vs.length) {V : ℕ}
    (hV : Vs.getD e 0 = V) :
    Pilot.NodesU.fld (w * nW + 768) e v = Pilot.NodesU.recC w nW (cs.getD e 0) (ms.getD e 0) V := by
  rw [hv, PagesU3.extC_fld hw h42 h1 h2 h3]
  exact congrArg (Pilot.NodesU.recC w nW (cs.getD e 0) (ms.getD e 0)) hV
def tp (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (a b : ℕ → ℕ → ℤ) (c L : ℕ) : ℤ :=
  ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * ChainUW.cv (a i) (b i2) L
def lv2 (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (I : ChainBW.BIn) (c L : ℕ) : ℤ :=
  tp r T I.u0 I.uw c L + ChainUW.lsZ (tp r T I.ur I.ur c) L
def lv4 (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (I : ChainBW.BIn) : ℕ → ℕ → ℤ := tp r T (lv2 r T I) (lv2 r T I)
def lv5 (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (I : ChainBW.BIn) : ℕ → ℕ → ℤ := tp r T (lv4 r T I) (ChainBW.lsB I.ua)
def lev (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (I : ChainBW.BIn) : ℕ → ℕ → ℕ → ℤ
  | 2 => lv2 r T I
  | 3 => tp r T (lv2 r T I) I.um
  | 4 => lv4 r T I
  | 5 => lv5 r T I
  | 6 => tp r T (lv4 r T I) (lv2 r T I)
  | _ => tp r T (lv5 r T I) (lv2 r T I)
def t1 (_ _ _ : ℕ) : ℤ := 1
def tE (i i2 c : ℕ) : ℤ :=
  if c = 0 then (if i = 0 ∧ i2 = 0 then 1 else if i = 1 ∧ i2 = 1 then -1 else 0)
  else if c = 1 then (if i = 1 ∧ i2 = 1 then -1 else if i + i2 = 1 then 1 else 0) else 0
def zI (I : ChainUW.ZIn) : ChainBW.BIn :=
  ⟨fun _ => I.v0, fun _ => I.vw, fun _ => I.vr, fun _ => I.va, fun _ => I.vm⟩
def eI (I : ChainUW.EIn) : ChainBW.BIn :=
  ⟨fun c => if c = 0 then I.u0r else I.u0i, fun c => if c = 0 then I.uwr else I.uwi,
   fun c => if c = 0 then I.urr else I.uri, fun c => if c = 0 then I.uar else I.uai,
   fun c => if c = 0 then I.umr else I.umi⟩
theorem cv_lsZ (a b : ℕ → ℤ) (L : ℕ) : ChainUW.cv a (ChainUW.lsZ b) L = ChainUW.lsZ (ChainUW.cv a b) L := by
  cases L with
  | zero => simp [ChainUW.cv, ChainUW.lsZ]
  | succ L' => simp [ChainUW.cv, ChainUW.lsZ, Finset.Nat.sum_antidiagonal_succ']
theorem cv_lsZf (a b : ℕ → ℤ) : ChainUW.cv a (ChainUW.lsZ b) = ChainUW.lsZ (ChainUW.cv a b) :=
  funext (cv_lsZ a b)
theorem tp1 (a b : ℕ → ℕ → ℤ) (c : ℕ) : tp 1 t1 a b c = ChainUW.cv (a 0) (b 0) := by
  funext L
  show ∑ i ∈ range 1, ∑ i2 ∈ range 1, t1 i i2 c * ChainUW.cv (a i) (b i2) L = ChainUW.cv (a 0) (b 0) L
  rw [Finset.sum_range_one, Finset.sum_range_one]
  exact one_mul _
theorem sum2 (f : ℕ → ℤ) : ∑ i ∈ range 2, f i = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  try rfl
theorem tpE0 (a b : ℕ → ℕ → ℤ) : tp 2 tE a b 0 = ChainUW.emR (a 0) (a 1) (b 0) (b 1) := by
  funext L
  show ∑ i ∈ range 2, ∑ i2 ∈ range 2, tE i i2 0 * ChainUW.cv (a i) (b i2) L =
    ChainUW.cv (a 0) (b 0) L - ChainUW.cv (a 1) (b 1) L
  rw [sum2, sum2, sum2]
  rw [show tE 0 0 0 = 1 by decide, show tE 0 1 0 = 0 by decide, show tE 1 0 0 = 0 by decide,
    show tE 1 1 0 = -1 by decide]
  ring
theorem tpE1 (a b : ℕ → ℕ → ℤ) : tp 2 tE a b 1 = ChainUW.emI (a 0) (a 1) (b 0) (b 1) := by
  funext L
  show ∑ i ∈ range 2, ∑ i2 ∈ range 2, tE i i2 1 * ChainUW.cv (a i) (b i2) L =
    ChainUW.cv (a 0) (b 1) L + ChainUW.cv (a 1) (b 0) L - ChainUW.cv (a 1) (b 1) L
  rw [sum2, sum2, sum2]
  rw [show tE 0 0 1 = 0 by decide, show tE 0 1 1 = 1 by decide, show tE 1 0 1 = 1 by decide,
    show tE 1 1 1 = -1 by decide]
  ring
theorem zlev (I : ChainUW.ZIn) :
    ChainUW.Z2 I = lev 1 t1 (zI I) 2 0 ∧ ChainUW.Z3 I = lev 1 t1 (zI I) 3 0 ∧
    ChainUW.Z4 I = lev 1 t1 (zI I) 4 0 ∧ ChainUW.Z5 I = lev 1 t1 (zI I) 5 0 ∧
    ChainUW.Z6 I = lev 1 t1 (zI I) 6 0 ∧ ChainUW.Z7 I = lev 1 t1 (zI I) 7 0 := by
  have f2 : ChainUW.Z2 I = lv2 1 t1 (zI I) 0 := by
    funext L
    show ChainUW.cv I.v0 I.vw L + ChainUW.cv I.vr (ChainUW.lsZ I.vr) L =
      tp 1 t1 (zI I).u0 (zI I).uw 0 L + ChainUW.lsZ (tp 1 t1 (zI I).ur (zI I).ur 0) L
    rw [tp1, tp1, cv_lsZ]
    try rfl
  have f4 : ChainUW.Z4 I = lv4 1 t1 (zI I) 0 := by
    show ChainUW.cv (ChainUW.Z2 I) (ChainUW.Z2 I) = tp 1 t1 (lv2 1 t1 (zI I)) (lv2 1 t1 (zI I)) 0
    rw [tp1, f2]
  have f5 : ChainUW.Z5 I = lv5 1 t1 (zI I) 0 := by
    show ChainUW.cv (ChainUW.Z4 I) (ChainUW.lsZ I.va) = tp 1 t1 (lv4 1 t1 (zI I)) (ChainBW.lsB (zI I).ua) 0
    rw [tp1, f4]
    try rfl
  have f3 : ChainUW.Z3 I = tp 1 t1 (lv2 1 t1 (zI I)) (zI I).um 0 := by
    show ChainUW.cv (ChainUW.Z2 I) I.vm = tp 1 t1 (lv2 1 t1 (zI I)) (zI I).um 0
    rw [tp1, f2]
    try rfl
  have f6 : ChainUW.Z6 I = tp 1 t1 (lv4 1 t1 (zI I)) (lv2 1 t1 (zI I)) 0 := by
    show ChainUW.cv (ChainUW.Z4 I) (ChainUW.Z2 I) = tp 1 t1 (lv4 1 t1 (zI I)) (lv2 1 t1 (zI I)) 0
    rw [tp1, f4, f2]
  have f7 : ChainUW.Z7 I = tp 1 t1 (lv5 1 t1 (zI I)) (lv2 1 t1 (zI I)) 0 := by
    show ChainUW.cv (ChainUW.Z5 I) (ChainUW.Z2 I) = tp 1 t1 (lv5 1 t1 (zI I)) (lv2 1 t1 (zI I)) 0
    rw [tp1, f5, f2]
  exact ⟨f2, f3, f4, f5, f6, f7⟩
theorem elev (I : ChainUW.EIn) :
    ChainUW.E2r I = lev 2 tE (eI I) 2 0 ∧ ChainUW.E2i I = lev 2 tE (eI I) 2 1 ∧
    ChainUW.E3r I = lev 2 tE (eI I) 3 0 ∧ ChainUW.E3i I = lev 2 tE (eI I) 3 1 ∧
    ChainUW.E4r I = lev 2 tE (eI I) 4 0 ∧ ChainUW.E4i I = lev 2 tE (eI I) 4 1 ∧
    ChainUW.E5r I = lev 2 tE (eI I) 5 0 ∧ ChainUW.E5i I = lev 2 tE (eI I) 5 1 ∧
    ChainUW.E6r I = lev 2 tE (eI I) 6 0 ∧ ChainUW.E6i I = lev 2 tE (eI I) 6 1 ∧
    ChainUW.E7r I = lev 2 tE (eI I) 7 0 ∧ ChainUW.E7i I = lev 2 tE (eI I) 7 1 := by
  have f2r : ChainUW.E2r I = lv2 2 tE (eI I) 0 := by
    funext L
    show ChainUW.emR I.u0r I.u0i I.uwr I.uwi L + ChainUW.lsZ (ChainUW.emR I.urr I.uri I.urr I.uri) L =
      tp 2 tE (eI I).u0 (eI I).uw 0 L + ChainUW.lsZ (tp 2 tE (eI I).ur (eI I).ur 0) L
    rw [tpE0, tpE0]
    try rfl
  have f2i : ChainUW.E2i I = lv2 2 tE (eI I) 1 := by
    funext L
    show ChainUW.emI I.u0r I.u0i I.uwr I.uwi L + ChainUW.lsZ (ChainUW.emI I.urr I.uri I.urr I.uri) L =
      tp 2 tE (eI I).u0 (eI I).uw 1 L + ChainUW.lsZ (tp 2 tE (eI I).ur (eI I).ur 1) L
    rw [tpE1, tpE1]
    try rfl
  have f3r : ChainUW.E3r I = tp 2 tE (lv2 2 tE (eI I)) (eI I).um 0 := by
    show ChainUW.emR (ChainUW.E2r I) (ChainUW.E2i I) I.umr I.umi = tp 2 tE (lv2 2 tE (eI I)) (eI I).um 0
    rw [tpE0, f2r, f2i]
    try rfl
  have f3i : ChainUW.E3i I = tp 2 tE (lv2 2 tE (eI I)) (eI I).um 1 := by
    show ChainUW.emI (ChainUW.E2r I) (ChainUW.E2i I) I.umr I.umi = tp 2 tE (lv2 2 tE (eI I)) (eI I).um 1
    rw [tpE1, f2r, f2i]
    try rfl
  have f4r : ChainUW.E4r I = lv4 2 tE (eI I) 0 := by
    show ChainUW.emR (ChainUW.E2r I) (ChainUW.E2i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv2 2 tE (eI I)) (lv2 2 tE (eI I)) 0
    rw [tpE0, f2r, f2i]
  have f4i : ChainUW.E4i I = lv4 2 tE (eI I) 1 := by
    show ChainUW.emI (ChainUW.E2r I) (ChainUW.E2i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv2 2 tE (eI I)) (lv2 2 tE (eI I)) 1
    rw [tpE1, f2r, f2i]
  have f5r : ChainUW.E5r I = lv5 2 tE (eI I) 0 := by
    show ChainUW.emR (ChainUW.E4r I) (ChainUW.E4i I) (ChainUW.lsZ I.uar) (ChainUW.lsZ I.uai) =
      tp 2 tE (lv4 2 tE (eI I)) (ChainBW.lsB (eI I).ua) 0
    rw [tpE0, f4r, f4i]
    try rfl
  have f5i : ChainUW.E5i I = lv5 2 tE (eI I) 1 := by
    show ChainUW.emI (ChainUW.E4r I) (ChainUW.E4i I) (ChainUW.lsZ I.uar) (ChainUW.lsZ I.uai) =
      tp 2 tE (lv4 2 tE (eI I)) (ChainBW.lsB (eI I).ua) 1
    rw [tpE1, f4r, f4i]
    try rfl
  have f6r : ChainUW.E6r I = tp 2 tE (lv4 2 tE (eI I)) (lv2 2 tE (eI I)) 0 := by
    show ChainUW.emR (ChainUW.E4r I) (ChainUW.E4i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv4 2 tE (eI I)) (lv2 2 tE (eI I)) 0
    rw [tpE0, f4r, f4i, f2r, f2i]
  have f6i : ChainUW.E6i I = tp 2 tE (lv4 2 tE (eI I)) (lv2 2 tE (eI I)) 1 := by
    show ChainUW.emI (ChainUW.E4r I) (ChainUW.E4i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv4 2 tE (eI I)) (lv2 2 tE (eI I)) 1
    rw [tpE1, f4r, f4i, f2r, f2i]
  have f7r : ChainUW.E7r I = tp 2 tE (lv5 2 tE (eI I)) (lv2 2 tE (eI I)) 0 := by
    show ChainUW.emR (ChainUW.E5r I) (ChainUW.E5i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv5 2 tE (eI I)) (lv2 2 tE (eI I)) 0
    rw [tpE0, f5r, f5i, f2r, f2i]
  have f7i : ChainUW.E7i I = tp 2 tE (lv5 2 tE (eI I)) (lv2 2 tE (eI I)) 1 := by
    show ChainUW.emI (ChainUW.E5r I) (ChainUW.E5i I) (ChainUW.E2r I) (ChainUW.E2i I) =
      tp 2 tE (lv5 2 tE (eI I)) (lv2 2 tE (eI I)) 1
    rw [tpE1, f5r, f5i, f2r, f2i]
  exact ⟨f2r, f2i, f3r, f3i, f4r, f4i, f5r, f5i, f6r, f6i, f7r, f7i⟩
theorem bm_tp {s : Pilot.ChainB.Sch} {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} (hs : ChainBW.SchOK s r)
    (hT : ChainBW.SchId s r T) (a b : ℕ → ℕ → ℤ) {c : ℕ} (hc : c < r) : ChainBW.bm s a b c = tp r T a b c :=
  funext fun L => ChainBW.bm_struct hs hT a b c hc L
theorem tp_congr {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {a a' b b' : ℕ → ℕ → ℤ} (ha : ∀ i < r, a i = a' i)
    (hb : ∀ i < r, b i = b' i) (c : ℕ) : tp r T a b c = tp r T a' b' c := by
  funext L
  unfold tp
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i2 hi2 => ?_
  rw [ha i (Finset.mem_range.mp hi), hb i2 (Finset.mem_range.mp hi2)]
theorem blev {s : Pilot.ChainB.Sch} {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} (hs : ChainBW.SchOK s r)
    (hT : ChainBW.SchId s r T) (I : ChainBW.BIn) {c : ℕ} (hc : c < r) :
    ChainBW.B2 s I c = lev r T I 2 c ∧ ChainBW.L3 s (ChainBW.B2 s I) I.um c = lev r T I 3 c ∧
    ChainBW.L4 s (ChainBW.B2 s I) c = lev r T I 4 c ∧ ChainBW.L5 s (ChainBW.B2 s I) I.ua c = lev r T I 5 c ∧
    ChainBW.L6 s (ChainBW.B2 s I) c = lev r T I 6 c ∧ ChainBW.L7 s (ChainBW.B2 s I) I.ua c = lev r T I 7 c := by
  have h2 : ∀ i < r, ChainBW.B2 s I i = lv2 r T I i := by
    intro i hi
    funext L
    show ChainBW.bm s I.u0 I.uw i L + ChainUW.lsZ (ChainBW.bm s I.ur I.ur i) L =
      tp r T I.u0 I.uw i L + ChainUW.lsZ (tp r T I.ur I.ur i) L
    rw [bm_tp hs hT I.u0 I.uw hi, bm_tp hs hT I.ur I.ur hi]
  have h4 : ∀ i < r, ChainBW.L4 s (ChainBW.B2 s I) i = lv4 r T I i := by
    intro i hi
    show ChainBW.bm s (ChainBW.B2 s I) (ChainBW.B2 s I) i = tp r T (lv2 r T I) (lv2 r T I) i
    rw [bm_tp hs hT _ _ hi]
    exact tp_congr h2 h2 i
  have h5 : ∀ i < r, ChainBW.L5 s (ChainBW.B2 s I) I.ua i = lv5 r T I i := by
    intro i hi
    show ChainBW.bm s (ChainBW.L4 s (ChainBW.B2 s I)) (ChainBW.lsB I.ua) i =
      tp r T (lv4 r T I) (ChainBW.lsB I.ua) i
    rw [bm_tp hs hT _ _ hi]
    exact tp_congr h4 (fun _ _ => rfl) i
  have h3 : ChainBW.L3 s (ChainBW.B2 s I) I.um c = tp r T (lv2 r T I) I.um c := by
    show ChainBW.bm s (ChainBW.B2 s I) I.um c = tp r T (lv2 r T I) I.um c
    rw [bm_tp hs hT _ _ hc]
    exact tp_congr h2 (fun _ _ => rfl) c
  have h6 : ChainBW.L6 s (ChainBW.B2 s I) c = tp r T (lv4 r T I) (lv2 r T I) c := by
    show ChainBW.bm s (ChainBW.L4 s (ChainBW.B2 s I)) (ChainBW.B2 s I) c = tp r T (lv4 r T I) (lv2 r T I) c
    rw [bm_tp hs hT _ _ hc]
    exact tp_congr h4 h2 c
  have h7 : ChainBW.L7 s (ChainBW.B2 s I) I.ua c = tp r T (lv5 r T I) (lv2 r T I) c := by
    show ChainBW.bm s (ChainBW.L5 s (ChainBW.B2 s I) I.ua) (ChainBW.B2 s I) c = tp r T (lv5 r T I) (lv2 r T I) c
    rw [bm_tp hs hT _ _ hc]
    exact tp_congr h5 h2 c
  exact ⟨h2 c hc, h3, h4 c hc, h5 c hc, h6, h7⟩
def BoxOut (w nW r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (cs ms mk : List ℕ) (I : ChainBW.BIn) (v : ℕ) : Prop :=
  ∀ i < 6, ∀ c < r, ∃ V, Pilot.NodesU.fld (w * nW + 768) (r * i + c) v =
      Pilot.NodesU.recC w nW (cs.getD (r * i + c) 0) (ms.getD (r * i + c) 0) V ∧
    ChainUW.Rep w (mk.getD i 0) V (lev r T I (i + 2) c)
def tlev (I : ChainT.TIn) (m : ChainT.TLen) : ℕ → ℕ → ℕ
  | 2 => ChainT.T2 I
  | 3 => ChainT.T3 I m
  | 4 => ChainT.T4 I m
  | 5 => ChainT.T5 I m
  | 6 => ChainT.T6 I m
  | _ => ChainT.T7 I m
def TOut (TW nW B : ℕ) (cs mk : List ℕ) (Tk : ℕ → ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ i < 6, Pilot.NodesU.fld (TW * nW + 256) i v =
      Pilot.NodesU.recT TW nW (cs.getD i 0) (packed TW (mk.getD i 0) (Tk (i + 2))) ∧
    ChainT.Pair B (mk.getD i 0) (Tk (i + 2))
set_option maxHeartbeats 1000000 in
theorem boxT_out {v E TW B nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs : List ℕ} {I : ChainT.TIn}
    (hv : v = Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun Ts D =>
      Pilot.CheckP.withChk E (D.all (fun d => d == 0)) (Pilot.NodesU.extT TW nW cs Ts))
    (hk : Pilot.CheckP.ckTop E v = true)
    (e0 : P0 = packed TW I.n0 I.f0) (ew : W = packed TW I.nw I.fw) (er : R1 = packed TW I.nr I.fr)
    (ea : A = packed TW I.na I.fa) (em : Am = packed TW I.nm I.fm)
    (hB : 1 ≤ B) (hTW : B + 1 ≤ TW) (h128 : TW ≤ 128) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7)
    (hN : 2 * (m2 * ((2^B - 1) * (2^B - 1))) < 2^(TW - 1))
    (b0 : ∀ i < I.n0, I.f0 i < 2^(TW - 1)) (bw : ∀ i < I.nw, I.fw i < 2^(TW - 1))
    (br : ∀ i < I.nr, I.fr i < 2^(TW - 1)) (ba : ∀ i < I.na, I.fa i < 2^(TW - 1))
    (bm : ∀ i < I.nm, I.fm i < 2^(TW - 1)) (hcs : cs.length = 6) :
    TOut TW nW B cs [m2, m3, m4, m5, m6, m7] (tlev I ⟨m2, m3, m4, m5, m6, m7⟩) v := by
  subst e0 ew er ea em
  obtain ⟨hd, hv'⟩ := boxT hv hk
  obtain ⟨c0, cw, cr, ca, cm, c2, c3, c4, c5, c6, c7⟩ := dL_zero hd
  have ok : ChainT.TOK TW B I ⟨m2, m3, m4, m5, m6, m7⟩ :=
    ⟨hB, hTW, hm.o3, hm.o4, le_trans hm.o5 hm.o4, hm.o6, hm.o7, hm.o75, hN, b0, bw, br, ba, bm, c0, cw, cr, ca,
      cm, c2, c3, c4, c5, c6, c7⟩
  obtain ⟨e2, e3, e4, e5, e6, e7, p2, p3, p4, p5, p6, p7⟩ :=
    ChainT.chainT_sound TW B I ⟨m2, m3, m4, m5, m6, m7⟩ ok
  intro i hi
  have hT : (tL TW m2 m3 m4 m5 m6 m7 (packed TW I.n0 I.f0) (packed TW I.nw I.fw) (packed TW I.nr I.fr)
      (packed TW I.na I.fa) (packed TW I.nm I.fm)).getD i 0 =
        packed TW ([m2, m3, m4, m5, m6, m7].getD i 0) (tlev I ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2)) ∧
      ChainT.Pair B ([m2, m3, m4, m5, m6, m7].getD i 0) (tlev I ⟨m2, m3, m4, m5, m6, m7⟩ (i + 2)) := by
    interval_cases i
    · exact ⟨e2, p2⟩
    · exact ⟨e3, p3⟩
    · exact ⟨e4, p4⟩
    · exact ⟨e5, p5⟩
    · exact ⟨e6, p6⟩
    · exact ⟨e7, p7⟩
  refine ⟨?_, hT.2⟩
  exact (fldT hv' (by omega) h128 (by rw [hcs]; exact hi) (by rw [tL_length]; exact hi)).trans
    (congrArg (Pilot.NodesU.recT TW nW (cs.getD i 0)) hT.1)
set_option maxHeartbeats 1000000 in
theorem boxZ_out {v E w nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs ms : List ℕ} {I : ChainUW.ZIn}
    (hv : v = Pilot.ChainU.chainZ w m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) (hw : 0 < w)
    (h42 : 3 * w ≤ 128) (hcs : cs.length = 6) (hms : ms.length = 6)
    (h0 : ChainUW.Rep w m2 P0 I.v0) (hW : ChainUW.Rep w m2 W I.vw) (hr : ChainUW.Rep w m2 R1 I.vr)
    (ha : ChainUW.Rep w m2 A I.va) (hmm : ChainUW.Rep w m2 Am I.vm) :
    BoxOut w nW 1 t1 cs ms [m2, m3, m4, m5, m6, m7] (zI I) v := by
  have hv' := boxZ hv hk
  obtain ⟨p2, p3, p4, p5, p6, p7⟩ := ChainUW.chainZ_spec w m2 m3 m4 m5 m6 m7 P0 W R1 A Am I hm h0 hW hr ha hmm
  obtain ⟨f2, f3, f4, f5, f6, f7⟩ := zlev I
  intro i hi c hc
  obtain rfl : c = 0 := by omega
  have hidx : 1 * i + 0 < 6 := by omega
  refine ⟨_, fldC hv' hw h42 (by rw [hcs]; exact hidx) (by rw [hms]; exact hidx)
    (by rw [zL_length]; exact hidx) rfl, ?_⟩
  interval_cases i
  · exact ChainUW.rep_congr p2 (fun L _ => congrFun f2 L)
  · exact ChainUW.rep_congr p3 (fun L _ => congrFun f3 L)
  · exact ChainUW.rep_congr p4 (fun L _ => congrFun f4 L)
  · exact ChainUW.rep_congr p5 (fun L _ => congrFun f5 L)
  · exact ChainUW.rep_congr p6 (fun L _ => congrFun f6 L)
  · exact ChainUW.rep_congr p7 (fun L _ => congrFun f7 L)
set_option maxHeartbeats 1000000 in
theorem boxE_out {v E w nW m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ} {cs ms : List ℕ}
    {I : ChainUW.EIn}
    (hv : v = Pilot.ChainU.chainE w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) (hw : 0 < w)
    (h42 : 3 * w ≤ 128) (hcs : cs.length = 12) (hms : ms.length = 12)
    (h0r : ChainUW.Rep w m2 P0r I.u0r) (h0i : ChainUW.Rep w m2 P0i I.u0i) (hwr : ChainUW.Rep w m2 Wr I.uwr)
    (hwi : ChainUW.Rep w m2 Wi I.uwi) (hrr : ChainUW.Rep w m2 R1r I.urr) (hri : ChainUW.Rep w m2 R1i I.uri)
    (har : ChainUW.Rep w m2 Ar I.uar) (hai : ChainUW.Rep w m2 Ai I.uai) (hmr : ChainUW.Rep w m2 Amr I.umr)
    (hmi : ChainUW.Rep w m2 Ami I.umi) :
    BoxOut w nW 2 tE cs ms [m2, m3, m4, m5, m6, m7] (eI I) v := by
  have hv' := boxE hv hk
  obtain ⟨p2r, p2i, p3r, p3i, p4r, p4i, p5r, p5i, p6r, p6i, p7r, p7i⟩ :=
    ChainUW.chainE_spec w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami I hm h0r h0i hwr hwi hrr hri
      har hai hmr hmi
  obtain ⟨f2r, f2i, f3r, f3i, f4r, f4i, f5r, f5i, f6r, f6i, f7r, f7i⟩ := elev I
  intro i hi c hc
  have hidx : 2 * i + c < 12 := by omega
  refine ⟨_, fldC hv' hw h42 (by rw [hcs]; exact hidx) (by rw [hms]; exact hidx)
    (by rw [eL_length]; exact hidx) rfl, ?_⟩
  interval_cases i <;> interval_cases c
  · exact ChainUW.rep_congr p2r (fun L _ => congrFun f2r L)
  · exact ChainUW.rep_congr p2i (fun L _ => congrFun f2i L)
  · exact ChainUW.rep_congr p3r (fun L _ => congrFun f3r L)
  · exact ChainUW.rep_congr p3i (fun L _ => congrFun f3i L)
  · exact ChainUW.rep_congr p4r (fun L _ => congrFun f4r L)
  · exact ChainUW.rep_congr p4i (fun L _ => congrFun f4i L)
  · exact ChainUW.rep_congr p5r (fun L _ => congrFun f5r L)
  · exact ChainUW.rep_congr p5i (fun L _ => congrFun f5i L)
  · exact ChainUW.rep_congr p6r (fun L _ => congrFun f6r L)
  · exact ChainUW.rep_congr p6i (fun L _ => congrFun f6i L)
  · exact ChainUW.rep_congr p7r (fun L _ => congrFun f7r L)
  · exact ChainUW.rep_congr p7i (fun L _ => congrFun f7i L)
set_option maxHeartbeats 1000000 in
theorem boxB_out {v E w nW m2 m3 m4 m5 m6 m7 r : ℕ} {cs ms : List ℕ} {s : Pilot.ChainB.Sch}
    {T : ℕ → ℕ → ℕ → ℤ} {P0 W R1 A Am : List ℕ} {I : ChainBW.BIn}
    (hv : v = Pilot.ChainB.chainB w m2 m3 m4 m5 m6 m7 s P0 W R1 A Am fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) (hs : ChainBW.SchOK s r) (hT : ChainBW.SchId s r T)
    (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) (hw : 0 < w) (h42 : 3 * w ≤ 128) (hcs : cs.length = 6 * r)
    (hms : ms.length = 6 * r)
    (h0 : ChainBW.RepL w m2 P0 I.u0) (l0 : r ≤ P0.length) (hW : ChainBW.RepL w m2 W I.uw) (lw : r ≤ W.length)
    (hr : ChainBW.RepL w m2 R1 I.ur) (lr : r ≤ R1.length) (ha : ChainBW.RepL w m2 A I.ua) (la : r ≤ A.length)
    (hmm : ChainBW.RepL w m2 Am I.um) (lm : r ≤ Am.length) :
    BoxOut w nW r T cs ms [m2, m3, m4, m5, m6, m7] I v := by
  obtain ⟨c2, c3, c4, c5, c6, c7, e, l2, r2, l3, r3, l4, r4, l5, r5, l6, r6, l7, r7⟩ :=
    ChainBW.chainB_spec w m2 m3 m4 m5 m6 m7 r s hs hm P0 W R1 A Am I
      (fun F => Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
      h0 l0 hW lw hr lr ha la hmm lm
  have hv' : v = Pilot.NodesU.extC w nW cs ms (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) := (ok_box hk (hv.trans e)).2
  have hlen : (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7).length = 6 * r := by
    simp only [List.length_append, l2, l3, l4, l5, l6, l7]
    omega
  intro i hi c hc
  have hidx : r * i + c < 6 * r := by
    interval_cases i <;> omega
  obtain ⟨b2, b3, b4, b5, b6, b7⟩ := blev hs hT I hc
  refine ⟨_, fldC hv' hw h42 (by rw [hcs]; exact hidx) (by rw [hms]; exact hidx) (by rw [hlen]; exact hidx)
    (getD_six l2 l3 l4 l5 l6 l7 hi hc), ?_⟩
  interval_cases i
  · exact ChainUW.rep_congr (r2 c (by rw [l2]; exact hc)) (fun L _ => congrFun b2 L)
  · exact ChainUW.rep_congr (r3 c (by rw [l3]; exact hc)) (fun L _ => congrFun b3 L)
  · exact ChainUW.rep_congr (r4 c (by rw [l4]; exact hc)) (fun L _ => congrFun b4 L)
  · exact ChainUW.rep_congr (r5 c (by rw [l5]; exact hc)) (fun L _ => congrFun b5 L)
  · exact ChainUW.rep_congr (r6 c (by rw [l6]; exact hc)) (fun L _ => congrFun b6 L)
  · exact ChainUW.rep_congr (r7 c (by rw [l7]; exact hc)) (fun L _ => congrFun b7 L)
theorem lev_congr {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {I I' : ChainBW.BIn} (h0 : ∀ c < r, I.u0 c = I'.u0 c)
    (hw : ∀ c < r, I.uw c = I'.uw c) (hr : ∀ c < r, I.ur c = I'.ur c) (ha : ∀ c < r, I.ua c = I'.ua c)
    (hm : ∀ c < r, I.um c = I'.um c) : ∀ i < 6, ∀ c < r, lev r T I (i + 2) c = lev r T I' (i + 2) c := by
  have e2 : ∀ c < r, lv2 r T I c = lv2 r T I' c := by
    intro c _
    funext L
    show tp r T I.u0 I.uw c L + ChainUW.lsZ (tp r T I.ur I.ur c) L =
      tp r T I'.u0 I'.uw c L + ChainUW.lsZ (tp r T I'.ur I'.ur c) L
    rw [tp_congr h0 hw c, tp_congr hr hr c]
  have e4 : ∀ c < r, lv4 r T I c = lv4 r T I' c := fun c _ => tp_congr e2 e2 c
  have es : ∀ c < r, ChainBW.lsB I.ua c = ChainBW.lsB I'.ua c := fun c hc => by
    show ChainUW.lsZ (I.ua c) = ChainUW.lsZ (I'.ua c)
    rw [ha c hc]
  have e5 : ∀ c < r, lv5 r T I c = lv5 r T I' c := fun c _ => tp_congr e4 es c
  intro i hi c hc
  interval_cases i
  · exact e2 c hc
  · exact tp_congr e2 hm c
  · exact e4 c hc
  · exact e5 c hc
  · exact tp_congr e4 e2 c
  · exact tp_congr e5 e2 c
theorem boxOut_congr {w nW r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {cs ms mk : List ℕ} {I I' : ChainBW.BIn} {v : ℕ}
    (hI : ∀ i < 6, ∀ c < r, lev r T I (i + 2) c = lev r T I' (i + 2) c) (hB : BoxOut w nW r T cs ms mk I v) :
    BoxOut w nW r T cs ms mk I' v := by
  intro i hi c hc
  obtain ⟨V, h1, h2⟩ := hB i hi c hc
  refine ⟨V, h1, ?_⟩
  rw [← hI i hi c hc]
  exact h2
def zOf (J : ChainBW.BIn) : ChainUW.ZIn := ⟨J.u0 0, J.uw 0, J.ur 0, J.ua 0, J.um 0⟩
def eOf (J : ChainBW.BIn) : ChainUW.EIn :=
  ⟨J.u0 0, J.u0 1, J.uw 0, J.uw 1, J.ur 0, J.ur 1, J.ua 0, J.ua 1, J.um 0, J.um 1⟩
theorem z_one {f g : ℕ → ℕ → ℤ} (h : f 0 = g 0) : ∀ c < 1, f c = g c := by
  intro c hc
  obtain rfl : c = 0 := by omega
  exact h
theorem e_two {f g : ℕ → ℕ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : ∀ c < 2, f c = g c := by
  intro c hc
  interval_cases c
  · exact h0
  · exact h1
theorem levZ_of (J : ChainBW.BIn) :
    ∀ i < 6, ∀ c < 1, lev 1 t1 (zI (zOf J)) (i + 2) c = lev 1 t1 J (i + 2) c :=
  lev_congr (z_one rfl) (z_one rfl) (z_one rfl) (z_one rfl) (z_one rfl)
theorem levE_of (J : ChainBW.BIn) :
    ∀ i < 6, ∀ c < 2, lev 2 tE (eI (eOf J)) (i + 2) c = lev 2 tE J (i + 2) c :=
  lev_congr (e_two rfl rfl) (e_two rfl rfl) (e_two rfl rfl) (e_two rfl rfl) (e_two rfl rfl)
theorem boxZ_outJ {v E w nW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} {cs ms : List ℕ} {J : ChainBW.BIn}
    (hv : v = Pilot.ChainU.chainZ w m2 m3 m4 m5 m6 m7 P0 W R1 A Am fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) (hw : 0 < w)
    (h42 : 3 * w ≤ 128) (hcs : cs.length = 6) (hms : ms.length = 6)
    (h0 : ChainUW.Rep w m2 P0 (J.u0 0)) (hW : ChainUW.Rep w m2 W (J.uw 0)) (hr : ChainUW.Rep w m2 R1 (J.ur 0))
    (ha : ChainUW.Rep w m2 A (J.ua 0)) (hmm : ChainUW.Rep w m2 Am (J.um 0)) :
    BoxOut w nW 1 t1 cs ms [m2, m3, m4, m5, m6, m7] J v :=
  boxOut_congr (levZ_of J) (boxZ_out (I := zOf J) hv hk hm hw h42 hcs hms h0 hW hr ha hmm)
theorem boxE_outJ {v E w nW m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ} {cs ms : List ℕ}
    {J : ChainBW.BIn}
    (hv : v = Pilot.ChainU.chainE w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami fun F =>
      Pilot.CheckP.withChk E (F.all (fun x => Nat.ble 1 x)) (Pilot.NodesU.extC w nW cs ms F))
    (hk : Pilot.CheckP.ckTop E v = true) (hm : ChainUW.ULen m2 m3 m4 m5 m6 m7) (hw : 0 < w)
    (h42 : 3 * w ≤ 128) (hcs : cs.length = 12) (hms : ms.length = 12)
    (h0r : ChainUW.Rep w m2 P0r (J.u0 0)) (h0i : ChainUW.Rep w m2 P0i (J.u0 1))
    (hwr : ChainUW.Rep w m2 Wr (J.uw 0)) (hwi : ChainUW.Rep w m2 Wi (J.uw 1))
    (hrr : ChainUW.Rep w m2 R1r (J.ur 0)) (hri : ChainUW.Rep w m2 R1i (J.ur 1))
    (har : ChainUW.Rep w m2 Ar (J.ua 0)) (hai : ChainUW.Rep w m2 Ai (J.ua 1))
    (hmr : ChainUW.Rep w m2 Amr (J.um 0)) (hmi : ChainUW.Rep w m2 Ami (J.um 1)) :
    BoxOut w nW 2 tE cs ms [m2, m3, m4, m5, m6, m7] J v :=
  boxOut_congr (levE_of J) (boxE_out (I := eOf J) hv hk hm hw h42 hcs hms h0r h0i hwr hwi hrr hri har hai hmr hmi)
end CutSound.UBox
end
end
section
noncomputable section
namespace CutSound.BridgeU
open Finset CutSound.Word
def stG (TW w nW a0 n1 beta : ℕ) (t : Pilot.NodesL.Tab) (cs bss : List ℕ) (srcs1 : List (ℕ × ℕ × ℕ))
    (srcs : List (List (ℕ × ℕ × ℕ))) (gb : ℕ) (xs : List ℕ) : ℕ :=
  Pilot.NodesL.st0L beta t xs
    [n1, cs.getD 0 0 + gb, cs.getD 1 0 + gb, cs.getD 2 0 + gb, cs.getD 3 0 + gb, cs.getD 4 0 + gb,
      cs.getD 5 0 + gb]
    [a0, bss.getD 0 0, bss.getD 1 0, bss.getD 2 0, bss.getD 3 0, bss.getD 4 0, bss.getD 5 0]
    [Pilot.NodesL.foldsOf TW w 0 srcs1,
      Pilot.NodesL.foldsAt TW w nW (cs.getD 0 0) gb (srcs.getD 0 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 1 0) gb (srcs.getD 1 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 2 0) gb (srcs.getD 2 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 3 0) gb (srcs.getD 3 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 4 0) gb (srcs.getD 4 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 5 0) gb (srcs.getD 5 [])]
def cwG (TW w h dd beta nW : ℕ) (t : Pilot.NodesL.Tab) (srcs : List (List (ℕ × ℕ × ℕ))) (gb : ℕ)
    (xs : List ℕ) : ℕ :=
  Pilot.NodesL.classSlice h dd beta t xs (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 0 []))
    (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 1 [])) (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 2 []))
    (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 3 [])) (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 4 []))
    (Pilot.NodesL.compWins TW w h nW gb (srcs.getD 5 []))
def chkG (TW w h dd beta nW Wb0 a0 n1 : ℕ) (t : Pilot.NodesL.Tab) (cs bss : List ℕ)
    (srcs1 : List (ℕ × ℕ × ℕ)) (srcs : List (List (ℕ × ℕ × ℕ))) (gb : ℕ) (xs : List ℕ) (tlW thW : ℕ) : Bool :=
  Pilot.NodesU.checkGroup h (Wb0 + gb) (stG TW w nW a0 n1 beta t cs bss srcs1 srcs gb xs)
    (cwG TW w h dd beta nW t srcs gb xs) tlW thW
structure ParamsU where
  q : ℕ
  M : ℕ
  P : PagesQ9.Plan
  TW : ℕ
  w : ℕ
  B : ℕ
  h : ℕ
  dd : ℕ
  beta : ℕ
  nW : ℕ
  Wb0 : ℕ
  a0 : ℕ
  n1 : ℕ
  t : Pilot.NodesL.Tab
  cs : List ℕ
  bss : List ℕ
  ms : List ℕ
  srcs1 : List (ℕ × ℕ × ℕ)
  srcs : List (List (ℕ × ℕ × ℕ))
  tlW : ℕ → ℕ
  thW : ℕ → ℕ
def chkP (p : ParamsU) (gb : ℕ) (xs : List ℕ) (tl th : ℕ) : Bool :=
  chkG p.TW p.w p.h p.dd p.beta p.nW p.Wb0 p.a0 p.n1 p.t p.cs p.bss p.srcs1 p.srcs gb xs tl th
theorem chkP_eq (p : ParamsU) (gb : ℕ) (xs : List ℕ) (tl th : ℕ) :
    chkP p gb xs tl th = Pilot.NodesU.checkGroup p.h (p.Wb0 + gb)
      (stG p.TW p.w p.nW p.a0 p.n1 p.beta p.t p.cs p.bss p.srcs1 p.srcs gb xs)
      (cwG p.TW p.w p.h p.dd p.beta p.nW p.t p.srcs gb xs) tl th := rfl
structure ChkU where
  g : ℕ
  off : ℕ
  gb : ℕ
  xs : List ℕ
  tlW : ℕ
  thW : ℕ
structure ChkOK (p : ParamsU) (w : ChkU) : Prop where
  ok : chkP p w.gb w.xs w.tlW w.thW = true
  hg : w.g < p.P.G
  hgb : w.gb = PagesQ9.gBase p.P w.g + w.off
  fit : w.gb + 2^p.h ≤ p.nW
  sl : ∀ s < 6, w.xs.getD s 0 < p.t.nc
  tl : ∀ j < 2^p.h - 5, laneE 96 j w.tlW = laneE 96 (w.off + j) (p.tlW w.g)
  th : ∀ j < 2^p.h - 5, laneE 96 j w.thW = laneE 96 (w.off + j) (p.thW w.g)
def cU (p : ParamsU) (x k b : ℕ) : ℕ := PagesL4.gq p.q p.P.R p.M (p.t.res.getD x 0) k b
def baseU (p : ParamsU) (k : ℕ) : ℕ := if k = 1 then p.a0 else p.bss.getD (k - 2) 0
def lenU (p : ParamsU) (k : ℕ) : ℕ := if k = 1 then p.n1 else p.ms.getD (k - 2) 0
def cU0 (p : ParamsU) (k : ℕ) : ℕ := if k = 1 then p.n1 else p.cs.getD (k - 2) 0
def nWU (p : ParamsU) (k : ℕ) : ℕ := if k = 1 then 0 else p.nW
def srcU (p : ParamsU) (k j : ℕ) : ℕ × ℕ × ℕ :=
  if k = 1 then p.srcs1.getD j (0, 0, 0) else (p.srcs.getD (k - 2) []).getD j (0, 0, 0)
def fldU (p : ParamsU) (k j : ℕ) : ℕ :=
  if (srcU p k j).1 = 0 then Pilot.NodesU.fld (p.TW * nWU p k + 256) (srcU p k j).2.2 (srcU p k j).2.1
  else Pilot.NodesU.fld (p.w * nWU p k + 768) (srcU p k j).2.2 (srcU p k j).2.1
def recU (p : ParamsU) (k j V : ℕ) : ℕ :=
  if p.t.biasA j = 0 then Pilot.NodesU.recT p.TW (nWU p k) (cU0 p k) V
  else Pilot.NodesU.recC p.w (nWU p k) (cU0 p k) (lenU p k) V
def dU (p : ParamsU) (j k L : ℕ) : ℤ := ∑ x ∈ range p.t.nc, p.t.chA j x * (cU p x k (baseU p k + L) : ℤ)
def totU (p : ParamsU) (k L : ℕ) : ℕ := ∑ x ∈ range p.t.nc, cU p x k (baseU p k + L)
def dgU (p : ParamsU) (j k L : ℕ) : ℕ := (dU p j k L + ((p.t.biasA j * p.beta : ℕ) : ℤ)).toNat
structure LaneU (p : ParamsU) (k j V : ℕ) : Prop where
  T : p.t.biasA j = 0 → V = packed p.TW (lenU p k) (totU p k) ∧ ∀ L < lenU p k, totU p k L < 2^p.B
  C : p.t.biasA j ≠ 0 → ChainUW.Rep p.w (lenU p k) V (dU p j k)
def SrcOK (p : ParamsU) (k j : ℕ) : Prop := ∃ V, fldU p k j = recU p k j V ∧ LaneU p k j V
structure CntOK (p : ParamsU) : Prop where
  low : ∀ k, 1 ≤ k → k ≤ 7 → ∀ x < p.t.nc, ∀ b < baseU p k, cU p x k b = 0
  high1 : ∀ x < p.t.nc, ∀ b, p.a0 + p.n1 ≤ b → cU p x 1 b = 0
structure PlanU (p : ParamsU) : Prop where
  hJ0 : p.Wb0 + 4 = p.P.J0
  hG : 0 < p.P.G
  hst : 0 < p.P.st
  hst5 : p.P.st + 5 ≤ 2^16
  hcov : p.P.N + 1 ≤ p.P.st * (p.P.G - 1) + p.P.st
  hmono : p.P.st * (p.P.G - 1) ≤ p.P.N + 1
  htop : p.Wb0 + p.nW ≤ 2^24
  h3 : 3 ≤ p.h
  h16 : p.h ≤ 16
  hTW : p.B + 49 ≤ p.TW ∧ p.TW ≤ 96
  hw : 25 ≤ p.w ∧ p.w ≤ 32
  hB : p.B + 1 ≤ p.w ∧ p.B ≤ 30
  hbeta : p.beta = 2^(p.w - 1)
  hbc : ∀ i < 6, p.bss.getD i 0 + p.cs.getD i 0 = p.Wb0
  hcm : ∀ i < 6, p.cs.getD i 0 + p.nW = p.ms.getD i 0
  h1W : p.a0 + p.n1 ≤ p.Wb0
  hN : 0 < p.t.N
  hJ1 : 0 < p.t.J
  hJd : p.t.J ≤ 2^p.dd
  orth : Pilot.LinT.orthK p.t = true
  hsl0 : ∀ x < p.t.nc, p.t.slA x = 0
  hb0 : p.t.biasA 0 = 0
  hb1 : ∀ j < p.t.J, j ≠ 0 → p.t.biasA j = 1
  hch0 : ∀ x < p.t.nc, p.t.chA 0 x = 1
  hch1 : ∀ j < p.t.J, ∀ x < p.t.nc, -1 ≤ p.t.chA j x ∧ p.t.chA j x ≤ 1
  hsrc : ∀ i < 6, (p.srcs.getD i []).length = p.t.J ∧
    ∀ j < p.t.J, ((p.srcs.getD i []).getD j (0, 0, 0)).1 = p.t.biasA j
  hsrc1 : p.srcs1.length = p.t.J ∧ ∀ j < p.t.J, (p.srcs1.getD j (0, 0, 0)).1 = p.t.biasA j
  ress : ∀ a < p.q, a.Coprime p.q → ∃ x < p.t.nc, p.t.res.getD x 0 = a
structure NdFactsU (p : ParamsU) (ws : List ChkU) : Prop where
  plan : PlanU p
  chks : ∀ w ∈ ws, ChkOK p w
  cover : ∀ x < p.t.nc, ∀ g < p.P.G, ∀ j < 2^16 - 5, p.P.st * g ≤ PagesQ9.gBase p.P g + j →
    ∃ w ∈ ws, w.g = g ∧ (∃ s < 6, w.xs.getD s 0 = x) ∧ w.off ≤ j ∧ j < w.off + (2^p.h - 5)
theorem cover_of16 {p : ParamsU} {ws : List ChkU} (hh : p.h = 16)
    (hc : ∀ x < p.t.nc, ∀ g < p.P.G, ∃ w ∈ ws, w.g = g ∧ w.off = 0 ∧ ∃ s < 6, w.xs.getD s 0 = x) :
    ∀ x < p.t.nc, ∀ g < p.P.G, ∀ j < 2^16 - 5, p.P.st * g ≤ PagesQ9.gBase p.P g + j →
      ∃ w ∈ ws, w.g = g ∧ (∃ s < 6, w.xs.getD s 0 = x) ∧ w.off ≤ j ∧ j < w.off + (2^p.h - 5) := by
  intro x hx g hg j hj _
  obtain ⟨w, hw, hwg, hwo, hs⟩ := hc x hx g hg
  refine ⟨w, hw, hwg, hs, ?_, ?_⟩
  · rw [hwo]
    exact Nat.zero_le j
  · rw [hwo, hh, Nat.zero_add]
    exact hj
theorem csG_getD (n1 gb : ℕ) (cs : List ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    [n1, cs.getD 0 0 + gb, cs.getD 1 0 + gb, cs.getD 2 0 + gb, cs.getD 3 0 + gb, cs.getD 4 0 + gb,
      cs.getD 5 0 + gb].getD (k - 1) 0 = if k = 1 then n1 else cs.getD (k - 2) 0 + gb := by
  interval_cases k <;> rfl
theorem bsG_getD (a0 : ℕ) (bss : List ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    [a0, bss.getD 0 0, bss.getD 1 0, bss.getD 2 0, bss.getD 3 0, bss.getD 4 0, bss.getD 5 0].getD (k - 1) 0 =
      if k = 1 then a0 else bss.getD (k - 2) 0 := by
  interval_cases k <;> rfl
theorem foldsG_getD (TW w nW gb : ℕ) (cs : List ℕ) (srcs1 : List (ℕ × ℕ × ℕ))
    (srcs : List (List (ℕ × ℕ × ℕ))) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    [Pilot.NodesL.foldsOf TW w 0 srcs1,
      Pilot.NodesL.foldsAt TW w nW (cs.getD 0 0) gb (srcs.getD 0 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 1 0) gb (srcs.getD 1 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 2 0) gb (srcs.getD 2 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 3 0) gb (srcs.getD 3 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 4 0) gb (srcs.getD 4 []),
      Pilot.NodesL.foldsAt TW w nW (cs.getD 5 0) gb (srcs.getD 5 [])].getD (k - 1) [] =
      if k = 1 then Pilot.NodesL.foldsOf TW w 0 srcs1
      else Pilot.NodesL.foldsAt TW w nW (cs.getD (k - 2) 0) gb (srcs.getD (k - 2) []) := by
  interval_cases k <;> rfl
theorem foldsAt_getD {TW w nW c m : ℕ} {srcs : List (ℕ × ℕ × ℕ)} {j : ℕ} (hj : j < srcs.length) :
    (Pilot.NodesL.foldsAt TW w nW c m srcs).getD j (0, 0) =
      (if (srcs.getD j (0, 0, 0)).1 = 0 then
        Pilot.NodesL.foldAtT TW nW c m (Pilot.NodesU.fld (TW * nW + 256) (srcs.getD j (0, 0, 0)).2.2
          (srcs.getD j (0, 0, 0)).2.1)
      else Pilot.NodesL.foldAtC w nW c m (Pilot.NodesU.fld (w * nW + 768) (srcs.getD j (0, 0, 0)).2.2
          (srcs.getD j (0, 0, 0)).2.1)) := by
  unfold Pilot.NodesL.foldsAt
  exact PagesL2.getD_map_lt _ (0, 0, 0) (0, 0) srcs j hj
def NodeSoundU (p : ParamsU) : Prop := PagesIfaceQ.O3box p.q p.P p.M p.tlW p.thW
theorem lowCert_of_o3 {p : ParamsU} {D : ℕ} (hq : p.q ∈ LogShort.L25) (hR : 0 < p.P.R) (lc : LongCert p.q D)
    (h1 : PagesQ9.O1 p.P) (h2 : PagesIfaceQ.O2q p.q p.P D p.tlW p.thW) (h3 : NodeSoundU p) : LowCert p.q :=
  PagesIfaceQ.lowCertQ hq hR lc (PagesIfaceQ.cellsOK_planQ p.q p.P p.M D p.tlW p.thW h1 h2 h3)
end CutSound.BridgeU
end
end
section
noncomputable section
namespace CutSound.ULink
open Finset
def slot0 (G : Type*) [CommGroup G] : LinkG.Slot G 1 := ⟨fun _ => 0, fun _ => Nat.zero_lt_one, fun _ _ => rfl⟩
def ub (a0 k : ℕ) : ℕ := if k = 5 ∨ k = 7 then k * a0 - 1 else k * a0
theorem ub_le (a0 k : ℕ) : ub a0 k ≤ k * a0 := by
  unfold ub
  split_ifs
  · exact Nat.sub_le _ _
  · exact le_refl _
theorem ub_eq (a0 : ℕ) : ub a0 2 = 2 * a0 ∧ ub a0 3 = 3 * a0 ∧ ub a0 4 = 4 * a0 ∧ ub a0 5 = 5 * a0 - 1 ∧
    ub a0 6 = 6 * a0 ∧ ub a0 7 = 7 * a0 - 1 := by
  unfold ub
  exact ⟨if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl), if_neg (by omega),
    if_pos (Or.inr rfl)⟩
theorem lsZ_tp (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (a b : ℕ → ℕ → ℤ) (c L : ℕ) :
    ChainUW.lsZ (UBox.tp r T a b c) L = UBox.tp r T a (ChainBW.lsB b) c L := by
  show (if 1 ≤ L then ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * ChainUW.cv (a i) (b i2) (L - 1) else 0) =
    ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * ChainUW.cv (a i) (ChainUW.lsZ (b i2)) L
  simp only [UBox.cv_lsZ, ChainUW.lsZ]
  by_cases h : 1 ≤ L
  · simp only [if_pos h]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
def pj (c : G → ℤ) (F : G → ℕ → ℕ) (b : ℕ) : ℤ := ∑ y : G, c y * (F y b : ℤ)
theorem pj_prjc (c : G → ℤ) (F : G → ℕ → ℕ) (b : ℕ) : pj c F b = LinkG.prjc (slot0 G) c F b 0 := by
  show ∑ y : G, c y * (F y b : ℤ) = ∑ y ∈ Finset.univ.filter (fun y : G => (slot0 G).sl y = 0), c y * (F y b : ℤ)
  have e : Finset.univ.filter (fun y : G => (slot0 G).sl y = 0) = Finset.univ :=
    Finset.filter_true_of_mem fun y _ => rfl
  rw [e]
def MulT (r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) (χ : ℕ → G → ℤ) : Prop :=
  ∀ c < r, ∀ y z : G, χ c (y * z) = ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * (χ i y * χ i2 z)
theorem swap4 (n : ℕ) (X : G → G → ℕ → ℕ → ℤ) :
    ∑ y : G, ∑ z : G, ∑ i ∈ range n, ∑ i2 ∈ range n, X y z i i2 =
      ∑ i ∈ range n, ∑ i2 ∈ range n, ∑ y : G, ∑ z : G, X y z i i2 := by
  calc ∑ y : G, ∑ z : G, ∑ i ∈ range n, ∑ i2 ∈ range n, X y z i i2
      = ∑ y : G, ∑ i ∈ range n, ∑ z : G, ∑ i2 ∈ range n, X y z i i2 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ i ∈ range n, ∑ y : G, ∑ z : G, ∑ i2 ∈ range n, X y z i i2 := Finset.sum_comm
    _ = ∑ i ∈ range n, ∑ y : G, ∑ i2 ∈ range n, ∑ z : G, X y z i i2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ i ∈ range n, ∑ i2 ∈ range n, ∑ y : G, ∑ z : G, X y z i i2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
theorem bil (n : ℕ) (T' : ℕ → ℕ → ℤ) (α β : ℕ → G → ℤ) (f g : G → ℤ) :
    ∑ y : G, ∑ z : G, (∑ i ∈ range n, ∑ i2 ∈ range n, T' i i2 * (α i y * β i2 z)) * (f y * g z) =
      ∑ i ∈ range n, ∑ i2 ∈ range n, T' i i2 * ((∑ y : G, α i y * f y) * (∑ z : G, β i2 z * g z)) := by
  have e1 : ∀ y z, (∑ i ∈ range n, ∑ i2 ∈ range n, T' i i2 * (α i y * β i2 z)) * (f y * g z) =
      ∑ i ∈ range n, ∑ i2 ∈ range n, T' i i2 * (α i y * f y * (β i2 z * g z)) := by
    intro y z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    ring
  have e2 : ∀ i i2, T' i i2 * ((∑ y : G, α i y * f y) * (∑ z : G, β i2 z * g z)) =
      ∑ y : G, ∑ z : G, T' i i2 * (α i y * f y * (β i2 z * g z)) := by
    intro i i2
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  simp only [e1, e2]
  exact swap4 n (fun y z i i2 => T' i i2 * (α i y * f y * (β i2 z * g z)))
theorem pj_cconv {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {χ : ℕ → G → ℤ} (hχ : MulT r T χ) {c : ℕ} (hc : c < r)
    (F H : G → ℕ → ℕ) (b : ℕ) :
    pj (χ c) (PairTree.cconv F H) b =
      ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * ChainUW.cv (pj (χ i) F) (pj (χ i2) H) b := by
  rw [pj_prjc, LinkG.prjc_cconv]
  have e1 : ∀ p : ℕ × ℕ, ∑ y : G, ∑ z : G,
      (if (slot0 G).sl (y * z) = 0 then χ c (y * z) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) =
      ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * (pj (χ i) F p.1 * pj (χ i2) H p.2) := by
    intro p
    have e2 : ∀ y z : G,
        (if (slot0 G).sl (y * z) = 0 then χ c (y * z) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) =
        (∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * (χ i y * χ i2 z)) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) := by
      intro y z
      have hsl : (slot0 G).sl (y * z) = 0 := rfl
      rw [if_pos hsl, hχ c hc y z]
    simp only [e2]
    exact bil r (fun i i2 => T i i2 c) χ χ (fun y => (F y p.1 : ℤ)) (fun z => (H z p.2 : ℤ))
  refine (Finset.sum_congr rfl fun p _ => e1 p).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i2 _ => ?_
  rw [← Finset.mul_sum]
  rfl
def Rp (r : ℕ) (χ : ℕ → G → ℤ) (X : ℕ → ℕ → ℤ) (F : G → ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ c < r, ∀ L, X c L = pj (χ c) F (b + L)
theorem rp_base {r : ℕ} {χ : ℕ → G → ℤ} {X : ℕ → ℕ → ℤ} {F : G → ℕ → ℕ} {b b' : ℕ} (h : Rp r χ X F b)
    (e : b = b') : Rp r χ X F b' := by
  subst e
  exact h
theorem pj_congr {c : G → ℤ} {K K' : G → ℕ → ℕ} {b b' : ℕ} (h : ∀ y, K y b = K' y b') :
    pj c K b = pj c K' b' := by
  unfold pj
  exact Finset.sum_congr rfl fun y _ => by rw [h y]
theorem pj_zero {c : G → ℤ} {F : G → ℕ → ℕ} {j : ℕ} (h : ∀ y, F y j = 0) : pj c F j = 0 := by
  unfold pj
  exact Finset.sum_eq_zero fun y _ => by rw [h y]; simp
theorem pj_add' {c : G → ℤ} {K F H : G → ℕ → ℕ} {b : ℕ} (hK : ∀ y, K y b = F y b + H y b) :
    pj c K b = pj c F b + pj c H b := by
  unfold pj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hK y]
  push_cast
  ring
theorem prod_rep {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {χ : ℕ → G → ℤ} (hχ : MulT r T χ) {X Y : ℕ → ℕ → ℤ}
    {F H K : G → ℕ → ℕ} {bF bH : ℕ} (hK : ∀ x i, K x i = PairTree.cconv F H x i) (hX : Rp r χ X F bF)
    (hY : Rp r χ Y H bH) (lF : LinkG.Low F bF) (lH : LinkG.Low H bH) : Rp r χ (UBox.tp r T X Y) K (bF + bH) := by
  intro c hc L
  rw [pj_congr (K := K) (K' := PairTree.cconv F H) (b := bF + bH + L) (b' := bF + bH + L) (fun x => hK x _),
    pj_cconv hχ hc F H]
  show ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * ChainUW.cv (X i) (Y i2) L = _
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i2 hi2 => ?_
  have ex : X i = fun l => pj (χ i) F (bF + l) := funext (hX i (Finset.mem_range.mp hi))
  have ey : Y i2 = fun l => pj (χ i2) H (bH + l) := funext (hY i2 (Finset.mem_range.mp hi2))
  rw [ex, ey]
  congr 1
  exact (LinkG.adshift2 (fun j1 j2 => pj (χ i) F j1 * pj (χ i2) H j2) bF bH L (fun j1 j2 h => by
    show pj (χ i) F j1 * pj (χ i2) H j2 = 0
    rcases h with h1 | h1
    · rw [pj_zero (fun y => lF j1 h1 y), zero_mul]
    · rw [pj_zero (fun y => lH j2 h1 y), mul_zero])).symm
theorem lsB_rep1 {r : ℕ} {χ : ℕ → G → ℤ} {X : ℕ → ℕ → ℤ} {F : G → ℕ → ℕ} {b : ℕ} (hX : Rp r χ X F b)
    (lF : LinkG.Low F b) (hb : 1 ≤ b) : Rp r χ (ChainBW.lsB X) (PairTree.lshift F) b := by
  intro c hc L
  have e1 : ∀ y, PairTree.lshift F y (b + L) = F y (b + L - 1) := fun y => if_pos (show 1 ≤ b + L by omega)
  rw [pj_congr (K := PairTree.lshift F) (K' := F) (b := b + L) (b' := b + L - 1) e1]
  show (if 1 ≤ L then X c (L - 1) else 0) = pj (χ c) F (b + L - 1)
  by_cases hL : 1 ≤ L
  · rw [if_pos hL, hX c hc (L - 1), show b + (L - 1) = b + L - 1 by omega]
  · rw [if_neg hL]
    exact (pj_zero (fun y => lF (b + L - 1) (by omega) y)).symm
theorem lsB_rep0 {r : ℕ} {χ : ℕ → G → ℤ} {X : ℕ → ℕ → ℤ} {F : G → ℕ → ℕ} {b : ℕ} (hX : Rp r χ X F b)
    (lF : LinkG.Low F b) (hb : 1 ≤ b) : Rp r χ (ChainBW.lsB X) F (b - 1) := by
  intro c hc L
  show (if 1 ≤ L then X c (L - 1) else 0) = pj (χ c) F (b - 1 + L)
  by_cases hL : 1 ≤ L
  · rw [if_pos hL, hX c hc (L - 1), show b + (L - 1) = b - 1 + L by omega]
  · rw [if_neg hL]
    exact (pj_zero (fun y => lF (b - 1 + L) (by omega) y)).symm
theorem tree_lowU {a0 : ℕ} {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ}
    (Tr : ChainLinkG.Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7) (l0 : LinkG.Low P0 a0) (lw : LinkG.Low W a0)
    (lr : LinkG.Low R1 a0) (la : LinkG.Low A a0) (lm : LinkG.Low Am a0) :
    LinkG.Low F2 (2 * a0) ∧ LinkG.Low F3 (3 * a0) ∧ LinkG.Low F4 (4 * a0) ∧ LinkG.Low F5 (5 * a0) ∧
      LinkG.Low F6 (6 * a0) ∧ LinkG.Low F7 (7 * a0) := by
  have lF2 : LinkG.Low F2 (2 * a0) := by
    intro j hj x
    have hj' : j < a0 + a0 := by omega
    rw [Tr.t2, LinkG.cconv_low l0 lw j hj' x,
      LinkG.cconv_low lr (ChainLinkG.low_mono (b' := a0) (LinkG.lshift_low lr) (by omega)) j hj' x, add_zero]
  have lF4 : LinkG.Low F4 (4 * a0) := fun j hj x => by
    rw [Tr.t4]
    exact LinkG.cconv_low lF2 lF2 j (by omega) x
  have lF5 : LinkG.Low F5 (5 * a0) := fun j hj x => by
    rw [Tr.t5]
    exact LinkG.cconv_low lF4 la j (by omega) x
  refine ⟨lF2, fun j hj x => ?_, lF4, lF5, fun j hj x => ?_, fun j hj x => ?_⟩
  · rw [Tr.t3]
    exact LinkG.cconv_low lF2 lm j (by omega) x
  · rw [Tr.t6]
    exact LinkG.cconv_low lF4 lF2 j (by omega) x
  · rw [Tr.t7]
    exact LinkG.cconv_low lF5 lF2 j (by omega) x
def oI (χ : ℕ → G → ℤ) (a0 : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) : ChainBW.BIn :=
  ⟨fun c l => pj (χ c) P0 (a0 + l), fun c l => pj (χ c) W (a0 + l), fun c l => pj (χ c) R1 (a0 + l),
   fun c l => pj (χ c) A (a0 + l), fun c l => pj (χ c) Am (a0 + l)⟩
set_option maxHeartbeats 1000000 in
theorem lev_link {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {χ : ℕ → G → ℤ} (hχ : MulT r T χ) {a0 : ℕ} (ha0 : 1 ≤ a0)
    {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (Tr : ChainLinkG.Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7)
    (l0 : LinkG.Low P0 a0) (lw : LinkG.Low W a0) (lr : LinkG.Low R1 a0) (la : LinkG.Low A a0)
    (lm : LinkG.Low Am a0) :
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 2) F2 (2 * a0) ∧
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 3) F3 (3 * a0) ∧
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 4) F4 (4 * a0) ∧
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 5) F5 (5 * a0 - 1) ∧
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 6) F6 (6 * a0) ∧
    Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) 7) F7 (7 * a0 - 1) := by
  obtain ⟨lF2, -, lF4, lF5, -, -⟩ := tree_lowU Tr l0 lw lr la lm
  have r0 : Rp r χ (oI χ a0 P0 W R1 A Am).u0 P0 a0 := fun _ _ _ => rfl
  have rwv : Rp r χ (oI χ a0 P0 W R1 A Am).uw W a0 := fun _ _ _ => rfl
  have rr : Rp r χ (oI χ a0 P0 W R1 A Am).ur R1 a0 := fun _ _ _ => rfl
  have ra : Rp r χ (oI χ a0 P0 W R1 A Am).ua A a0 := fun _ _ _ => rfl
  have rm : Rp r χ (oI χ a0 P0 W R1 A Am).um Am a0 := fun _ _ _ => rfl
  have rrs : Rp r χ (ChainBW.lsB (oI χ a0 P0 W R1 A Am).ur) (PairTree.lshift R1) a0 := lsB_rep1 rr lr ha0
  have ras : Rp r χ (ChainBW.lsB (oI χ a0 P0 W R1 A Am).ua) A (a0 - 1) := lsB_rep0 ra la ha0
  have h2a := prod_rep hχ (K := PairTree.cconv P0 W) (fun _ _ => rfl) r0 rwv l0 lw
  have h2b := prod_rep hχ (K := PairTree.cconv R1 (PairTree.lshift R1)) (fun _ _ => rfl) rr rrs lr
    (ChainLinkG.low_mono (LinkG.lshift_low lr) (by omega))
  have h2 : Rp r χ (UBox.lv2 r T (oI χ a0 P0 W R1 A Am)) F2 (2 * a0) := by
    intro c hc L
    show UBox.tp r T (oI χ a0 P0 W R1 A Am).u0 (oI χ a0 P0 W R1 A Am).uw c L +
      ChainUW.lsZ (UBox.tp r T (oI χ a0 P0 W R1 A Am).ur (oI χ a0 P0 W R1 A Am).ur c) L =
        pj (χ c) F2 (2 * a0 + L)
    rw [lsZ_tp, h2a c hc L, h2b c hc L, show 2 * a0 + L = a0 + a0 + L by omega,
      pj_add' (K := F2) (F := PairTree.cconv P0 W) (H := PairTree.cconv R1 (PairTree.lshift R1))
        (b := a0 + a0 + L) (fun x => Tr.t2 x _)]
  have h4 : Rp r χ (UBox.lv4 r T (oI χ a0 P0 W R1 A Am)) F4 (4 * a0) :=
    rp_base (prod_rep hχ Tr.t4 h2 h2 lF2 lF2) (by omega)
  have h5 : Rp r χ (UBox.lv5 r T (oI χ a0 P0 W R1 A Am)) F5 (5 * a0 - 1) :=
    rp_base (prod_rep hχ Tr.t5 h4 ras lF4 (ChainLinkG.low_mono la (by omega))) (by omega)
  have h3 : Rp r χ (UBox.tp r T (UBox.lv2 r T (oI χ a0 P0 W R1 A Am)) (oI χ a0 P0 W R1 A Am).um) F3 (3 * a0) :=
    rp_base (prod_rep hχ Tr.t3 h2 rm lF2 lm) (by omega)
  have h6 : Rp r χ (UBox.tp r T (UBox.lv4 r T (oI χ a0 P0 W R1 A Am)) (UBox.lv2 r T (oI χ a0 P0 W R1 A Am)))
      F6 (6 * a0) :=
    rp_base (prod_rep hχ Tr.t6 h4 h2 lF4 lF2) (by omega)
  have h7 : Rp r χ (UBox.tp r T (UBox.lv5 r T (oI χ a0 P0 W R1 A Am)) (UBox.lv2 r T (oI χ a0 P0 W R1 A Am)))
      F7 (7 * a0 - 1) :=
    rp_base (prod_rep hχ Tr.t7 h5 h2 (ChainLinkG.low_mono lF5 (by omega)) lF2) (by omega)
  exact ⟨h2, h3, h4, h5, h6, h7⟩
theorem lev_linkU {r : ℕ} {T : ℕ → ℕ → ℕ → ℤ} {χ : ℕ → G → ℤ} (hχ : MulT r T χ) {a0 : ℕ} (ha0 : 1 ≤ a0)
    {P0 W R1 A Am : G → ℕ → ℕ} {F : ℕ → G → ℕ → ℕ}
    (Tr : ChainLinkG.Tree P0 W R1 A Am (F 2) (F 3) (F 4) (F 5) (F 6) (F 7))
    (l0 : LinkG.Low P0 a0) (lw : LinkG.Low W a0) (lr : LinkG.Low R1 a0) (la : LinkG.Low A a0)
    (lm : LinkG.Low Am a0) :
    ∀ i < 6, Rp r χ (UBox.lev r T (oI χ a0 P0 W R1 A Am) (i + 2)) (F (i + 2)) (ub a0 (i + 2)) := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := lev_link hχ ha0 Tr l0 lw lr la lm
  obtain ⟨e2, e3, e4, e5, e6, e7⟩ := ub_eq a0
  intro i hi
  interval_cases i
  · exact rp_base h2 e2.symm
  · exact rp_base h3 e3.symm
  · exact rp_base h4 e4.symm
  · exact rp_base h5 e5.symm
  · exact rp_base h6 e6.symm
  · exact rp_base h7 e7.symm
end Gen
def sumR (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumR f n + f n
theorem sumR_eq (f : ℕ → ℤ) : ∀ n, sumR f n = ∑ i ∈ range n, f i
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq f n, Finset.sum_range_succ]
def mulTB (t : Pilot.NodesL.Tab) (q j0 r : ℕ) (T : ℕ → ℕ → ℕ → ℤ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun a => Pilot.NodesL.allBelow t.nc (fun b => Pilot.NodesL.allBelow r (fun c =>
    decide (t.chA (j0 + c) (ClassQ.mulIx t q a b) =
      sumR (fun i => sumR (fun i2 => T i i2 c * (t.chA (j0 + i) a * t.chA (j0 + i2) b)) r) r))))
section Tab
variable {q : ℕ} [NeZero q]
theorem mulT_of {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {j0 r : ℕ} {T : ℕ → ℕ → ℕ → ℤ}
    (hM : mulTB t q j0 r T = true) : MulT r T (fun c (u : (ZMod q)ˣ) => ClassQ.chq t (j0 + c) u) := by
  intro c hc y z
  unfold mulTB at hM
  simp only [ClassQ.allBelow_iff, decide_eq_true_eq] at hM
  have h := hM (ClassQ.ixq t y) (ClassQ.ix_spec hR y).1 (ClassQ.ixq t z) (ClassQ.ix_spec hR z).1 c hc
  show ClassQ.chq t (j0 + c) (y * z) =
    ∑ i ∈ range r, ∑ i2 ∈ range r, T i i2 c * (ClassQ.chq t (j0 + i) y * ClassQ.chq t (j0 + i2) z)
  rw [ClassQ.chq_mul hR, h, sumR_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumR_eq]
  rfl
theorem kq_ix {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (u : (ZMod q)ˣ) :
    ClassQ.kq q (t.res.getD (ClassQ.ixq t u) 0) = u := by
  apply Units.ext
  rw [(ClassQ.ix_spec hR u).2, ClassQ.kq_val (ZMod.val_coe_unit_coprime u)]
  exact ZMod.natCast_zmod_val _
theorem sum_units {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) (g : (ZMod q)ˣ → ℤ) :
    ∑ u : (ZMod q)ˣ, g u = ∑ x ∈ range t.nc, g (ClassQ.kq q (t.res.getD x 0)) := by
  refine Finset.sum_nbij' (fun u => ClassQ.ixq t u) (fun x => ClassQ.kq q (t.res.getD x 0)) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (ClassQ.ix_spec hR u).1
  · intro x _
    exact Finset.mem_univ _
  · intro u _
    exact kq_ix hR u
  · intro x hx
    exact ClassQ.ix_res hR (Finset.mem_range.mp hx)
  · intro u _
    show g u = g (ClassQ.kq q (t.res.getD (ClassQ.ixq t u) 0))
    rw [kq_ix hR u]
end Tab
theorem cU_Fk {p : BridgeU.ParamsU} (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true) {x : ℕ}
    (hx : x < p.t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (b : ℕ) :
    BridgeU.cU p x k b =
      ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap k (ClassQ.kq p.q (p.t.res.getD x 0)) b := by
  have hco := ((ClassQ.resB_spec hR).2 x hx).2.1
  unfold BridgeU.cU PagesL4.gq
  rw [if_pos ⟨hk1, hk7⟩, ClassQ.cnt_kq hq _ hco]
  rfl
theorem dU_pj {p : BridgeU.ParamsU} [NeZero p.q] (hq : p.q ∣ LogShort.wheel) (hR : ClassQ.resB p.t p.q = true)
    {j k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (L : ℕ) :
    BridgeU.dU p j k L =
      pj (ClassQ.chq p.t j) (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap k) (BridgeU.baseU p k + L) := by
  unfold BridgeU.dU pj
  rw [sum_units hR]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [cU_Fk hq hR hx' hk1 hk7]
  unfold ClassQ.chq
  rw [ClassQ.ix_res hR hx']
def chiQ (p : BridgeU.ParamsU) (j0 : ℕ) : ℕ → (ZMod p.q)ˣ → ℤ := fun c u => ClassQ.chq p.t (j0 + c) u
def oIQ (p : BridgeU.ParamsU) [NeZero p.q] (χ : ℕ → (ZMod p.q)ˣ → ℤ) : ChainBW.BIn :=
  oI χ p.a0 (ChainLinkG.P0c (ClassQ.kq p.q) p.P.R Node.cap) (ChainLinkG.Wc (ClassQ.kq p.q) p.P.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq p.q) p.P.R Node.cap) (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq p.q) p.P.R p.M Node.cap)
set_option maxHeartbeats 1000000 in
theorem levQ {p : BridgeU.ParamsU} [NeZero p.q] (hq : p.q ∣ LogShort.wheel)
    (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0) {j0 r : ℕ} {T : ℕ → ℕ → ℕ → ℤ}
    (hM : MulT r T (chiQ p j0)) :
    ∀ i < 6, ∀ c < r, ∀ L, UBox.lev r T (oIQ p (chiQ p j0)) (i + 2) c L =
      pj (ClassQ.chq p.t (j0 + c)) (ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap (i + 2))
        (ub p.a0 (i + 2) + L) := by
  have Wn := OrdQD.owin_cov (κ := ClassQ.kq p.q) (M := p.M) hC
  have H := lev_linkU (G := (ZMod p.q)ˣ) (r := r) (T := T) (χ := chiQ p j0) hM ha0
    (P0 := ChainLinkG.P0c (ClassQ.kq p.q) p.P.R Node.cap) (W := ChainLinkG.Wc (ClassQ.kq p.q) p.P.R Node.cap)
    (R1 := ChainLinkG.R1c (ClassQ.kq p.q) p.P.R Node.cap)
    (A := ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap 1)
    (Am := ChainLinkG.Amc (ClassQ.kq p.q) p.P.R p.M Node.cap)
    (F := ChainLinkG.Fk (ClassQ.kq p.q) p.P.R p.M Node.cap)
    (ChainLinkG.treeQ (ClassQ.kq p.q) (ClassQ.kq_mul hq) p.P.R p.M Node.cap) Wn.l0 Wn.lw Wn.lr Wn.la Wn.lm
  intro i hi c hc L
  exact H i hi c hc L
theorem ordU (p : BridgeU.ParamsU) (i : ℕ) : BridgeU.baseU p (i + 2) = p.bss.getD i 0 ∧
    BridgeU.lenU p (i + 2) = p.ms.getD i 0 ∧ BridgeU.cU0 p (i + 2) = p.cs.getD i 0 ∧
    BridgeU.nWU p (i + 2) = p.nW ∧ ∀ j, BridgeU.srcU p (i + 2) j = (p.srcs.getD i []).getD j (0, 0, 0) := by
  have h : i + 2 ≠ 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, fun j => ?_⟩
  · unfold BridgeU.baseU
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold BridgeU.lenU
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold BridgeU.cU0
    rw [if_neg h, Nat.add_sub_cancel]
  · unfold BridgeU.nWU
    rw [if_neg h]
  · unfold BridgeU.srcU
    rw [if_neg h, Nat.add_sub_cancel]
theorem fldU_C {p : BridgeU.ParamsU} {i j X e : ℕ} (hs : (p.srcs.getD i []).getD j (0, 0, 0) = (1, X, e)) :
    BridgeU.fldU p (i + 2) j = Pilot.NodesU.fld (p.w * p.nW + 768) e X := by
  obtain ⟨-, -, -, hnw, hsrc⟩ := ordU p i
  unfold BridgeU.fldU
  rw [hsrc j, hs, hnw]
  try rfl
theorem recU_C {p : BridgeU.ParamsU} {i j V : ℕ} (hb : p.t.biasA j ≠ 0) :
    BridgeU.recU p (i + 2) j V = Pilot.NodesU.recC p.w p.nW (p.cs.getD i 0) (p.ms.getD i 0) V := by
  obtain ⟨-, hlen, hc0, hnw, -⟩ := ordU p i
  unfold BridgeU.recU
  rw [if_neg hb, hnw, hc0, hlen]
set_option maxHeartbeats 1000000 in
theorem srcOK_box {p : BridgeU.ParamsU} [NeZero p.q] (hq : p.q ∣ LogShort.wheel)
    (hR : ClassQ.resB p.t p.q = true) (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1) (ha0 : 1 ≤ p.a0)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ub p.a0 (i + 2)) {j0 r : ℕ} {T : ℕ → ℕ → ℕ → ℤ}
    (hM : MulT r T (chiQ p j0)) {X : ℕ} {cs ms mk : List ℕ}
    (hB : UBox.BoxOut p.w p.nW r T cs ms mk (oIQ p (chiQ p j0)) X)
    (hcs : ∀ i < 6, ∀ c < r, cs.getD (r * i + c) 0 = p.cs.getD i 0)
    (hms : ∀ i < 6, ∀ c < r, ms.getD (r * i + c) 0 = p.ms.getD i 0)
    (hmk : ∀ i < 6, mk.getD i 0 = p.ms.getD i 0)
    (hsrc : ∀ i < 6, ∀ c < r, (p.srcs.getD i []).getD (j0 + c) (0, 0, 0) = (1, X, r * i + c))
    (hb : ∀ c < r, p.t.biasA (j0 + c) ≠ 0) :
    ∀ i < 6, ∀ c < r, BridgeU.SrcOK p (i + 2) (j0 + c) := by
  have hL := levQ hq hC ha0 hM
  intro i hi c hc
  obtain ⟨V, hf, hrep⟩ := hB i hi c hc
  obtain ⟨hbs', hlen, -, -, -⟩ := ordU p i
  refine ⟨V, ?_, fun h0 => absurd h0 (hb c hc), fun _ => ?_⟩
  · rw [fldU_C (hsrc i hi c hc), recU_C (hb c hc), hf, hcs i hi c hc, hms i hi c hc]
  · rw [hlen, ← hmk i hi]
    refine ChainUW.rep_congr hrep fun L _ => ?_
    rw [dU_pj (k := i + 2) hq hR (by omega) (by omega), hbs', hbs i hi]
    exact hL i hi c hc L
theorem cntOK_of {p : BridgeU.ParamsU} [NeZero p.q] (hq : p.q ∣ LogShort.wheel)
    (hR : ClassQ.resB p.t p.q = true) (hC : OrdQD.Cov p.P.R Node.cap p.a0 p.n1)
    (hbs : ∀ i < 6, p.bss.getD i 0 = ub p.a0 (i + 2)) : BridgeU.CntOK p := by
  have Wn := OrdQD.owin_cov (κ := ClassQ.kq p.q) (M := p.M) hC
  obtain ⟨l2, l3, l4, l5, l6, l7⟩ := tree_lowU
    (ChainLinkG.treeQ (ClassQ.kq p.q) (ClassQ.kq_mul hq) p.P.R p.M Node.cap) Wn.l0 Wn.lw Wn.lr Wn.la Wn.lm
  refine ⟨fun k hk1 hk7 x hx b hb => ?_, fun x hx b hb => ?_⟩
  · rw [cU_Fk hq hR hx hk1 hk7]
    by_cases h1 : k = 1
    · subst h1
      exact Wn.la b hb _
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      have hi : i < 6 := by omega
      obtain ⟨hbs', -, -, -, -⟩ := ordU p i
      rw [hbs', hbs i hi] at hb
      have hb' : b < (i + 2) * p.a0 := lt_of_lt_of_le hb (ub_le p.a0 (i + 2))
      interval_cases i
      · exact l2 b hb' _
      · exact l3 b hb' _
      · exact l4 b hb' _
      · exact l5 b hb' _
      · exact l6 b hb' _
      · exact l7 b hb' _
  · rw [cU_Fk (k := 1) hq hR hx le_rfl (by norm_num)]
    exact OrdQD.fa_out hC (Or.inr hb) _
end CutSound.ULink
end
end
section
namespace CutSound.LinQGT85
def kd : List ℕ := [0, 1, 2, 5, 1, 2, 5, 0]
def tr : List ℤ := [1, -1, 1, -1, 1, 1, -1, 1]
def ti : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0]
def gs : List ℕ := [2, 1]
def pa : List ℕ := [32, 0, 0, 1, 2, 34, 3, 2, 36, 4, 37, 5, 6, 7, 38, 39, 8, 40, 9, 10, 7, 11, 42, 43, 12, 44, 13, 45, 14, 46, 47, 15, 48, 16, 17, 49, 18, 54, 19, 51, 20, 21, 52, 22, 53, 54, 37, 55, 24, 25, 56, 57, 58, 26, 60, 27, 28, 60, 29, 61, 20, 30, 63, 31]
def pg : List ℕ := [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
def dp : List ℕ := [7, 0, 0, 1, 1, 6, 2, 1, 5, 2, 6, 7, 3, 2, 9, 7, 6, 4, 3, 7, 2, 8, 11, 13, 4, 6, 3, 6, 10, 7, 9, 8, 6, 7, 5, 8, 4, 5, 8, 6, 3, 9, 10, 12, 5, 5, 6, 8, 5, 7, 12, 5, 9, 4, 4, 7, 11, 4, 8, 11, 3, 10, 10, 9]
def dvd : 85 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t85 85 = true := by decide +kernel
def gen : MulGenT.genBT Pilot.LinT.t85 85 8 kd tr ti gs pa pg dp = true := by decide +kernel
def mul : LaneQT.mulBT Pilot.LinT.t85 85 8 kd tr ti = true := MulGenT.mulBT_of_gen res gen
def kds : ∀ j < Pilot.LinT.t85.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)) := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t85 kd = true := by decide +kernel
end CutSound.LinQGT85
end
