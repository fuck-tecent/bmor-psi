import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
section
noncomputable section
namespace CutSound.SplitRec55
theorem tJ : Pilot.Check95.p55.t.J = 8 := by decide
theorem enW : Pilot.Nd55.pP.nW = 96486 := rfl
theorem ehs : Pilot.Check95.p55.hs = 5 := rfl
theorem ob0 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 0 [] = (Pilot.Q55.wr 1).A ::
    SplitRec.obG 5 29 25 81 29 939033 781439 623845 466252 308657 151064 939034 781441 623848 466256 308662 151070
      (Pilot.Q55.wr 1) (Pilot.Q55.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 1 [] = (Pilot.Q55.wr 7).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)) := rfl
theorem ob2 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 2 [] = (Pilot.Q55.wr 8).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8)) := rfl
theorem ob3 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 3 [] = (Pilot.Q55.wr 4).A ::
    SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 false true true (Pilot.Q55.wr 4) := rfl
theorem ob4 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 4 [] = (Pilot.Q55.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 5 [] = (Pilot.Q55.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6)) := rfl
theorem ob6 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 6 [] = (Pilot.Q55.wr 2).A ::
    SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 true false true (Pilot.Q55.wr 2) := rfl
theorem ob7 : (Pilot.Check95.p55.outs Pilot.Q55.o55).getD 7 [] = (Pilot.Q55.wr 3).A ::
    SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 false false false (Pilot.Q55.wr 3) := rfl
theorem gx (i : ℕ) : Pilot.Nd55.XsP.getD i 0 = [Pilot.Nd55.xGra.val, Pilot.Nd55.xGrb.val, Pilot.Nd55.xR1L2v.val,
    Pilot.Nd55.xR1L3.val, Pilot.Nd55.xR1L45v.val, Pilot.Nd55.xR1L67.val, Pilot.Nd55.xR2L2v.val, Pilot.Nd55.xR2L3.val,
    Pilot.Nd55.xR2L45v.val, Pilot.Nd55.xR2L67.val, Pilot.Nd55.xR3L2v.val, Pilot.Nd55.xR3L3.val,
    Pilot.Nd55.xR3L45v.val, Pilot.Nd55.xR3L67.val, Pilot.Nd55.xC4L2x.val, Pilot.Nd55.xC4L3r.val,
    Pilot.Nd55.xC4L3i.val, Pilot.Nd55.xC4L4rv.val, Pilot.Nd55.xC4L4iv.val, Pilot.Nd55.xC4L5rv.val,
    Pilot.Nd55.xC4L5iv.val, Pilot.Nd55.xC4L67.val, Pilot.Nd55.xC5L2x.val, Pilot.Nd55.xC5L3r.val,
    Pilot.Nd55.xC5L3i.val, Pilot.Nd55.xC5L4rv.val, Pilot.Nd55.xC5L4iv.val, Pilot.Nd55.xC5L5rv.val,
    Pilot.Nd55.xC5L5iv.val, Pilot.Nd55.xC5L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd55.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd55.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd55.pP Pilot.Nd55.XsP k j = Pilot.NodesU.fld (270 * 96486 + 256 * 5) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd55.pP.E1 b (Pilot.Nd55.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd55.pP.E1 = 270 * 96486 + 256 * 5 from rfl]
theorem top55 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) {j L : ℕ} (hj : j < 8)
    (hL : Pilot.Check95.p55.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p55 Pilot.Q55.o55 j (i + 2) < 2 ^ (L * (Pilot.Nd55.pP.cs.getD i 0 + 96486)) := by
  have hj' : j < Pilot.LinT.t55.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj8 : j < 8) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (270 * 96486 + 256 * 5) i v = NdRecG.recC 270 5 27 96486 Cc c X)
    (hc : c = Pilot.Nd55.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p55 Pilot.Q55.o55 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd55.pP Pilot.Nd55.XsP k j = Pilot.NodesU.fld (270 * 96486 + 256 * 5) i v) :
    NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k j := by
  have hj' : j < Pilot.LinT.t55.J := by
    rw [← C.ht, tJ]
    exact hj8
  have hlb : Pilot.Check95.p55.lb.getD j 0 = 270 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p55.w.getD j 0 = 27 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd55.pP.lay.getD j (0, 0) = (Pilot.Check95.p55.hs * 27, 27) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 270) (w := 27) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (290 * 96486 + 256 * 5) i v = NdRecG.recC 290 5 29 96486 Cc c X)
    (hc : c = Pilot.Nd55.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p55 Pilot.Q55.o55 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd55.pP Pilot.Nd55.XsP k 0 =
      Pilot.NodesPK.reG 290 270 5 29 96486 17 (Pilot.NodesU.fld (290 * 96486 + 256 * 5) i v)) :
    NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 290) (L2 := 270) (wG := 29) (dd := 17) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd55.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p55 Pilot.Q55.o55 0 (i + 2)) :
    Pilot.NodesPK.reG 290 270 5 29 96486 17 (NdRecG.recC 290 5 29 96486 Cc (Pilot.Nd55.pP.cs.getD i 0) X) <
      2 ^ (270 * 96486 + 256 * 5) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 290) (L2 := 270) (wG := 29) (dd := 17) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 5 29 25 81 29 939033 781439 623845 466252 308657 151064 939034 781441 623848
      466256 308662 151070 (Pilot.Q55.wr 1) (Pilot.Q55.wr 0)).getD i 0 <
      2 ^ (290 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)) := fun i hi => by
    have h := top55 C hl (j := 0) (L := 290) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRec.recG (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xGa.property
    Pilot.Nd55.xGb.property Pilot.Nd55.kGa Pilot.Nd55.kGb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl htop
  have hlA : ∀ j < 2, Pilot.NodesPK.reG 290 270 5 29 96486 17
      (Pilot.NodesU.fld (290 * 96486 + 256 * 5) j (Pilot.CheckP.fldAt 0 55964440 Pilot.Nd55.xGa.val)) <
      2 ^ (270 * 96486 + 256 * 5) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g2
      rw [he]
      exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
    · obtain ⟨Cc, hC, he⟩ := g3
      rw [he]
      exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlB : ∀ j < 4, Pilot.NodesPK.reG 290 270 5 29 96486 17
      (Pilot.NodesU.fld (290 * 96486 + 256 * 5) j Pilot.Nd55.xGb.val) < 2 ^ (270 * 96486 + 256 * 5) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g4
      rw [he]
      exact regLt C hl (i := 2) (by norm_num) hC (SplitRec.xo_cons ob0 2).symm
    · obtain ⟨Cc, hC, he⟩ := g5
      rw [he]
      exact regLt C hl (i := 3) (by norm_num) hC (SplitRec.xo_cons ob0 3).symm
    · obtain ⟨Cc, hC, he⟩ := g6
      rw [he]
      exact regLt C hl (i := 4) (by norm_num) hC (SplitRec.xo_cons ob0 4).symm
    · obtain ⟨Cc, hC, he⟩ := g7
      rw [he]
      exact regLt C hl (i := 5) (by norm_num) hC (SplitRec.xo_cons ob0 5).symm
  intro k hk2 hk7
  interval_cases k
  · refine rpG C hl (by norm_num) (by norm_num) g2 rfl (SplitRec.xo_cons ob0 0).symm ?_
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd55.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 0 1 rfl ((gx 0).trans Pilot.Nd55.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 1 0 rfl ((gx 1).trans Pilot.Nd55.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 1 1 rfl ((gx 1).trans Pilot.Nd55.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 1 2 rfl ((gx 1).trans Pilot.Nd55.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 1 3 rfl ((gx 1).trans Pilot.Nd55.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec6 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 6 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 true false true
      (Pilot.Q55.wr 2)).getD i 0 < 2 ^ (270 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)) := fun i hi => by
    have h := top55 C hl (j := 6) (L := 270) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob6] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xR1L2.property
    Pilot.Nd55.xR1L3.property Pilot.Nd55.xR1L45.property Pilot.Nd55.xR1L67.property Pilot.Nd55.kR1L2
    Pilot.Nd55.kR1L3 Pilot.Nd55.kR1L45 Pilot.Nd55.kR1L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob6 0).symm
      (hK 2 6 2 0 rfl ((gx 2).trans Pilot.Nd55.xR1L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob6 1).symm
      (hK 3 6 3 0 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob6 2).symm
      (hK 4 6 4 0 rfl ((gx 4).trans Pilot.Nd55.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob6 3).symm
      (hK 5 6 4 1 rfl ((gx 4).trans Pilot.Nd55.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob6 4).symm
      (hK 6 6 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob6 5).symm
      (hK 7 6 5 1 rfl (gx 5))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec7 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 7 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 false false false
      (Pilot.Q55.wr 3)).getD i 0 < 2 ^ (270 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)) := fun i hi => by
    have h := top55 C hl (j := 7) (L := 270) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob7] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xR2L2.property
    Pilot.Nd55.xR2L3.property Pilot.Nd55.xR2L45.property Pilot.Nd55.xR2L67.property Pilot.Nd55.kR2L2
    Pilot.Nd55.kR2L3 Pilot.Nd55.kR2L45 Pilot.Nd55.kR2L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob7 0).symm
      (hK 2 7 6 0 rfl ((gx 6).trans Pilot.Nd55.xR2L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob7 1).symm
      (hK 3 7 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob7 2).symm
      (hK 4 7 8 0 rfl ((gx 8).trans Pilot.Nd55.xR2L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob7 3).symm
      (hK 5 7 8 1 rfl ((gx 8).trans Pilot.Nd55.xR2L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob7 4).symm
      (hK 6 7 9 0 rfl (gx 9))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob7 5).symm
      (hK 7 7 9 1 rfl (gx 9))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec3 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 3 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 27 939034 781441 623848 466256 308662 151070 false true true
      (Pilot.Q55.wr 4)).getD i 0 < 2 ^ (270 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)) := fun i hi => by
    have h := top55 C hl (j := 3) (L := 270) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob3] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xR3L2.property
    Pilot.Nd55.xR3L3.property Pilot.Nd55.xR3L45.property Pilot.Nd55.xR3L67.property Pilot.Nd55.kR3L2
    Pilot.Nd55.kR3L3 Pilot.Nd55.kR3L45 Pilot.Nd55.kR3L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob3 0).symm
      (hK 2 3 10 0 rfl ((gx 10).trans Pilot.Nd55.xR3L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob3 1).symm
      (hK 3 3 11 0 rfl (gx 11))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob3 2).symm
      (hK 4 3 12 0 rfl ((gx 12).trans Pilot.Nd55.xR3L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob3 3).symm
      (hK 5 3 12 1 rfl ((gx 12).trans Pilot.Nd55.xR3L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob3 4).symm
      (hK 6 3 13 0 rfl (gx 13))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob3 5).symm
      (hK 7 3 13 1 rfl (gx 13))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec12 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 1 ∧
      NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 2 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨false, false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 7) (Pilot.Q55.wr 8))
    (B := fun i => 2 ^ (270 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)))
    (fun i hi => by
      have h := top55 C hl (j := 1) (L := 270) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob1] at h
      exact h)
    (fun i hi => by
      have h := top55 C hl (j := 2) (L := 270) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecA.recCXc ChainCXS.tw00
    (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xC5PF012.property Pilot.Nd55.xC5PG012V.property
    Pilot.Nd55.xC5L2x.property Pilot.Nd55.xC5L3r.property Pilot.Nd55.xC5L3i.property Pilot.Nd55.xC5L4r.property
    Pilot.Nd55.xC5L4i.property Pilot.Nd55.xC5L5r.property Pilot.Nd55.xC5L5i.property Pilot.Nd55.xC5L67.property
    Pilot.Nd55.kC5PF012 Pilot.Nd55.kC5PG012V Pilot.Nd55.kC5L2x Pilot.Nd55.kC5L3r Pilot.Nd55.kC5L3i
    Pilot.Nd55.kC5L4r Pilot.Nd55.kC5L4i Pilot.Nd55.kC5L5r Pilot.Nd55.kC5L5i Pilot.Nd55.kC5L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob1 0)
      (hK 2 1 22 0 rfl (gx 22)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob2 0)
      (hK 2 2 22 1 rfl (gx 22))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob1 1)
      (hK 3 1 23 0 rfl (gx 23)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob2 1)
      (hK 3 2 24 0 rfl (gx 24))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob1 2)
      (hK 4 1 25 0 rfl ((gx 25).trans Pilot.Nd55.xC5L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob2 2)
      (hK 4 2 26 0 rfl ((gx 26).trans Pilot.Nd55.xC5L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob1 3)
      (hK 5 1 27 0 rfl ((gx 27).trans Pilot.Nd55.xC5L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob2 3)
      (hK 5 2 28 0 rfl ((gx 28).trans Pilot.Nd55.xC5L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob1 4)
      (hK 6 1 29 0 rfl (gx 29)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob2 4)
      (hK 6 2 29 1 rfl (gx 29))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob1 5)
      (hK 7 1 29 2 rfl (gx 29)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob2 5)
      (hK 7 2 29 3 rfl (gx 29))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec45 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 4 ∧
      NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k 5 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 5 27 939034 781441 623848 466256 308662 151070
      ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q55.wr 5) (Pilot.Q55.wr 6))
    (B := fun i => 2 ^ (270 * (Pilot.Nd55.pP.cs.getD i 0 + 96486)))
    (fun i hi => by
      have h := top55 C hl (j := 4) (L := 270) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
    (fun i hi => by
      have h := top55 C hl (j := 5) (L := 270) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob5] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecA.recCXc ChainCXS.tw00
    (CS6 := Pilot.Nd55.pP.cs) Pilot.Nd55.xC4PF012.property Pilot.Nd55.xC4PG012V.property
    Pilot.Nd55.xC4L2x.property Pilot.Nd55.xC4L3r.property Pilot.Nd55.xC4L3i.property Pilot.Nd55.xC4L4r.property
    Pilot.Nd55.xC4L4i.property Pilot.Nd55.xC4L5r.property Pilot.Nd55.xC4L5i.property Pilot.Nd55.xC4L67.property
    Pilot.Nd55.kC4PF012 Pilot.Nd55.kC4PG012V Pilot.Nd55.kC4L2x Pilot.Nd55.kC4L3r Pilot.Nd55.kC4L3i
    Pilot.Nd55.kC4L4r Pilot.Nd55.kC4L4i Pilot.Nd55.kC4L5r Pilot.Nd55.kC4L5i Pilot.Nd55.kC4L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob4 0)
      (hK 2 4 14 0 rfl (gx 14)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob5 0)
      (hK 2 5 14 1 rfl (gx 14))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob4 1)
      (hK 3 4 15 0 rfl (gx 15)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob5 1)
      (hK 3 5 16 0 rfl (gx 16))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob4 2)
      (hK 4 4 17 0 rfl ((gx 17).trans Pilot.Nd55.xC4L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob5 2)
      (hK 4 5 18 0 rfl ((gx 18).trans Pilot.Nd55.xC4L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob4 3)
      (hK 5 4 19 0 rfl ((gx 19).trans Pilot.Nd55.xC4L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob5 3)
      (hK 5 5 20 0 rfl ((gx 20).trans Pilot.Nd55.xC4L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob4 4)
      (hK 6 4 21 0 rfl (gx 21)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob5 4)
      (hK 6 5 21 1 rfl (gx 21))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob4 5)
      (hK 7 4 21 2 rfl (gx 21)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob5 5)
      (hK 7 5 21 3 rfl (gx 21))⟩
theorem hrec55 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t55.J,
        NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj8 : j < 8 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact (rec12 C hl k hk2 hk7).1
  · exact (rec12 C hl k hk2 hk7).2
  · exact rec3 C hl k hk2 hk7
  · exact (rec45 C hl k hk2 hk7).1
  · exact (rec45 C hl k hk2 hk7).2
  · exact rec6 C hl k hk2 hk7
  · exact rec7 C hl k hk2 hk7
end CutSound.SplitRec55
end
end
section
namespace CutSound.LowQ55F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P Kc KA) : LowCert 55 :=
  Inst55G.lowCert55 C (SplitRec55.hrec55 C)
    ⟨SplitB55.hG55, SplitB55.ok78, SplitB55.okA78, SplitB55.pos4, SplitB55.ok56, SplitB55.okA56, SplitB55.pos2,
     SplitB55.pos3⟩
theorem lowCert : LowCert 55 := lowCert_of Inst55N.C55
end CutSound.LowQ55F
end
section
noncomputable section
namespace CutSound.CompT
open Finset CutSound.PDesc
def tLev (h : ℕ) (kr ki : ChainLinkTA.Cf) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    ChainLinkCG.PLev :=
  let r2 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h n0 nw kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.P0re T.P0im T.Wre T.Wim l s +
    ChainLinkT.rmulT h nr (1 + nr) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.R1re T.R1im (Layout.lsh T.R1re)
      (Layout.lsh T.R1im) l s
  let i2 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h n0 nw ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.P0re T.P0im T.Wre T.Wim l s +
    ChainLinkT.rmulT h nr (1 + nr) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.R1re T.R1im (Layout.lsh T.R1re)
      (Layout.lsh T.R1im) l s
  let r4 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 m.m4 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r2 i2 r2 i2 l s
  let i4 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 m.m4 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r2 i2 r2 i2 l s
  let r5 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 (1 + na) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r4 i4 (Layout.lsh T.Are)
      (Layout.lsh T.Aim) l s
  let i5 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 (1 + na) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r4 i4 (Layout.lsh T.Are)
      (Layout.lsh T.Aim) l s
  { r2 := r2
    r3 := fun l s => ChainLinkT.rmulT h m.m2 nm kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r2 i2 T.Amre T.Amim l s
    r4 := r4
    r5 := r5
    r6 := fun l s => ChainLinkT.rmulT h m.m6 m.m6 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r4 i4 r2 i2 l s
    r7 := fun l s => ChainLinkT.rmulT h m.m7 m.m7 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r5 i5 r2 i2 l s
    i2 := i2
    i3 := fun l s => ChainLinkT.rmulT h m.m2 nm ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r2 i2 T.Amre T.Amim l s
    i4 := i4
    i5 := i5
    i6 := fun l s => ChainLinkT.rmulT h m.m6 m.m6 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r4 i4 r2 i2 l s
    i7 := fun l s => ChainLinkT.rmulT h m.m7 m.m7 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r5 i5 r2 i2 l s }
theorem tLev_atchain (h : ℕ) (kr ki : ChainLinkTA.Cf) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T (tLev h kr ki n0 nw nr na nm m T) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem atchain_unique {h : ℕ} {kr ki : ChainLinkTA.Cf} {n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT}
    {X Y : ChainLinkCG.PLev} (C1 : ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T X)
    (C2 : ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T Y) : X = Y := by
  have e2r : X.r2 = Y.r2 := funext fun l => funext fun s => (C1.r2 l s).trans (C2.r2 l s).symm
  have e2i : X.i2 = Y.i2 := funext fun l => funext fun s => (C1.i2 l s).trans (C2.i2 l s).symm
  have e3r : X.r3 = Y.r3 := funext fun l => funext fun s => by rw [C1.r3 l s, C2.r3 l s, e2r, e2i]
  have e3i : X.i3 = Y.i3 := funext fun l => funext fun s => by rw [C1.i3 l s, C2.i3 l s, e2r, e2i]
  have e4r : X.r4 = Y.r4 := funext fun l => funext fun s => by rw [C1.r4 l s, C2.r4 l s, e2r, e2i]
  have e4i : X.i4 = Y.i4 := funext fun l => funext fun s => by rw [C1.i4 l s, C2.i4 l s, e2r, e2i]
  have e5r : X.r5 = Y.r5 := funext fun l => funext fun s => by rw [C1.r5 l s, C2.r5 l s, e4r, e4i]
  have e5i : X.i5 = Y.i5 := funext fun l => funext fun s => by rw [C1.i5 l s, C2.i5 l s, e4r, e4i]
  have e6r : X.r6 = Y.r6 := funext fun l => funext fun s => by rw [C1.r6 l s, C2.r6 l s, e4r, e4i, e2r, e2i]
  have e6i : X.i6 = Y.i6 := funext fun l => funext fun s => by rw [C1.i6 l s, C2.i6 l s, e4r, e4i, e2r, e2i]
  have e7r : X.r7 = Y.r7 := funext fun l => funext fun s => by rw [C1.r7 l s, C2.r7 l s, e5r, e5i, e2r, e2i]
  have e7i : X.i7 = Y.i7 := funext fun l => funext fun s => by rw [C1.i7 l s, C2.i7 l s, e5r, e5i, e2r, e2i]
  cases X
  cases Y
  simp only [ChainLinkCG.PLev.mk.injEq]
  exact ⟨e2r, e3r, e4r, e5r, e6r, e7r, e2i, e3i, e4i, e5i, e6i, e7i⟩
def tPlan (h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT)
    (j : ℕ) : LaneQ.PIn :=
  ⟨T j, tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
    (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m (T j)⟩
theorem tPlan_ac (h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len)
    (T : ℕ → SokC.CT) (j : ℕ) :
    ChainLinkTA.ATChain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
      (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m
      (tPlan h kd tr ti n0 nw nr na nm m T j).T (tPlan h kd tr ti n0 nw nr na nm m T j).X :=
  tLev_atchain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
    (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m (T j)
def pPlanQT (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len) :
    ℕ → LaneQ.PIn :=
  tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ (LaneQT.slotQT t q h kd tr ti hR hM)
    (ClassQ.chq t j) (LaneQT.chi kd (ClassQ.chq (q := q) t) j) a0 (ChainLinkG.P0c (ClassQ.kq q) R B)
    (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1)
    (ChainLinkG.Amc (ClassQ.kq q) R M B))
theorem pPlanQT_ac (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len)
    (j : ℕ) :
    ChainLinkTA.ATChain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
      (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n (n + 1) n n (n + 1) m
      (pPlanQT t q h kd tr ti hR hM R M B a0 n m j).T (pPlanQT t q h kd tr ti hR hM R M B a0 n m j).X := by
  unfold pPlanQT
  exact tPlan_ac h kd tr ti n (n + 1) n n (n + 1) m _ j
section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabCT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} (hq : q ∣ LogShort.wheel)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (LaneQ.bsk a0 k)
      (LaneQ.mlk n m k)
      (fun j => LaneQ.compX h kd (fun j => OrdQD.irQ (LaneQT.slotQT t q h kd tr ti hR hM) (ClassQ.chq t j) a0 n
        (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
        (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B))
        (pPlanQT t q h kd tr ti hR hM R M B a0 n m) m j k) :=
  LaneQD.laneTabTD (IP := pPlanQT t q h kd tr ti hR hM R M B a0 n m) hq hR hM hK hF hR0 hlo hhi
    (fun _ _ _ => rfl) (fun j _ _ => pPlanQT_ac t q h kd tr ti hR hM R M B a0 n m j) ha0 o3 o4 o5 o6 o75 x hk1 hk7
end Tab
section Plan
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem compX_rT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (IP : ℕ → LaneQ.PIn) (m : ChainG.Len) {j : ℕ} (hk : kd.getD j 0 = 0) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am) IP m j =
      LaneQ.levR h (OrdQD.irQ S (ch j) a0 n P0 W R1 A Am) m := by
  unfold LaneQ.compX
  rw [if_pos hk]
theorem compX_oneT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ}
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j 1 l b = LinkG.prjc S (ch j) A (a0 + l) b := by
  unfold LaneQ.compX
  rcases hk with h0 | ⟨h0, h2⟩ | ⟨h2, hj, h5⟩
  · rw [if_pos h0]
    rfl
  · rw [if_neg h0, if_neg h2]
    rfl
  · rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_pos h2]
    show LinkG.prjc S (LaneQT.chi kd ch (j - 1)) A (a0 + l) b = _
    rw [LaneQT.chi_ne5 h5, Nat.sub_add_cancel hj]
theorem compX_reT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ} {kr ki : ChainLinkTA.Cf} (h0 : ¬ kd.getD j 0 = 0)
    (h2 : ¬ kd.getD j 0 = 2) (h5 : ¬ kd.getD j 0 = 5)
    (hkr : LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = kr)
    (hki : LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ki) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am,
        tLev h kr ki n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)⟩ := by
  unfold LaneQ.compX
  rw [if_neg h0, if_neg h2]
  show LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (LaneQT.cfi (kd.getD j 0) (tr.getD j 1)
      (ti.getD j 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am)⟩ = _
  rw [hkr, hki, LaneQT.chi_ne5 h5]
theorem compX_imT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {i j : ℕ} {kr ki : ChainLinkTA.Cf} (hij : j = i + 1)
    (hk : kd.getD j 0 = 2) (h5 : ¬ kd.getD i 0 = 5)
    (hkr : LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = kr)
    (hki : LaneQT.cfi (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = ki) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (ch (i + 1)) a0 P0 W R1 A Am,
        tLev h kr ki n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (ch (i + 1)) a0 P0 W R1 A Am)⟩ := by
  subst hij
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD (i + 1) 0 = 0) by omega), if_pos hk, Nat.add_sub_cancel]
  show LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (LaneQT.chi kd ch i) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0)) (LaneQT.cfi (kd.getD i 0) (tr.getD i 1)
      (ti.getD i 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (LaneQT.chi kd ch i) a0 P0 W R1 A Am)⟩ = _
  rw [hkr, hki, LaneQT.chi_ne5 h5]
theorem compX_r5T (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ} {t0 : ℤ} (hk : kd.getD j 0 = 5)
    (ht : tr.getD j 1 = t0) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (fun _ => 0) a0 P0 W R1 A Am,
        tLev h ⟨1, 0, 0, t0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
          (OrdQD.ctQ S (ch j) (fun _ => 0) a0 P0 W R1 A Am)⟩ := by
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_neg (show ¬ (kd.getD j 0 = 2) by omega)]
  show LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (LaneQT.cfi (kd.getD j 0) (tr.getD j 1)
      (ti.getD j 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am)⟩ = _
  rw [LaneQT.chi_5 hk, hk, LaneQT.cfr_5, LaneQT.cfi_5, ht]
end Plan
structure TabFactsT (q h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ) : Prop where
  res : ClassQ.resB t q = true
  mul : LaneQT.mulBT t q h kd tr ti = true
  kds : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))
  chk : DomQ.chB t kd = true
  orth : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
    (fun j x => t.kA j x.val)
  dvd : q ∣ LogShort.wheel
def dQT (q : ℕ) [NeZero q] (h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len) :
    ℕ → ℕ → ℕ → ℕ → ℤ :=
  LaneQ.compX h kd (fun j => OrdQD.irQ (LaneQT.slotQT t q h kd tr ti hR hM) (ClassQ.chq t j) a0 n
    (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
    (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B))
    (pPlanQT t q h kd tr ti hR hM R M B a0 n m) m
def dTT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : ℕ → ℕ → ℕ → ℕ → ℤ :=
  dQT q D.hs t kd tr ti TF.res TF.mul D.R D.M Node.cap D.a0 D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
abbrev gQDT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : ChainG.GIn :=
  DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
section Dig
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
theorem d_rT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} (hk : kd.getD j 0 = 0) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levR D.hs (OrdQD.irQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))
      ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b := by
  unfold dTT dQT
  exact congrFun (congrFun (congrFun (compX_rT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
    (pPlanQT t q D.hs kd tr ti TF.res TF.mul D.R D.M Node.cap D.a0 D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩)
    ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk) k) l) b
theorem d_oneT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ}
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    dTT q D t kd tr ti TF j 1 l b = LinkG.prjc (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b := by
  unfold dTT dQT pPlanQT
  exact compX_oneT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t) kd tr ti D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk l b
theorem d_reT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} {kr ki : ChainLinkTA.Cf} (h0 : ¬ kd.getD j 0 = 0)
    (h2 : ¬ kd.getD j 0 = 2) (h5 : ¬ kd.getD j 0 = 5)
    (hkr : LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = kr)
    (hki : LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ki) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      tLev D.hs kr ki D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_reT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ h0 h2 h5 hkr hki) k) l) b
theorem d_imT (TF : TabFactsT q D.hs t kd tr ti) {i : ℕ} {kr ki : ChainLinkTA.Cf} (hk : kd.getD (i + 1) 0 = 2)
    (h5 : ¬ kd.getD i 0 = 5) (hkr : LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = kr)
    (hki : LaneQT.cfi (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = ki) (k l b : ℕ) :
    dTT q D t kd tr ti TF (i + 1) k l b = LaneQ.levPi ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      tLev D.hs kr ki D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_imT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk h5 hkr hki) k)
    l) b
theorem d_r5T (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} {t0 : ℤ} (hk : kd.getD j 0 = 5)
    (ht : tr.getD j 1 = t0) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) (fun _ => 0) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      tLev D.hs ⟨1, 0, 0, t0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ D.n (D.n + 1) D.n D.n (D.n + 1)
        ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j) (fun _ => 0) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_r5T (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk ht) k) l) b
theorem d0_eqT (TF : TabFactsT q D.hs t kd tr ti) (hk0 : kd.getD 0 0 = 0) {k : ℕ} (h2 : 2 ≤ k) (h7 : k ≤ 7)
    (l b : ℕ) :
    dTT q D t kd tr ti TF 0 k l b =
      ((Out95G.gk D.hs (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) := by
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one TF.res TF.chk
  rw [d_rT TF hk0 k l b, BoxG.irQ_toS (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) hc1 D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)]
  exact congrFun (congrFun (BoxG.levR_gk D.hs (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k h2
    h7) l) b
end Dig
structure WordCtxT {α : Type*} (q : ℕ) (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (pm : List (List ℕ)) (ck : List (List (ℕ × ℕ × ℤ))) (cfg : S1DigQ.CfgT) (hh jj vv : α → ℕ) (R3 cap K : ℕ)
    (segs : List α) (hl ls : List ℕ) : Prop where
  TF : TabFactsT q D.hs t kd tr ti
  TC : PWordG.TabCtx q t pm ck cfg
  WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi
  C : PWordG.FineCtx hh jj vv q R3 cap D.a0 D.lo D.hi D.n K cfg segs hl ls
  hR3 : 3 * D.R = R3
  hcap : Node.cap + 1 = cap
  N : NumOK D
structure GInfoT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : Prop where
  GB : Out95G.GBd D.hs D.bG (gQDT q D t kd tr ti TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
  gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
    (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
    PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG
abbrev CRepT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) (c : (ZMod q)ˣ → ℤ) (s0 sw sr sa sm : Bool) (x : Pilot.Check95.WR) :
    Prop :=
  PWord95.CoordRep (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) D.w c D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem crep_ofT (W : WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) {j i pre F : ℕ}
    {s0 sw sr sa sm : Bool} {x : Pilot.Check95.WR}
    (hE : x = ⟨Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 0 1 s0 [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 1 1 sw [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 2 1 sr [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 3 1 sa [F],
      Pilot.WordsP.wordB D.hs D.w D.fs D.n D.lm D.p0 D.rt 4 1 sm [F]⟩)
    (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = D.w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = D.fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : SegQ.cfgWQ (cfg.take i) = pre)
    (hF : F = Pilot.WordsP.catS D.lb K (Pilot.WordsP.leavesH D.a0 pre D.hs D.w D.lo hl ls)) :
    CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm x :=
  BoxG.coord_wr hE (PWordG.coordW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC (fun _ => rfl) W.WC
    W.C W.hR3 W.hcap hj hpm hic hpt hpre W.N.hlb hF s0 sw sr sa sm)
theorem one_ltT (TF : TabFactsT q D.hs t kd tr ti)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    |dTT q D t kd tr ti TF j 1 l b| < 3 * 2 ^ D.fsG := by
  rw [d_oneT TF hk l b]
  have h1 := DomQ.prj_le (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (DomQ.chq_abs TF.res TF.chk hj)
    (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b
  have hs : ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) < 3 * 2 ^ D.fsG := by
    simp only [PArr.fk1_pa, Finset.sum_add_distrib]
    have a0 := gs 0 (by norm_num) l b
    have a1 := gs 1 (by norm_num) l b
    have a2 := gs 2 (by norm_num) l b
    omega
  have hs' : ((∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) : ℕ) : ℤ) < 3 * 2 ^ D.fsG := by
    exact_mod_cast hs
  exact lt_of_le_of_lt h1 hs'
theorem one_ltT' (TF : TabFactsT q D.hs t kd tr ti)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j w : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5))
    (h3 : 3 * 2 ^ D.fsG ≤ 2 ^ (w - 2)) (l b : ℕ) :
    |dTT q D t kd tr ti TF j 1 l b| < 2 ^ (w - 2) := by
  have e := one_ltT TF gs hj hk l b
  have h3' : ((3 * 2 ^ D.fsG : ℕ) : ℤ) ≤ ((2 ^ (w - 2) : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h3'
  exact lt_of_lt_of_le e h3'
set_option maxHeartbeats 4000000 in
theorem g_okT (W : WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) {us : List ℕ} (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    {i0 pre0 F0 FT : ℕ}
    (hO : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5
      D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)))
    (hE1 : o.getD 1 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 0 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 1 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 2 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 3 0 true [F0],
      Pilot.WordsP.wordB D.hs D.wG D.fsG D.n D.lm D.p0 D.rt 4 0 true [F0]⟩)
    (hE0 : o.getD 0 ⟨0, 0, 0, 0, 0⟩ = ⟨Pilot.Words9.kind D.ft D.n D.lm 0 FT, Pilot.Words9.kind D.ft D.n D.lm 1 FT,
      Pilot.Words9.kind D.ft D.n D.lm 2 FT, Pilot.Words9.kind D.ft D.n D.lm 3 FT,
      Pilot.Words9.kind D.ft D.n D.lm 4 FT⟩)
    (hpm : pm.getD 0 [] = [i0]) (hic : i0 < cfg.length)
    (hpt : (cfg.getD i0 (0, 0, 0, 0, 0, [])).1 = D.hs ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.1 = D.wG ∧
      (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.1 = D.fsG ∧ (cfg.getD i0 (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i0, e.2.2 = false) (hpre : SegQ.cfgWQ (cfg.take i0) = pre0)
    (hF0 : F0 = Pilot.WordsP.catS D.lbG K (Pilot.WordsP.leavesH D.a0 pre0 D.hs D.wG D.lo hl ls))
    (hlw : SegQ.cfgWQ cfg = D.lw)
    (hFT : FT = Pilot.WordsP.catS D.ft K (Pilot.WordsP.leavesT D.a0 D.lw D.ft D.lo hl ls))
    (lit : S1I.TLit D.TW D.wG ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hlk : ChainLink.LinkLen ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ ⟨D.t2, D.t3, D.t4, D.t5, D.t6, D.t7⟩)
    (hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGT D.hs D.wG D.bG
      D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩)
        (fun ok _ => ok)) = true) :
    CompG.CompOK p o (dTT q D t kd tr ti W.TF) 0 ∧ GInfoT q D t kd tr ti W.TF := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hc1 : ∀ x, ClassQ.chq t 0 x = 1 := DomQ.ch0_one W.TF.res W.TF.chk
  have hS : ∀ u, (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul).sl u = ClassQ.slq t u := fun u => rfl
  have GR := BoxG.grep_wr hE1 (PWordG.gW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC hS W.WC W.C
    W.hR3 W.hcap JF.J0 hpm hc1 hic hpt hneg hpre hlbG hF0 true)
  have TI := BoxG.tins_wr hE0 (PWordG.tinsW (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TF.res hp
    W.TC.dvd W.TC.odd W.WC W.C T W.hR3 W.hcap hTW ft0 hlw hFT)
  have fitT := PWordG.fitT_of W.C T
  have htpa : ∀ r < 3, ∀ i, PArr.TPa (ClassQ.kq q) D.R Node.cap r i < 2 ^ D.ft := fun r hr i =>
    PWordG.tpaG W.TF.res hp W.TC.dvd W.TC.odd W.WC W.hR3 W.hcap fitT hr i
  have hloM := W.WC.mlo
  have hhiM := W.WC.mhi
  have hX0 : 0 < 2 ^ D.ft := Nat.two_pow_pos _
  have b0 : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).p0 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).p0 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_p0, PArr.tot_p0]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    omega
  have bw : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).wv i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).wv i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_wv, PArr.tot_wc]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c : (if 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) < 2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  have br : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).r1 i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).r1 i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_r1, PArr.tot_r1]
    have a := htpa 1 (by norm_num) (D.a0 + i)
    have b := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have ba : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).av i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).av i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_av, PArr.tot_fk1]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c := htpa 2 (by norm_num) (D.a0 + i)
    omega
  have bm : ∀ i, ChainLink.tot D.hs (gQDT q D t kd tr ti W.TF).am i < 2 ^ (D.TW - 1) := by
    intro i
    show ChainLink.tot D.hs (DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)).am i < 2 ^ (D.TW - 1)
    rw [PWordT.gq_am, PArr.tot_amc (ClassQ.kq q) R0 hloM hhiM]
    have a := htpa 0 (by norm_num) (D.a0 + i)
    have b := htpa 1 (by norm_num) (D.a0 + i)
    have c1 : (if D.a0 + i < D.a0 + D.lm then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    have c2 : (if D.a0 + D.lm + 1 ≤ D.a0 + i then PArr.TPa (ClassQ.kq q) D.R Node.cap 2 (D.a0 + i - 1) else 0) <
        2 ^ D.ft := by
      split_ifs
      · exact htpa 2 (by norm_num) _
      · exact hX0
    omega
  obtain ⟨hout, ok, GB⟩ := BoxG.gbox (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.wG) (b := D.bG)
    (TW := D.TW) (a0 := D.a0) (n := D.n) (m2 := D.m2) (m3 := D.m3) (m4 := D.m4) (m5 := D.m5) (m6 := D.m6)
    (m7 := D.m7) (t2 := D.t2) (t3 := D.t3) (t4 := D.t4) (t5 := D.t5) (t6 := D.t6) (t7 := D.t7) (by omega) hs0
    (by omega) hlbG2 o3 o4 (by omega) (by omega) (by omega) GR TI lit hlk b0 bw br ba bm hG
  have fit := BoxG.gfit ok D.n
  have gsl : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG := fun r hr l b =>
    PWordG.gslG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) W.TC hS W.WC W.hR3 W.hcap JF.J0 hpm hc1
      (PWordG.partOk_of W.C (PWordG.part_of hic hpt)) hneg (PWordG.c64_of W.C (PWordG.part_of hic hpt)) hr l b
  have hA0 : ((p.outs o).getD 0 []).getD 0 0 = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨⟨?_, fun k h2 h7 l hl b hb => ?_, fun k h2 h7 => ?_, fun k h1 h7 l hl b hb => ?_⟩, ⟨GB, gsl⟩⟩
  ·
    have hV0 := congrArg (Nat.cast : ℕ → ℤ) GR.av
    rw [PWord95.enc_natCast] at hV0
    have hV := hV0.trans (ChainC.sgv_true _).symm
    rw [hA0, JF.pos0]
    exact One95.one_of X.pn1 X.phs JF.w0 JF.lb0 hV (fun l b _ => by
      rw [d_oneT W.TF (j := 0) (Or.inl JF.k0) l b,
        PWord95.prjc_one (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc1])
  · rw [lenP_eq X (by omega) h7] at hl
    obtain ⟨hdig, -⟩ := Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)
    rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQDT q D t kd tr ti W.TF) k h2 h7,
      hdig l hl b hb, d0_eqT W.TF JF.k0 h2 h7 l b, JF.b0, Nat.cast_zero, zero_mul, add_zero]
  · rw [hO, hout, BoxG.g_get D.hs D.wG D.n D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 _ (gQDT q D t kd tr ti W.TF) k h2 h7,
      lenP_eq X (by omega) h7]
    exact (Out95G.slotD_enc (p := p) (j := 0) (h := D.hs) (w := D.wG)
      (n := LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) JF.lb0 X.phs JF.w0
      (Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k) (fit k h2 h7)).2
  · rw [JF.w0]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      exact one_ltT' W.TF gsl JF.J0 (Or.inl JF.k0) fsG0 l b
    · rw [lenP_eq X h1 h7] at hl
      rw [d0_eqT W.TF JF.k0 hk h7 l b]
      have g := Out95G.gb_k GB k hk h7 l (by interval_cases k <;> exact hl) b (by rw [← X.phs]; exact hb)
      have g' : ((Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast g
      have g0 : (0:ℤ) ≤
          ((Out95G.gk D.hs (gQDT q D t kd tr ti W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      rw [abs_of_nonneg g0]
      exact CompG.zlt g' (by omega)
end Comp
section Cert
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem lane_ofT (X : PCtx q D p) (N : NumOK D) (TF : TabFactsT q D.hs t kd tr ti) (htc : CompG.tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) :
    ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < BridgeP.lenP p k, ∀ x < p.t.nc,
      (p.t.N : ℤ) * (BridgeP.cntP p k x (BridgeP.baseP p k + l) : ℤ) =
        ∑ j ∈ range p.t.J, p.t.kA j x * dTT q D t kd tr ti TF j k l (p.slot.getD x 0) := by
  subst htc
  intro k hk1 hk7 l hl x hx
  rw [lenP_eq X hk1 hk7] at hl
  rw [baseP_eq X hk1 hk7, cntP_eq X]
  exact laneTabCT TF.dvd TF.res TF.mul TF.kds TF.orth WC.R0 WC.clo WC.chi WC.a01
    (m := ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩) N.o3 N.o4 N.o5 N.o6 N.o75 ⟨x, hx⟩ hk1 hk7 l hl
theorem lowCert_ofT (X : PCtx q D p) (N : NumOK D) (TF : TabFactsT q D.hs t kd tr ti) (htc : CompG.tabC p = t)
    (WC : PWordG.WinCtx D.R D.M Node.cap D.a0 D.n D.lm D.p0 D.rt D.lo D.hi) {Dl : ℕ}
    (hL25 : q ∈ LogShort.L25) (lc : LongCert q Dl) (hN : BridgeP.NodeSoundP p o Dl)
    (hslot : ∀ x < p.t.nc, p.slot.getD x 0 < p.hs) (hlen : (p.outs o).length = p.t.J)
    (hC : ∀ j < p.t.J, CompG.CompOK p o (dTT q D t kd tr ti TF) j) : LowCert q := by
  have e := X.pq
  have hl : BridgeP.LanesOKP p (p.outs o) (BoxG.trunc p (dTT q D t kd tr ti TF)) :=
    BoxG.lanesOK_trunc hslot hlen (fun j hj => (hC j hj).one) (fun j hj => (hC j hj).dig) (fun j hj => (hC j hj).top)
      (fun j hj => (hC j hj).bnd) (lane_ofT X N TF htc WC)
      (fun k hk1 hk7 x hx b hb => by
        rw [baseP_eq X hk1 hk7] at hb
        rw [cntP_eq X]
        subst htc
        exact One95.low_of (q := q) TF.dvd TF.res WC.cov hk1 hk7 hx hb)
      (fun x hx b hb => by
        have hb' : D.a0 + D.n ≤ b := by rw [← X.pa0, ← X.pn1]; exact hb
        rw [cntP_eq X]
        subst htc
        exact One95.high1_of (q := q) TF.dvd TF.res WC.cov hx hb')
  have hcov : S1I.Cover p.R Node.cap p.a0 p.n := by
    rw [X.pR, X.pa0, X.pn]
    exact WC.cov
  have hR : 0 < p.R := by rw [X.pR]; exact N.R0
  rw [← e]
  exact BridgeP.lowCert_of_nodeSoundP (by rw [e]; exact hL25) hR (by rw [e]; exact lc) hN hcov hl
end Cert
end CutSound.CompT
end
end
section
noncomputable section
namespace CutSound.TwG
open Finset CutSound.PDesc
theorem tw_e3 : ChainPXS.TwOK true 3 (-1) (-1) := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
theorem tw_e2 : ChainPXS.TwOK true 2 0 1 := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
theorem tw_g1 : ChainPXS.TwOK false 1 (-1) 0 := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
set_option maxHeartbeats 8000000 in
theorem ok23_eqT {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX23 eis tau h w cs g re im (fun ok _ _ _ _ => ok) = ChainCXS.okOf23 eis tau h w g re im := by
  rw [ChainCXS.bodyCX23_eq ht]
  simp only [Pilot.ChainPX.chainCX23, Pilot.ChainPX.karaX, ChainUW.natStrict_eq]
theorem box23_okT {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX23 eis tau h w cs g re im
      (fun ok _ _ _ _ => ok)) = ChainCXS.okOf23 eis tau h w g re im := by
  rw [Bridge95.cstS_cps]
  exact ok23_eqT ht h w _ g re im
set_option maxHeartbeats 8000000 in
theorem okA_e3 (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.CheckP.bodyCX47 true 3 h w cs g re im V I (fun ok _ => ok) = ChainCXS.okOfA true 3 h w g re im := by
  rw [ChainCXS.bodyCX47_eq tw_e3]
  simp only [Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX, Pilot.ChainPX.premul, ChainUW.natStrict_eq,
    Bool.cond_true]
set_option maxHeartbeats 8000000 in
theorem okA_e2 (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.CheckP.bodyCX47 true 2 h w cs g re im V I (fun ok _ => ok) = ChainCXS.okOfA true 2 h w g re im := by
  rw [ChainCXS.bodyCX47_eq tw_e2]
  simp only [Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX, Pilot.ChainPX.premul, ChainUW.natStrict_eq,
    Bool.cond_true]
set_option maxHeartbeats 8000000 in
theorem okA_g1 (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.CheckP.bodyCX47 false 1 h w cs g re im V I (fun ok _ => ok) = ChainCXS.okOfA false 1 h w g re im := by
  rw [ChainCXS.bodyCX47_eq tw_g1]
  simp only [Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX, Pilot.ChainPX.premul, ChainUW.natStrict_eq,
    Bool.cond_false]
set_option maxHeartbeats 8000000 in
theorem okR_eqT (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun ok _ => ok) = x.toList.all (fun v => Nat.ble 1 v) := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, ChainUW.natStrict_eq]
theorem boxR_okT (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x (fun ok _ => ok)) =
      x.toList.all (fun v => Nat.ble 1 v) := by
  rw [Bridge95.cstS_cps]
  exact okR_eqT tau h w _ neg x
theorem krc_cfr (eis : Bool) (t0 t1 : ℤ) :
    ChainCXS.krc eis t0 t1 = LaneQT.cfr (bif eis then 3 else 1) t0 t1 := by
  cases eis
  · exact (LaneQT.cfr_1 t0 t1).symm
  · exact (LaneQT.cfr_3 t0 t1).symm
theorem kic_cfi (eis : Bool) (t0 t1 : ℤ) :
    ChainCXS.kic eis t0 t1 = LaneQT.cfi (bif eis then 3 else 1) t0 t1 := by
  cases eis
  · exact (LaneQT.cfi_1 t0 t1).symm
  · exact (LaneQT.cfi_3 t0 t1).symm
theorem kd31_ne {eis : Bool} {k : ℕ} (hk : k = bif eis then 3 else 1) : ¬ k = 0 ∧ ¬ k = 2 ∧ ¬ k = 5 := by
  subst hk
  cases eis <;> decide
theorem atchain_domT {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev} {J : ChainG.GIn}
    (C : ChainLinkTA.ATChain h (ChainCXS.krc eis t0 t1) (ChainCXS.kic eis t0 t1) n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom eis T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom eis T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom eis T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom eis T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom eis T.Amre T.Amim (SokG.castA J.am)) :
    ChainCXS.NDom eis X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) ∧
    ChainCXS.NDom eis X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) ∧
    ChainCXS.NDom eis X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) ∧
    ChainCXS.NDom eis X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) ∧
    ChainCXS.NDom eis X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) ∧
    ChainCXS.NDom eis X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) := by
  have L2 : ChainCXS.NDom eis X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) := by
    rw [SokC.g2_cast, e0, ew, er]
    intro l s
    rw [C.r2 l s, C.i2 l s]
    exact ChainCXS.pnb_add (ChainCXS.pnb_rmulT ht dp dw l s)
      (ChainCXS.pnb_rmulT ht dr (ChainCXS.pnb_lsh dr) l s)
  have L3 : ChainCXS.NDom eis X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) := by
    have q := ChainCXS.lev_step ht L2 dm C.r3 C.i3
    rw [← em] at q
    exact q
  have L4 : ChainCXS.NDom eis X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) :=
    ChainCXS.lev_step ht L2 L2 C.r4 C.i4
  have dA : ChainCXS.NDom eis (Layout.lsh T.Are) (Layout.lsh T.Aim) (SokG.castA (Layout.lsh J.av)) := by
    rw [SokG.castA_lsh]
    exact ChainCXS.pnb_lsh da
  have L5 : ChainCXS.NDom eis X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) := by
    have q := ChainCXS.lev_step ht L4 dA C.r5 C.i5
    rw [← ea] at q
    exact q
  have L6 : ChainCXS.NDom eis X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) :=
    ChainCXS.lev_step ht L4 L2 C.r6 C.i6
  have L7 : ChainCXS.NDom eis X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) :=
    ChainCXS.lev_step ht L5 L2 C.r7 C.i7
  exact ⟨L2, L3, L4, L5, L6, L7⟩
theorem pair_bndT {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev} {J : ChainG.GIn}
    (C : ChainLinkTA.ATChain h (ChainCXS.krc eis t0 t1) (ChainCXS.kic eis t0 t1) n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom eis T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom eis T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom eis T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom eis T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom eis T.Amre T.Amim (SokG.castA J.am)) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) ∧
      |LaneQ.levPi ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) := by
  obtain ⟨L2, L3, L4, L5, L6, L7⟩ := atchain_domT ht C e0 ew er ea em dp dw dr da dm
  intro k h2 h7 l s
  interval_cases k
  · exact ChainCXS.pnb_r (L2 l s)
  · exact ChainCXS.pnb_r (L3 l s)
  · exact ChainCXS.pnb_r (L4 l s)
  · exact ChainCXS.pnb_r (L5 l s)
  · exact ChainCXS.pnb_r (L6 l s)
  · exact ChainCXS.pnb_r (L7 l s)
theorem lev_ltR {h b w : ℕ} {J : ChainG.GIn} {m : ChainG.Len} {E : ℕ → ℕ → ℕ → ℤ} (GB : Out95G.GBd h b J m)
    (hbw : b + 2 ≤ w) (B : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |E k l s| ≤ (Out95G.gk h J m k l s : ℤ)) (n : ℕ) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk n m k, ∀ s < h, |E k l s| < 2 ^ (w - 2) := by
  intro k h2 h7 l hl s hs
  have gk := Out95G.gb_k GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
  have g' : ((Out95G.gk h J m k l s : ℕ) : ℤ) < 2 ^ b := by
    exact_mod_cast gk
  exact CompG.zlt (lt_of_le_of_lt (B k h2 h7 l s) g') (by omega)
theorem rc_getX (h w n : ℕ) (m : ChainG.Len) (A : ℕ) (t : ℤ) (I : ChainR.SIn) (T : SokC.CT)
    {X : ChainLinkCG.PLev} (e : ChainCXS.rcLev t h I m = X) :
    ∀ k, 2 ≤ k → k ≤ 7 → (A :: ChainCXS.rcWords h w m t I).getD (k - 1) 0 =
      Layout.enc (2 ^ w) h (LaneQ.mlk n m k) (ChainR.bz w (LaneQ.levPr ⟨T, X⟩ k)) := by
  subst e
  intro k h2 h7
  interval_cases k <;> rfl
theorem rc_domX {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (m : ChainG.Len)
    (D : SokG.DomIn I J) (T : SokC.CT) {X : ChainLinkCG.PLev} (e : ChainCXS.rcLev t h I m = X) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) := by
  subst e
  intro k h2 h7 l s
  interval_cases k
  · exact (ChainCXS.r2c_dom (h := h) ht false D).1 l s
  · exact (ChainCXS.r3c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r4c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r5c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r6c_dom (h := h) ht false m D).1 l s
  · exact (ChainCXS.r7c_dom (h := h) ht false m D).1 l s
section Chain
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem cxrep_ofT (S : LinkG.Slot G h) {eis : Bool} {tau w a0 n : ℕ} {cr ci : G → ℤ}
    {P0 W R1 A Am : G → ℕ → ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hr : PWord95.CoordRep S w cr a0 n P0 W R1 A Am g.P0r g.Wr g.Rr g.Ar g.Mr re.P0 re.W re.R1 re.A re.Am)
    (hi : PWord95.CoordRep S w ci a0 n P0 W R1 A Am g.P0i g.Wi g.Ri g.Ai g.Mi im.P0 im.W im.R1 im.A im.Am)
    (k23 : ChainCXS.okOf23 eis tau h w g re im = true) (kA : ChainCXS.okOfA eis tau h w g re im = true)
    (m : ChainG.Len) :
    ChainCXS.CXRep h w m n (n + 1) n n (n + 1) g re im (OrdQD.ctQ S cr ci a0 P0 W R1 A Am) := by
  obtain ⟨k1, _⟩ := ChainCXS.band_split k23
  obtain ⟨k2, _⟩ := ChainCXS.band_split k1
  obtain ⟨hL, _⟩ := ChainCXS.band_split k2
  obtain ⟨kA1, _⟩ := ChainCXS.band_split kA
  obtain ⟨pAr, pAi⟩ := ChainCXS.band_split kA1
  have pos : ∀ v ∈ [re.P0, im.P0, re.W, im.W, re.R1, im.R1, re.Am, im.Am,
      Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0, Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1],
      1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hL v hv)
  exact ⟨⟨Out95G.stw_of hr.p0 (pos _ (by simp)), Out95G.stw_of hi.p0 (pos _ (by simp))⟩,
    ⟨Out95G.stw_of hr.wv (pos _ (by simp)), Out95G.stw_of hi.wv (pos _ (by simp))⟩,
    ⟨Out95G.stw_of hr.r1 (pos _ (by simp)), Out95G.stw_of hi.r1 (pos _ (by simp))⟩,
    ⟨Out95G.stw_of hr.av (Nat.le_of_ble_eq_true pAr), Out95G.stw_of hi.av (Nat.le_of_ble_eq_true pAi)⟩,
    ⟨Out95G.stw_of hr.am (pos _ (by simp)), Out95G.stw_of hi.am (pos _ (by simp))⟩⟩
set_option maxHeartbeats 1000000 in
theorem cx_wordsT (S : LinkG.Slot G h) {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {cr ci : G → ℤ}
    (hb : ∀ x, ChainCXS.pnb eis (cr x) (ci x) 1) {P0 W R1 A Am : G → ℕ → ℕ} {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hr : PWord95.CoordRep S w cr a0 n P0 W R1 A Am g.P0r g.Wr g.Rr g.Ar g.Mr re.P0 re.W re.R1 re.A re.Am)
    (hi : PWord95.CoordRep S w ci a0 n P0 W R1 A Am g.P0i g.Wi g.Ri g.Ai g.Mi im.P0 im.W im.R1 im.A im.Am)
    (k23 : ChainCXS.okOf23 eis tau h w g re im = true) (kA : ChainCXS.okOfA eis tau h w g re im = true)
    (GB : Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F)) =
      ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩
        (CompT.tLev h (ChainCXS.krc eis t0 t1) (ChainCXS.kic eis t0 t1) n (n + 1) n n (n + 1)
          ⟨m2, m3, m4, m5, m6, m7⟩ (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) := by
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ S hb a0 n P0 W R1 A Am
  have D : ChainCXS.DomX eis tau t0 t1 (Pilot.CheckP.xsgOf eis tau g)
      (ChainCXS.xinOf eis t0 t1 tau n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am))
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am) (DomQ.gQ S a0 n P0 W R1 A Am) :=
    ⟨ChainCXS.xsgt_of eis t0 t1 tau n (n + 1) n n (n + 1) g _, ht, rfl, rfl, rfl, rfl, rfl, rfl,
      dp, dw, dr, da, dm⟩
  have e := ChainCXS.bodyCX_bias ht h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ g re im
    (ChainCXS.xinOf eis t0 t1 tau n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) o3 o4 o5 o6 o7 o75
    (ChainCXS.xw_of eis tau t0 t1 ht (cxrep_ofT S hr hi k23 kA _) k23 kA)
    (ChainCXS.sokcx_of_dom hbw _ D GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7)
  have C : ChainLinkTA.ATChain h (ChainCXS.krc eis t0 t1) (ChainCXS.kic eis t0 t1) n (n + 1) n n (n + 1)
      ⟨m2, m3, m4, m5, m6, m7⟩ (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)
      (ChainCXS.cxLevT eis t0 t1 h (Pilot.CheckP.xsgOf eis tau g)
        (ChainCXS.xinOf eis t0 t1 tau n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am))
        ⟨m2, m3, m4, m5, m6, m7⟩) :=
    ChainCXS.atchain_cx eis t0 t1 h (ChainCXS.xsgt_of eis t0 t1 tau n (n + 1) n n (n + 1) g
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) ⟨m2, m3, m4, m5, m6, m7⟩ n rfl rfl
  exact e.trans (congrArg (ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩)
    (CompT.atchain_unique C (CompT.tLev_atchain h _ _ n (n + 1) n n (n + 1) _ _)))
set_option maxHeartbeats 1000000 in
theorem r_wordsG (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {tau : ℕ} {t : ℤ}
    (hcc : ((Pilot.CheckP.foldC tau h w : ℕ) : ℤ) = ((2:ℤ) ^ w) ^ h + t) (ht : t = 1 ∨ t = -1)
    {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1) {P0 W R1 A Am : G → ℕ → ℕ} {s0 sw sr sa sm negPW : Bool}
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw)) {x : Pilot.Check95.WR}
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am)
    (hx : x.toList.all (fun v => Nat.ble 1 v) = true)
    (GB : Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyR tau h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      ChainCXS.rcWords h w ⟨m2, m3, m4, m5, m6, m7⟩ t (OrdQD.irQ S c a0 n P0 W R1 A Am) := by
  have pos : ∀ v ∈ x.toList, 1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hx v hv)
  have p0 : 1 ≤ x.P0 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pW : 1 ≤ x.W := pos _ (by simp [Pilot.Check95.WR.toList])
  have pR : 1 ≤ x.R1 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pA : 1 ≤ x.A := pos _ (by simp [Pilot.Check95.WR.toList])
  have pM : 1 ≤ x.Am := pos _ (by simp [Pilot.Check95.WR.toList])
  refine ChainCXS.bodyR_fix tau h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7 o75 t hcc
    negPW s0 sw sr sa sm hneg (OrdQD.irQ S c a0 n P0 W R1 A Am) x ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ChainR.TR h w m2 x.P0
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv s0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.p0 p0
  · show ChainR.TR h w m2 (x.W * Pilot.CheckP.foldC tau h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sw (fun l b => LinkG.prjc S c W (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.wv pW)
  · show ChainR.TR h w m2 x.R1
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.r1 pR
  · show ChainR.TR h w m2 (x.R1 * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.R1 * (Pilot.CheckP.foldC tau h w * 2 ^ (2 * h * w)) =
        x.R1 * 2 ^ (2 * h * w) * Pilot.CheckP.foldC tau h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.r1 pR))
  · show ChainR.TR h w m4 (x.A * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sa (fun l b => LinkG.prjc S c A (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.A * (Pilot.CheckP.foldC tau h w * 2 ^ (2 * h * w)) =
        x.A * 2 ^ (2 * h * w) * Pilot.CheckP.foldC tau h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.av pA))
  · show ChainR.TR h w m2 (x.Am * Pilot.CheckP.foldC tau h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sm (fun l b => LinkG.prjc S c Am (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + t))
    rw [ChainCXS.enc_sv, ← hcc, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.am pM)
  · exact ChainCXS.sokc_of_dom hbw ht _ _
      (ChainCXS.domIn_sg s0 sw sr sa sm (DomQ.domIn_irQ S hc a0 n P0 W R1 A Am))
      GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7
theorem rc_tlev (t : ℤ) (S : LinkG.Slot G h) (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) :
    ChainCXS.rcLev t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m =
      CompT.tLev h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
        (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am) := by
  have C1 : ChainLinkTA.ATChain h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
      (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am) (ChainCXS.rcLev t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m) :=
    ChainCXS.rc_atchain t h (OrdQD.irQ S c a0 n P0 W R1 A Am) m (OrdQD.ctQ S c (fun _ => 0) a0 P0 W R1 A Am)
      rfl rfl rfl rfl rfl
  exact CompT.atchain_unique C1 (CompT.tLev_atchain h _ _ n (n + 1) n n (n + 1) m _)
end Chain
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem pnb_kd {h : ℕ} (TF : CompT.TabFactsT q h t kd tr ti) {eis : Bool} {j : ℕ} (hj : j < t.J)
    (hk : kd.getD j 0 = bif eis then 3 else 1) (x : (ZMod q)ˣ) :
    ChainCXS.pnb eis (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := by
  cases eis
  · exact DomQ.pnb_gauss TF.res TF.chk hj hk x
  · exact DomQ.pnb_eis TF.res TF.chk hj hk x
set_option maxHeartbeats 4000000 in
theorem pairT_ok (W : CompT.WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompT.GInfoT q D t kd tr ti W.TF) {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {j e e' : ℕ} {g : Pilot.CheckP.CXSg}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX eis tau D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (hO' : (p.outs o).getD (j + 1) [] = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX eis tau D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (Hr : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t j) g.P0r g.Wr g.Rr g.Ar g.Mr (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (Hi : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t (j + 1)) g.P0i g.Wi g.Ri g.Ai g.Mi
      (o.getD e' ⟨0, 0, 0, 0, 0⟩))
    (hj : j + 1 < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = bif eis then 3 else 1) (hk' : kd.getD (j + 1) 0 = 2)
    (htr : tr.getD j 1 = t0) (hti : ti.getD j 0 = t1)
    (k23 : ChainCXS.okOf23 eis tau D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true)
    (kA : ChainCXS.okOfA eis tau D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true)
    (hpos : p.pos1.getD j true = g.Ar) (hpos' : p.pos1.getD (j + 1) true = g.Ai) :
    CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) j ∧
      CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) (j + 1) := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hj0 : j < t.J := by omega
  obtain ⟨h0, h2, h5⟩ := kd31_ne hk
  have h5' : ¬ kd.getD (j + 1 - 1) 0 = 5 := by
    rw [Nat.add_sub_cancel]
    exact h5
  have hkr : LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ChainCXS.krc eis t0 t1 := by
    rw [hk, htr, hti]
    exact (krc_cfr eis t0 t1).symm
  have hki : LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ChainCXS.kic eis t0 t1 := by
    rw [hk, htr, hti]
    exact (kic_cfi eis t0 t1).symm
  have hpnb : ∀ x, ChainCXS.pnb eis (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := pnb_kd W.TF hj0 hk
  have hcx := cx_wordsT (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) ht (w := D.w) (b := D.bG)
    (a0 := D.a0) (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 hpnb (g := g)
    (re := o.getD e ⟨0, 0, 0, 0, 0⟩) (im := o.getD e' ⟨0, 0, 0, 0, 0⟩) Hr Hi k23 kA GI.GB
  have L1 := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.evenL hcx).trans (ChainCXS.evenL_cx D.hs D.w _ _)))
  have L2 := hO'.trans (congrArg (List.cons (o.getD e' ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.oddL hcx).trans (ChainCXS.oddL_cx D.hs D.w _ _)))
  obtain ⟨n0, nw, nr, na, nm⟩ := BoxG.gq_ns (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hpnb D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  have B := pair_bndT ht (CompT.tLev_atchain D.hs (ChainCXS.krc eis t0 t1) (ChainCXS.kic eis t0 t1) D.n (D.n + 1)
    D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)))
    n0 nw nr na nm dp dw dr da dm
  have HR := lev_ltR GI.GB w2 (fun k h2 h7 l s => (B k h2 h7 l s).1) D.n
  have HI := lev_ltR GI.GB w2 (fun k h2 h7 l s => (B k h2 h7 l s).2) D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j) (JF.lbj j hj0 h1j)
    (JF.wj j hj0 h1j) (JF.bj j hj0 h1j) (by omega)
    (fun k h2 h7 => by rw [L1]; exact Out95G.cxR_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => HR k h2 h7 l hl s hs) (fun k l b => CompT.d_reT W.TF h0 h2 h5 hkr hki k l b)
  have F2 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j + 1)
    (JF.lbj (j + 1) hj (by omega)) (JF.wj (j + 1) hj (by omega)) (JF.bj (j + 1) hj (by omega)) (by omega)
    (fun k h2 h7 => by rw [L2]; exact Out95G.cxI_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => HI k h2 h7 l hl s hs) (fun k l b => CompT.d_imT W.TF hk' h5 hkr hki k l b)
  obtain ⟨pAr, pAi⟩ := BoxG.okA_pos kA
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  have hA2 : ((p.outs o).getD (j + 1) []).getD 0 0 = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO').trans rfl
  refine ⟨⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩, ⟨?_, F2.1, F2.2.1, fun k h1 h7 l hl b hb => ?_⟩⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj0 h1j) (JF.lbj j hj0 h1j) (PWord95.CoordRep.av Hr pAr)
      (fun l b _ => (CompT.d_oneT W.TF (Or.inr (Or.inl ⟨h0, h2⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj0 h1j]
      exact CompT.one_ltT' W.TF GI.gs hj0 (Or.inr (Or.inl ⟨h0, h2⟩)) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
  · rw [hA2, hpos']
    exact One95.one_of X.pn1 X.phs (JF.wj (j + 1) hj (by omega)) (JF.lbj (j + 1) hj (by omega))
      (PWord95.CoordRep.av Hi pAi)
      (fun l b _ => (CompT.d_oneT W.TF (Or.inr (Or.inr ⟨hk', by omega, h5'⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj (j + 1) hj (by omega)]
      exact CompT.one_ltT' W.TF GI.gs hj (Or.inr (Or.inr ⟨hk', by omega, h5'⟩)) fsG1 l b
    · exact F2.2.2 k hk2 h7 l hl b hb
set_option maxHeartbeats 4000000 in
theorem real0T_ok (W : CompT.WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompT.GInfoT q D t kd tr ti W.TF) {j e : ℕ}
    {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 0)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (boxR_okT 0 D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hc : ∀ x, |ClassQ.chq t j x| ≤ 1 := DomQ.chq_abs W.TF.res W.TF.chk hj
  have hrw := r_wordsG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 (ChainCXS.fc0 D.hs D.w)
    (Or.inl rfl) hc hneg H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have RB := Out95G.real_dom (h := D.hs) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))
  have HL := lev_ltR GI.GB w2 RB D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j) (JF.lbj j hj h1j)
    (JF.wj j hj h1j) (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact Out95G.r_get D.hs D.w D.n _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => HL k h2 h7 l hl s hs)
    (fun k l b => CompT.d_rT W.TF hk k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j)
      (PWord95.CoordRep.av H (BoxG.x_posA px)) (fun l b _ => (CompT.d_oneT W.TF (Or.inl hk) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact CompT.one_ltT' W.TF GI.gs hj (Or.inl hk) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
set_option maxHeartbeats 4000000 in
theorem real5T_ok (W : CompT.WordCtxT q D t kd tr ti pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompT.GInfoT q D t kd tr ti W.TF) {j e : ℕ}
    {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 1 D.hs D.w cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : CompT.CRepT q D t kd tr ti W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 5) (htr : tr.getD j 1 = -1)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 1 D.hs D.w cs negPW
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompT.dTT q D t kd tr ti W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have h0 : ¬ kd.getD j 0 = 0 := by omega
  have h2 : ¬ kd.getD j 0 = 2 := by omega
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (boxR_okT 1 D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hc : ∀ x, |ClassQ.chq t j x| ≤ 1 := DomQ.chq_abs W.TF.res W.TF.chk hj
  have hrw := r_wordsG (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 (ChainCXS.fc1 D.hs D.w)
    (Or.inr rfl) hc hneg H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have U := rc_tlev (-1) (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (ClassQ.chq t j) D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
  have RB := rc_domX (t := -1) (h := D.hs) (Or.inr rfl) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) hc D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))
    (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti W.TF.res W.TF.mul) (ClassQ.chq t j) (fun _ => 0) D.a0
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)) U
  have HL := lev_ltR GI.GB w2 RB D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompT.dTT q D t kd tr ti W.TF) (j := j) (JF.lbj j hj h1j)
    (JF.wj j hj h1j) (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact rc_getX D.hs D.w D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ _ (-1) _ _ U k h2 h7)
    (fun k h2 h7 l hl s hs => HL k h2 h7 l hl s hs)
    (fun k l b => CompT.d_r5T W.TF hk htr k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j)
      (PWord95.CoordRep.av H (BoxG.x_posA px))
      (fun l b _ => (CompT.d_oneT W.TF (Or.inr (Or.inl ⟨h0, h2⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact CompT.one_ltT' W.TF GI.gs hj (Or.inr (Or.inl ⟨h0, h2⟩)) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
end Comp
end CutSound.TwG
end
end
section
namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 0 [0, 4, 7]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 0 [12, 16, 30]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 1 [6, 8, 18]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 1 [20, 21, 33]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 2 [3, 10, 11]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 2 [22, 26, 34]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 3 [5, 19, 23]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 3 [28, 31, 35]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 4 [2, 14, 15]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 4 [17, 27, 29]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 5 [1, 9, 13]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 0 16379 16384 5 [24, 25, 32]
    (fldAt 0 1572384 (Pilot.Th57.tlWf 0)) (fldAt 0 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 0 [0, 4, 7]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 0 [12, 16, 30]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 1 [6, 8, 18]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 1 [20, 21, 33]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 2 [3, 10, 11]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 2 [22, 26, 34]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 3 [5, 19, 23]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 3 [28, 31, 35]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 4 [2, 14, 15]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 4 [17, 27, 29]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 5 [1, 9, 13]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 16379 16379 16384 5 [24, 25, 32]
    (fldAt 1572384 1572384 (Pilot.Th57.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 0 [0, 4, 7]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 0 [12, 16, 30]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 1 [6, 8, 18]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 1 [20, 21, 33]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 2 [3, 10, 11]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 2 [22, 26, 34]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 3 [5, 19, 23]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 3 [28, 31, 35]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 4 [2, 14, 15]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 4 [17, 27, 29]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 5 [1, 9, 13]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 32758 16379 16384 5 [24, 25, 32]
    (fldAt 3144768 1572384 (Pilot.Th57.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 0 [0, 4, 7]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 0 [12, 16, 30]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 1 [6, 8, 18]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 1 [20, 21, 33]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 2 [3, 10, 11]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 2 [22, 26, 34]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 3 [5, 19, 23]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 3 [28, 31, 35]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 4 [2, 14, 15]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 4 [17, 27, 29]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 5 [1, 9, 13]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 49137 16379 16384 5 [24, 25, 32]
    (fldAt 4717152 1572384 (Pilot.Th57.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 0 [0, 4, 7]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 0 [12, 16, 30]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 1 [6, 8, 18]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 1 [20, 21, 33]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 2 [3, 10, 11]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 2 [22, 26, 34]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 3 [5, 19, 23]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 3 [28, 31, 35]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 4 [2, 14, 15]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 4 [17, 27, 29]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 5 [1, 9, 13]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65516 15 16384 5 [24, 25, 32]
    (fldAt 6289536 1440 (Pilot.Th57.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th57.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 0 [0, 4, 7]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 0 [12, 16, 30]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 1 [6, 8, 18]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 1 [20, 21, 33]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 2 [3, 10, 11]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 2 [22, 26, 34]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 3 [5, 19, 23]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 3 [28, 31, 35]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 4 [2, 14, 15]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 4 [17, 27, 29]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 5 [1, 9, 13]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 65531 16379 16384 5 [24, 25, 32]
    (fldAt 2347296 1572384 (Pilot.Th57.tlWf 1)) (fldAt 2347296 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 0 [0, 4, 7]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 0 [12, 16, 30]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 1 [6, 8, 18]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 1 [20, 21, 33]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 2 [3, 10, 11]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 2 [22, 26, 34]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 3 [5, 19, 23]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 3 [28, 31, 35]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 4 [2, 14, 15]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 4 [17, 27, 29]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 5 [1, 9, 13]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 81910 16379 16384 5 [24, 25, 32]
    (fldAt 3919680 1572384 (Pilot.Th57.tlWf 1)) (fldAt 3919680 1572384 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 0 [0, 4, 7]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_0_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 0 [12, 16, 30]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_1_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 1 [6, 8, 18]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 1 [20, 21, 33]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_2_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 2 [3, 10, 11]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_2_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 2 [22, 26, 34]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_3_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 3 [5, 19, 23]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_3_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 3 [28, 31, 35]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_4_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 4 [2, 14, 15]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_4_17 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 4 [17, 27, 29]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_5_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 5 [1, 9, 13]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_2_5_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t57 XsP R1P 98289 8322 8327 5 [24, 25, 32]
    (fldAt 5492064 798912 (Pilot.Th57.tlWf 1)) (fldAt 5492064 798912 (Pilot.Th57.thWf 1)) = true := by
  decide +kernel
end Pilot.Nd57
end
