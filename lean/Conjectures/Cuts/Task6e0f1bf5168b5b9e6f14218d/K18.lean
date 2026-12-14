import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57
section
noncomputable section
namespace CutSound.SplitRec95
theorem tJ : Pilot.Check95.p95.t.J = 8 := by decide
theorem enW : Pilot.Nd95.pP.nW = 51585 := rfl
theorem ehs : Pilot.Check95.p95.hs = 9 := rfl
theorem ob0 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 0 [] = (Pilot.Q95.wr 1).A ::
    SplitRec.obG 9 30 25 81 30 502015 417765 333515 249266 165015 80766 502016 417767 333518 249270 165020 80772
      (Pilot.Q95.wr 1) (Pilot.Q95.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 1 [] = (Pilot.Q95.wr 7).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8)) := rfl
theorem ob2 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 2 [] = (Pilot.Q95.wr 8).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8)) := rfl
theorem ob3 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 3 [] = (Pilot.Q95.wr 4).A ::
    SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false false false (Pilot.Q95.wr 4) := rfl
theorem ob4 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 4 [] = (Pilot.Q95.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false,
        true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 5 [] = (Pilot.Q95.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false,
        true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6)) := rfl
theorem ob6 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 6 [] = (Pilot.Q95.wr 2).A ::
    SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false true true (Pilot.Q95.wr 2) := rfl
theorem ob7 : (Pilot.Check95.p95.outs Pilot.Q95.o95).getD 7 [] = (Pilot.Q95.wr 3).A ::
    SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false false false (Pilot.Q95.wr 3) := rfl
theorem gx (i : ℕ) : Pilot.Nd95.XsP.getD i 0 = [Pilot.Nd95.xGra.val, Pilot.Nd95.xGrb.val, Pilot.Nd95.xR1av.val,
    Pilot.Nd95.xR1b.val, Pilot.Nd95.xR2av.val, Pilot.Nd95.xR2b.val, Pilot.Nd95.xR3av.val, Pilot.Nd95.xR3b.val,
    Pilot.Nd95.xC4L2x.val, Pilot.Nd95.xC4L3.val, Pilot.Nd95.xC4L4v.val, Pilot.Nd95.xC4L5v.val,
    Pilot.Nd95.xC4L67.val, Pilot.Nd95.xC5L2x.val, Pilot.Nd95.xC5L3.val, Pilot.Nd95.xC5L4v.val,
    Pilot.Nd95.xC5L5v.val, Pilot.Nd95.xC5L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd95.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd95.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd95.pP Pilot.Nd95.XsP k j = Pilot.NodesU.fld (486 * 51585 + 256 * 9) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd95.pP.E1 b (Pilot.Nd95.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd95.pP.E1 = 486 * 51585 + 256 * 9 from rfl]
theorem top95 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) {j L : ℕ} (hj : j < 8)
    (hL : Pilot.Check95.p95.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p95 Pilot.Q95.o95 j (i + 2) < 2 ^ (L * (Pilot.Nd95.pP.cs.getD i 0 + 51585)) := by
  have hj' : j < Pilot.LinT.t95.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj8 : j < 8) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (486 * 51585 + 256 * 9) i v = NdRecG.recC 486 9 27 51585 Cc c X)
    (hc : c = Pilot.Nd95.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p95 Pilot.Q95.o95 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd95.pP Pilot.Nd95.XsP k j = Pilot.NodesU.fld (486 * 51585 + 256 * 9) i v) :
    NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k j := by
  have hj' : j < Pilot.LinT.t95.J := by
    rw [← C.ht, tJ]
    exact hj8
  have hlb : Pilot.Check95.p95.lb.getD j 0 = 486 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p95.w.getD j 0 = 27 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd95.pP.lay.getD j (0, 0) = (Pilot.Check95.p95.hs * 27, 27) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 486) (w := 27) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (540 * 51585 + 256 * 9) i v = NdRecG.recC 540 9 30 51585 Cc c X)
    (hc : c = Pilot.Nd95.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p95 Pilot.Q95.o95 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd95.pP Pilot.Nd95.XsP k 0 =
      Pilot.NodesPK.reG 540 486 9 30 51585 16 (Pilot.NodesU.fld (540 * 51585 + 256 * 9) i v)) :
    NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 540) (L2 := 486) (wG := 30) (dd := 16) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd95.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p95 Pilot.Q95.o95 0 (i + 2)) :
    Pilot.NodesPK.reG 540 486 9 30 51585 16 (NdRecG.recC 540 9 30 51585 Cc (Pilot.Nd95.pP.cs.getD i 0) X) <
      2 ^ (486 * 51585 + 256 * 9) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 540) (L2 := 486) (wG := 30) (dd := 16) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 9 30 25 81 30 502015 417765 333515 249266 165015 80766 502016 417767 333518
      249270 165020 80772 (Pilot.Q95.wr 1) (Pilot.Q95.wr 0)).getD i 0 <
      2 ^ (540 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)) := fun i hi => by
    have h := top95 C hl (j := 0) (L := 540) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRec.recG (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xGa.property
    Pilot.Nd95.xGb.property Pilot.Nd95.kGa Pilot.Nd95.kGb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl htop
  have hlA : ∀ j < 2, Pilot.NodesPK.reG 540 486 9 30 51585 16
      (Pilot.NodesU.fld (540 * 51585 + 256 * 9) j (Pilot.CheckP.fldAt 0 55716408 Pilot.Nd95.xGa.val)) <
      2 ^ (486 * 51585 + 256 * 9) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g2
      rw [he]
      exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
    · obtain ⟨Cc, hC, he⟩ := g3
      rw [he]
      exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlB : ∀ j < 4, Pilot.NodesPK.reG 540 486 9 30 51585 16
      (Pilot.NodesU.fld (540 * 51585 + 256 * 9) j Pilot.Nd95.xGb.val) < 2 ^ (486 * 51585 + 256 * 9) := by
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
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd95.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 0 1 rfl ((gx 0).trans Pilot.Nd95.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 1 0 rfl ((gx 1).trans Pilot.Nd95.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 1 1 rfl ((gx 1).trans Pilot.Nd95.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 1 2 rfl ((gx 1).trans Pilot.Nd95.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 1 3 rfl ((gx 1).trans Pilot.Nd95.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec6 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 6 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false true true
      (Pilot.Q95.wr 2)).getD i 0 < 2 ^ (486 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)) := fun i hi => by
    have h := top95 C hl (j := 6) (L := 486) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob6] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xR1a.property
    Pilot.Nd95.xR1b.property Pilot.Nd95.kR1a Pilot.Nd95.kR1b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob6 0).symm
      (hK 2 6 2 0 rfl ((gx 2).trans Pilot.Nd95.xR1av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob6 1).symm
      (hK 3 6 2 1 rfl ((gx 2).trans Pilot.Nd95.xR1av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob6 2).symm
      (hK 4 6 3 0 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob6 3).symm
      (hK 5 6 3 1 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob6 4).symm
      (hK 6 6 3 2 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob6 5).symm
      (hK 7 6 3 3 rfl (gx 3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec7 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 7 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false false false
      (Pilot.Q95.wr 3)).getD i 0 < 2 ^ (486 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)) := fun i hi => by
    have h := top95 C hl (j := 7) (L := 486) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob7] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xR2a.property
    Pilot.Nd95.xR2b.property Pilot.Nd95.kR2a Pilot.Nd95.kR2b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob7 0).symm
      (hK 2 7 4 0 rfl ((gx 4).trans Pilot.Nd95.xR2av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob7 1).symm
      (hK 3 7 4 1 rfl ((gx 4).trans Pilot.Nd95.xR2av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob7 2).symm
      (hK 4 7 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob7 3).symm
      (hK 5 7 5 1 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob7 4).symm
      (hK 6 7 5 2 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob7 5).symm
      (hK 7 7 5 3 rfl (gx 5))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec3 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 3 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 9 27 502016 417767 333518 249270 165020 80772 false false false
      (Pilot.Q95.wr 4)).getD i 0 < 2 ^ (486 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)) := fun i hi => by
    have h := top95 C hl (j := 3) (L := 486) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob3] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xR3a.property
    Pilot.Nd95.xR3b.property Pilot.Nd95.kR3a Pilot.Nd95.kR3b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob3 0).symm
      (hK 2 3 6 0 rfl ((gx 6).trans Pilot.Nd95.xR3av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob3 1).symm
      (hK 3 3 6 1 rfl ((gx 6).trans Pilot.Nd95.xR3av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob3 2).symm
      (hK 4 3 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob3 3).symm
      (hK 5 3 7 1 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob3 4).symm
      (hK 6 3 7 2 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob3 5).symm
      (hK 7 3 7 3 rfl (gx 7))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec12 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 1 ∧
      NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 2 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true,
        false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 7) (Pilot.Q95.wr 8))
    (B := fun i => 2 ^ (486 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)))
    (fun i hi => by
      have h := top95 C hl (j := 1) (L := 486) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob1] at h
      exact h)
    (fun i hi => by
      have h := top95 C hl (j := 2) (L := 486) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRec.recCX ChainCXS.tw00
    (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xC5PF012.property Pilot.Nd95.xC5PG012V.property
    Pilot.Nd95.xC5L2x.property Pilot.Nd95.xC5L3.property Pilot.Nd95.xC5L4.property Pilot.Nd95.xC5L5.property
    Pilot.Nd95.xC5L67.property Pilot.Nd95.kC5PF012 Pilot.Nd95.kC5PG012V Pilot.Nd95.kC5L2x Pilot.Nd95.kC5L3
    Pilot.Nd95.kC5L4 Pilot.Nd95.kC5L5 Pilot.Nd95.kC5L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob1 0)
      (hK 2 1 13 0 rfl (gx 13)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob2 0)
      (hK 2 2 13 1 rfl (gx 13))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob1 1)
      (hK 3 1 14 0 rfl (gx 14)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob2 1)
      (hK 3 2 14 1 rfl (gx 14))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob1 2)
      (hK 4 1 15 0 rfl ((gx 15).trans Pilot.Nd95.xC5L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob2 2)
      (hK 4 2 15 1 rfl ((gx 15).trans Pilot.Nd95.xC5L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob1 3)
      (hK 5 1 16 0 rfl ((gx 16).trans Pilot.Nd95.xC5L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob2 3)
      (hK 5 2 16 1 rfl ((gx 16).trans Pilot.Nd95.xC5L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob1 4)
      (hK 6 1 17 0 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob2 4)
      (hK 6 2 17 1 rfl (gx 17))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob1 5)
      (hK 7 1 17 2 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob2 5)
      (hK 7 2 17 3 rfl (gx 17))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec45 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 4 ∧
      NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k 5 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 9 27 502016 417767 333518 249270 165020 80772
      ⟨true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false,
        true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q95.wr 5) (Pilot.Q95.wr 6))
    (B := fun i => 2 ^ (486 * (Pilot.Nd95.pP.cs.getD i 0 + 51585)))
    (fun i hi => by
      have h := top95 C hl (j := 4) (L := 486) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
    (fun i hi => by
      have h := top95 C hl (j := 5) (L := 486) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob5] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRec.recCX ChainCXS.tw00
    (CS6 := Pilot.Nd95.pP.cs) Pilot.Nd95.xC4PF012.property Pilot.Nd95.xC4PG012V.property
    Pilot.Nd95.xC4L2x.property Pilot.Nd95.xC4L3.property Pilot.Nd95.xC4L4.property Pilot.Nd95.xC4L5.property
    Pilot.Nd95.xC4L67.property Pilot.Nd95.kC4PF012 Pilot.Nd95.kC4PG012V Pilot.Nd95.kC4L2x Pilot.Nd95.kC4L3
    Pilot.Nd95.kC4L4 Pilot.Nd95.kC4L5 Pilot.Nd95.kC4L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob4 0)
      (hK 2 4 8 0 rfl (gx 8)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob5 0)
      (hK 2 5 8 1 rfl (gx 8))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob4 1)
      (hK 3 4 9 0 rfl (gx 9)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob5 1)
      (hK 3 5 9 1 rfl (gx 9))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob4 2)
      (hK 4 4 10 0 rfl ((gx 10).trans Pilot.Nd95.xC4L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob5 2)
      (hK 4 5 10 1 rfl ((gx 10).trans Pilot.Nd95.xC4L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob4 3)
      (hK 5 4 11 0 rfl ((gx 11).trans Pilot.Nd95.xC4L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob5 3)
      (hK 5 5 11 1 rfl ((gx 11).trans Pilot.Nd95.xC4L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob4 4)
      (hK 6 4 12 0 rfl (gx 12)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob5 4)
      (hK 6 5 12 1 rfl (gx 12))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob4 5)
      (hK 7 4 12 2 rfl (gx 12)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob5 5)
      (hK 7 5 12 3 rfl (gx 12))⟩
theorem hrec95 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t95.J,
        NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k j := by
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
end CutSound.SplitRec95
end
end
section
namespace CutSound.LowQ95F
theorem lowCert : LowCert 95 := Inst95G.lowCert95 (SplitRec95.hrec95 Inst95N.C95)
end CutSound.LowQ95F
end
section
namespace CutSound.LowAll14
open LogShort
theorem certs_of (c55 : LowCert 55) (c57 : LowCert 57) (c63 : LowCert 63) (c65 : LowCert 65)
    (c69 : LowCert 69) (c75 : LowCert 75) (c77 : LowCert 77) (c81 : LowCert 81) (c85 : LowCert 85)
    (c87 : LowCert 87) (c91 : LowCert 91) (c93 : LowCert 93) (c99 : LowCert 99) :
    ∀ q ∈ L25, 51 < q → LowCert q := by
  intro q hq h51
  have h : q = 9 ∨ q = 15 ∨ q = 21 ∨ q = 25 ∨ q = 27 ∨ q = 33 ∨ q = 35 ∨ q = 39 ∨ q = 45 ∨ q = 49 ∨ q = 51 ∨
      q = 55 ∨ q = 57 ∨ q = 63 ∨ q = 65 ∨ q = 69 ∨ q = 75 ∨ q = 77 ∨ q = 81 ∨ q = 85 ∨ q = 87 ∨ q = 91 ∨
      q = 93 ∨ q = 95 ∨ q = 99 := by
    simpa [L25] using hq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact absurd h51 (by norm_num)
  · exact c55
  · exact c57
  · exact c63
  · exact c65
  · exact c69
  · exact c75
  · exact c77
  · exact c81
  · exact c85
  · exact c87
  · exact c91
  · exact c93
  · exact LowQ95F.lowCert
  · exact c99
end CutSound.LowAll14
end
section
noncomputable section
namespace CutSound.EisG
open Finset CutSound.PDesc
section Plan
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem compX_one3 (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {j : ℕ} (hk : kd.getD j 0 = 3) (l b : ℕ) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am))
      m j 1 l b = LinkG.prjc S (ch j) A (a0 + l) b := by
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_neg (show ¬ (kd.getD j 0 = 2) by omega)]
  rfl
theorem compX_re3 (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {j j' : ℕ} (hj' : j + 1 = j') (hk : kd.getD j 0 = 3) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)) m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (ch j') a0 P0 W R1 A Am,
        LanePlan.aLev h (-1) (-1) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (ch j') a0 P0 W R1 A Am)⟩ := by
  subst hj'
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_neg (show ¬ (kd.getD j 0 = 2) by omega)]
  unfold LanePlan.pPlan
  rw [LanePlan.qOf_of_three hk]
theorem compX_im3 (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {i j : ℕ} (hij : j = i + 1) (hk : kd.getD j 0 = 2) (hki : kd.getD i 0 = 3) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)) m j =
      LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (ch j) a0 P0 W R1 A Am,
        LanePlan.aLev h (-1) (-1) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (ch j) a0 P0 W R1 A Am)⟩ := by
  subst hij
  unfold LaneQ.compX
  rw [if_neg (show ¬ (kd.getD (i + 1) 0 = 0) by omega), if_pos hk]
  show LaneQ.levPi (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m
    (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am) (i + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  unfold LanePlan.pPlan
  rw [LanePlan.qOf_of_three hki]
end Plan
section Dig
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
theorem d_one3 (TF : CompG.TabFacts q D.hs t kd) {j : ℕ} (hk : kd.getD j 0 = 3) (l b : ℕ) :
    CompG.dT q D t kd TF j 1 l b = LinkG.prjc (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b := by
  unfold CompG.dT CompG.dQ LanePlan.pPlanQ
  exact compX_one3 (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk l b
theorem d_re3 (TF : CompG.TabFacts q D.hs t kd) {j : ℕ} (hk : kd.getD j 0 = 3) (k l b : ℕ) :
    CompG.dT q D t kd TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul)
      (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      LanePlan.aLev D.hs (-1) (-1) D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold CompG.dT CompG.dQ LanePlan.pPlanQ
  exact congrFun (congrFun (congrFun (compX_re3 (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk) k) l) b
theorem d_im3 (TF : CompG.TabFacts q D.hs t kd) {i : ℕ} (hk : kd.getD (i + 1) 0 = 2) (hki : kd.getD i 0 = 3)
    (k l b : ℕ) :
    CompG.dT q D t kd TF (i + 1) k l b = LaneQ.levPi ⟨OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul)
      (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap),
      LanePlan.aLev D.hs (-1) (-1) D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0
          (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
          (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
          (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))⟩ k l b := by
  unfold CompG.dT CompG.dQ LanePlan.pPlanQ
  exact congrFun (congrFun (congrFun (compX_im3 (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk hki) k) l) b
end Dig
theorem te00 : ChainPXS.TwOK true 0 1 0 := by
  unfold ChainPXS.TwOK
  exact Or.inl ⟨rfl, rfl, rfl⟩
section Chain
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem cxrep_ofX (S : LinkG.Slot G h) {eis : Bool} {tau w a0 n : ℕ} {cr ci : G → ℤ}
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
theorem cx_wordsE (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {cr ci : G → ℤ}
    (hb : ∀ x, ChainCXS.pnb true (cr x) (ci x) 1) {P0 W R1 A Am : G → ℕ → ℕ} {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hr : PWord95.CoordRep S w cr a0 n P0 W R1 A Am g.P0r g.Wr g.Rr g.Ar g.Mr re.P0 re.W re.R1 re.A re.Am)
    (hi : PWord95.CoordRep S w ci a0 n P0 W R1 A Am g.P0i g.Wi g.Ri g.Ai g.Mi im.P0 im.W im.R1 im.A im.Am)
    (k23 : ChainCXS.okOf23 true 0 h w g re im = true) (kA : ChainCXS.okOfA true 0 h w g re im = true)
    (GB : Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyCX true 0 h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F)) =
      ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩
        (LanePlan.aLev h (-1) (-1) n (n + 1) n n (n + 1) ⟨m2, m3, m4, m5, m6, m7⟩
          (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) := by
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ S hb a0 n P0 W R1 A Am
  have D : ChainCXS.DomX true 0 1 0 (Pilot.CheckP.xsgOf true 0 g)
      (ChainCXS.xinOf true 1 0 0 n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am))
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am) (DomQ.gQ S a0 n P0 W R1 A Am) :=
    ⟨ChainCXS.xsgt_of true 1 0 0 n (n + 1) n n (n + 1) g _, te00, rfl, rfl, rfl, rfl, rfl, rfl,
      dp, dw, dr, da, dm⟩
  have e := ChainCXS.bodyCX_bias te00 h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ g re im
    (ChainCXS.xinOf true 1 0 0 n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) o3 o4 o5 o6 o7 o75
    (ChainCXS.xw_of true 0 1 0 te00 (cxrep_ofX S hr hi k23 kA _) k23 kA)
    (ChainCXS.sokcx_of_dom hbw _ D GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7)
  have C : ChainLinkCG.AChain h (-1) (-1) n (n + 1) n n (n + 1) ⟨m2, m3, m4, m5, m6, m7⟩
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)
      (ChainCXS.cxLevT true 1 0 h (Pilot.CheckP.xsgOf true 0 g)
        (ChainCXS.xinOf true 1 0 0 n (n + 1) n n (n + 1) g (OrdQD.ctQ S cr ci a0 P0 W R1 A Am))
        ⟨m2, m3, m4, m5, m6, m7⟩) :=
    ChainCXS.eis_achain_cx h (ChainCXS.xsgt_of true 1 0 0 n (n + 1) n n (n + 1) g
      (OrdQD.ctQ S cr ci a0 P0 W R1 A Am)) ⟨m2, m3, m4, m5, m6, m7⟩ n rfl rfl
  exact e.trans (congrArg (ChainCXS.cxWords h w ⟨m2, m3, m4, m5, m6, m7⟩)
    (ChainCXS.achain_unique C (LanePlan.aLev_achain h (-1) (-1) n (n + 1) n n (n + 1) _ _)))
end Chain
theorem rmul_krE (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkCG.rmul h La Lb 1 0 (-1) ar ai br bi l s =
      ChainLinkT.rmulT h La Lb (ChainCXS.krc true 1 0).a1 (ChainCXS.krc true 1 0).a2 (ChainCXS.krc true 1 0).a3
        (ChainCXS.krc true 1 0).b1 (ChainCXS.krc true 1 0).b2 (ChainCXS.krc true 1 0).b3 ar ai br bi l s := by
  simp only [ChainCXS.krc, Bool.cond_true, neg_zero, add_zero]
  exact (ChainCXS.rmulT_untw h La Lb 1 0 (-1) ar ai br bi l s).symm
theorem rmul_kiE (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkCG.rmul h La Lb 0 1 (-1) ar ai br bi l s =
      ChainLinkT.rmulT h La Lb (ChainCXS.kic true 1 0).a1 (ChainCXS.kic true 1 0).a2 (ChainCXS.kic true 1 0).a3
        (ChainCXS.kic true 1 0).b1 (ChainCXS.kic true 1 0).b2 (ChainCXS.kic true 1 0).b3 ar ai br bi l s := by
  simp only [ChainCXS.kic, Bool.cond_true, sub_zero]
  exact (ChainCXS.rmulT_untw h La Lb 0 1 (-1) ar ai br bi l s).symm
theorem achain_domE {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev}
    {J : ChainG.GIn} (C : ChainLinkCG.AChain h (-1) (-1) n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom true T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom true T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom true T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom true T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom true T.Amre T.Amim (SokG.castA J.am)) :
    ChainCXS.NDom true X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) ∧
    ChainCXS.NDom true X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) ∧
    ChainCXS.NDom true X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) ∧
    ChainCXS.NDom true X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) ∧
    ChainCXS.NDom true X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) ∧
    ChainCXS.NDom true X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) := by
  have L2 : ChainCXS.NDom true X.r2 X.i2 (SokG.castA (ChainG.g2 h J)) := by
    rw [SokC.g2_cast, e0, ew, er]
    intro l s
    rw [C.r2 l s, C.i2 l s, rmul_krE, rmul_krE, rmul_kiE, rmul_kiE]
    exact ChainCXS.pnb_add (ChainCXS.pnb_rmulT te00 dp dw l s)
      (ChainCXS.pnb_rmulT te00 dr (ChainCXS.pnb_lsh dr) l s)
  have L3 : ChainCXS.NDom true X.r3 X.i3 (SokG.castA (ChainG.g3 h J m)) := by
    have q := ChainCXS.lev_step te00 L2 dm (fun l s => (C.r3 l s).trans (rmul_krE _ _ _ _ _ _ _ l s))
      (fun l s => (C.i3 l s).trans (rmul_kiE _ _ _ _ _ _ _ l s))
    rw [← em] at q
    exact q
  have L4 : ChainCXS.NDom true X.r4 X.i4 (SokG.castA (ChainG.g4 h J m)) :=
    ChainCXS.lev_step te00 L2 L2 (fun l s => (C.r4 l s).trans (rmul_krE _ _ _ _ _ _ _ l s))
      (fun l s => (C.i4 l s).trans (rmul_kiE _ _ _ _ _ _ _ l s))
  have dA : ChainCXS.NDom true (Layout.lsh T.Are) (Layout.lsh T.Aim) (SokG.castA (Layout.lsh J.av)) := by
    rw [SokG.castA_lsh]
    exact ChainCXS.pnb_lsh da
  have L5 : ChainCXS.NDom true X.r5 X.i5 (SokG.castA (ChainG.g5 h J m)) := by
    have q := ChainCXS.lev_step te00 L4 dA (fun l s => (C.r5 l s).trans (rmul_krE _ _ _ _ _ _ _ l s))
      (fun l s => (C.i5 l s).trans (rmul_kiE _ _ _ _ _ _ _ l s))
    rw [← ea] at q
    exact q
  have L6 : ChainCXS.NDom true X.r6 X.i6 (SokG.castA (ChainG.g6 h J m)) :=
    ChainCXS.lev_step te00 L4 L2 (fun l s => (C.r6 l s).trans (rmul_krE _ _ _ _ _ _ _ l s))
      (fun l s => (C.i6 l s).trans (rmul_kiE _ _ _ _ _ _ _ l s))
  have L7 : ChainCXS.NDom true X.r7 X.i7 (SokG.castA (ChainG.g7 h J m)) :=
    ChainCXS.lev_step te00 L5 L2 (fun l s => (C.r7 l s).trans (rmul_krE _ _ _ _ _ _ _ l s))
      (fun l s => (C.i7 l s).trans (rmul_kiE _ _ _ _ _ _ _ l s))
  exact ⟨L2, L3, L4, L5, L6, L7⟩
theorem pair_bndE {h n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT} {X : ChainLinkCG.PLev}
    {J : ChainG.GIn} (C : ChainLinkCG.AChain h (-1) (-1) n0 nw nr na nm m T X)
    (e0 : J.n0 = n0) (ew : J.nw = nw) (er : J.nr = nr) (ea : J.na = na) (em : J.nm = nm)
    (dp : ChainCXS.NDom true T.P0re T.P0im (SokG.castA J.p0))
    (dw : ChainCXS.NDom true T.Wre T.Wim (SokG.castA J.wv))
    (dr : ChainCXS.NDom true T.R1re T.R1im (SokG.castA J.r1))
    (da : ChainCXS.NDom true T.Are T.Aim (SokG.castA J.av))
    (dm : ChainCXS.NDom true T.Amre T.Amim (SokG.castA J.am)) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) ∧
      |LaneQ.levPi ⟨T, X⟩ k l s| ≤ (Out95G.gk h J m k l s : ℤ) := by
  obtain ⟨L2, L3, L4, L5, L6, L7⟩ := achain_domE C e0 ew er ea em dp dw dr da dm
  intro k h2 h7 l s
  interval_cases k
  · exact ChainCXS.pnb_r (L2 l s)
  · exact ChainCXS.pnb_r (L3 l s)
  · exact ChainCXS.pnb_r (L4 l s)
  · exact ChainCXS.pnb_r (L5 l s)
  · exact ChainCXS.pnb_r (L6 l s)
  · exact ChainCXS.pnb_r (L7 l s)
theorem lev_lt {h b w : ℕ} {J : ChainG.GIn} {m : ChainG.Len} {P : LaneQ.PIn} (GB : Out95G.GBd h b J m)
    (hbw : b + 2 ≤ w)
    (B : ∀ k, 2 ≤ k → k ≤ 7 → ∀ l s, |LaneQ.levPr P k l s| ≤ (Out95G.gk h J m k l s : ℤ) ∧
      |LaneQ.levPi P k l s| ≤ (Out95G.gk h J m k l s : ℤ)) (n : ℕ) :
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < LaneQ.mlk n m k, ∀ s < h,
      |LaneQ.levPr P k l s| < 2 ^ (w - 2) ∧ |LaneQ.levPi P k l s| < 2 ^ (w - 2) := by
  intro k h2 h7 l hl s hs
  have gk := Out95G.gb_k GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
  obtain ⟨b1, b2⟩ := B k h2 h7 l s
  have g' : ((Out95G.gk h J m k l s : ℕ) : ℤ) < 2 ^ b := by
    exact_mod_cast gk
  exact ⟨CompG.zlt (lt_of_le_of_lt b1 g') (by omega), CompG.zlt (lt_of_le_of_lt b2 g') (by omega)⟩
set_option maxHeartbeats 8000000 in
theorem ok23_eqE (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX23 true 0 h w cs g re im (fun ok _ _ _ _ => ok) = ChainCXS.okOf23 true 0 h w g re im := by
  rw [ChainCXS.bodyCX23_eq te00]
  simp only [Pilot.ChainPX.chainCX23, Pilot.ChainPX.karaX, ChainUW.natStrict_eq]
set_option maxHeartbeats 8000000 in
theorem okA_eqE (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.CheckP.bodyCX47 true 0 h w cs g re im V I (fun ok _ => ok) = ChainCXS.okOfA true 0 h w g re im := by
  rw [ChainCXS.bodyCX47_eq te00]
  simp only [Pilot.ChainPX.chainCX47, Pilot.ChainPX.karaX, Pilot.ChainPX.premul, ChainUW.natStrict_eq]
theorem box23_okE (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX23 true 0 h w cs g re im
      (fun ok _ _ _ _ => ok)) = ChainCXS.okOf23 true 0 h w g re im := by
  rw [Bridge95.cstS_cps]
  exact ok23_eqE h w _ g re im
section Real
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
set_option maxHeartbeats 1000000 in
theorem r_wordsN (S : LinkG.Slot G h) {w b a0 n : ℕ} (hbw : b + 2 ≤ w) (hw : 0 < w) (hh : 0 < h)
    (hlb : 2 ≤ 2 * h * w) (m2 m3 m4 m5 m6 m7 : ℕ) (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m4)
    (o6 : m6 ≤ m4) (o7 : m7 ≤ m6) (o75 : m7 ≤ m5) {c : G → ℤ} (hc : ∀ x, |c x| ≤ 1)
    {P0 W R1 A Am : G → ℕ → ℕ} {s0 sw sr sa sm negPW : Bool} (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    {x : Pilot.Check95.WR}
    (H : PWord95.CoordRep S w c a0 n P0 W R1 A Am s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am)
    (hx : x.toList.all (fun v => Nat.ble 1 v) = true)
    (GB : Out95G.GBd h b (DomQ.gQ S a0 n P0 W R1 A Am) ⟨m2, m3, m4, m5, m6, m7⟩) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyR 0 h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      ChainCXS.rcWords h w ⟨m2, m3, m4, m5, m6, m7⟩ 1 (OrdQD.irQ S c a0 n P0 W R1 A Am) := by
  have pos : ∀ v ∈ x.toList, 1 ≤ v := fun v hv => Nat.le_of_ble_eq_true (List.all_eq_true.mp hx v hv)
  have p0 : 1 ≤ x.P0 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pW : 1 ≤ x.W := pos _ (by simp [Pilot.Check95.WR.toList])
  have pR : 1 ≤ x.R1 := pos _ (by simp [Pilot.Check95.WR.toList])
  have pA : 1 ≤ x.A := pos _ (by simp [Pilot.Check95.WR.toList])
  have pM : 1 ≤ x.Am := pos _ (by simp [Pilot.Check95.WR.toList])
  refine ChainCXS.bodyR_fix 0 h w hw hh hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7 o75 1 (ChainCXS.fc0 h w)
    negPW s0 sw sr sa sm hneg (OrdQD.irQ S c a0 n P0 W R1 A Am) x ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ChainR.TR h w m2 x.P0
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv s0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.p0 p0
  · show ChainR.TR h w m2 (x.W * Pilot.CheckP.foldC 0 h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sw (fun l b => LinkG.prjc S c W (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.wv pW)
  · show ChainR.TR h w m2 x.R1
      (Layout.enc ((2:ℤ) ^ w) h n (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b)))
    rw [ChainCXS.enc_sv]
    exact Out95G.stw_of H.r1 pR
  · show ChainR.TR h w m2 (x.R1 * (Pilot.CheckP.foldC 0 h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sr (fun l b => LinkG.prjc S c R1 (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.R1 * (Pilot.CheckP.foldC 0 h w * 2 ^ (2 * h * w)) =
        x.R1 * 2 ^ (2 * h * w) * Pilot.CheckP.foldC 0 h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.r1 pR))
  · show ChainR.TR h w m4 (x.A * (Pilot.CheckP.foldC 0 h w <<< (2 * h * w)))
      (Layout.enc ((2:ℤ) ^ w) h (1 + n) (Layout.lsh (GaussG.zsv sa (fun l b => LinkG.prjc S c A (a0 + l) b))) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [SokC.lsh_sv, ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr, Nat.shiftLeft_eq,
      show x.A * (Pilot.CheckP.foldC 0 h w * 2 ^ (2 * h * w)) =
        x.A * 2 ^ (2 * h * w) * Pilot.CheckP.foldC 0 h w by ring]
    exact ChainCXS.stw_mulc _ (ChainCXS.stw_lsh (Out95G.stw_of H.av pA))
  · show ChainR.TR h w m2 (x.Am * Pilot.CheckP.foldC 0 h w)
      (Layout.enc ((2:ℤ) ^ w) h (n + 1) (GaussG.zsv sm (fun l b => LinkG.prjc S c Am (a0 + l) b)) *
        (((2:ℤ) ^ w) ^ h + 1))
    rw [ChainCXS.enc_sv, ← ChainCXS.fc0 h w, ← ChainCXS.sgv_mulr]
    exact ChainCXS.stw_mulc _ (Out95G.stw_of H.am pM)
  · exact ChainCXS.sokc_of_dom hbw (Or.inl rfl) _ _
      (ChainCXS.domIn_sg s0 sw sr sa sm (DomQ.domIn_irQ S hc a0 n P0 W R1 A Am))
      GB.b2 GB.b3 GB.b4 GB.b5 GB.b6 GB.b7
end Real
abbrev CRep (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (TF : CompG.TabFacts q D.hs t kd)
    (c : (ZMod q)ˣ → ℤ) (s0 sw sr sa sm : Bool) (x : Pilot.Check95.WR) : Prop :=
  PWord95.CoordRep (ClassQ.slotQ t q D.hs kd TF.res TF.mul) D.w c D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap) s0 sw sr sa sm x.P0 x.W x.R1 x.A x.Am
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem crep_of (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) {j i pre F : ℕ}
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
    CRep q D t kd W.TF (ClassQ.chq t j) s0 sw sr sa sm x :=
  BoxG.coord_wr hE (PWordG.coordW (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) W.TC (fun _ => rfl) W.WC W.C
    W.hR3 W.hcap hj hpm hic hpt hpre W.N.hlb hF s0 sw sr sa sm)
theorem one_lt3 (TF : CompG.TabFacts q D.hs t kd)
    (gs : ∀ r < 3, ∀ l b, ∑ x ∈ Finset.univ.filter
      (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      PairTree.Pa (ClassQ.kq q) D.R Node.cap r x (D.a0 + l) < 2 ^ D.fsG)
    {j w : ℕ} (hj : j < t.J) (hk : kd.getD j 0 = 3) (h3 : 3 * 2 ^ D.fsG ≤ 2 ^ (w - 2)) (l b : ℕ) :
    |CompG.dT q D t kd TF j 1 l b| < 2 ^ (w - 2) := by
  rw [d_one3 TF hk l b]
  have h1 := DomQ.prj_le (ClassQ.slotQ t q D.hs kd TF.res TF.mul) (DomQ.chq_abs TF.res TF.chk hj)
    (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (D.a0 + l) b
  have hs : ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) < 3 * 2 ^ D.fsG := by
    simp only [PArr.fk1_pa, Finset.sum_add_distrib]
    have a0 := gs 0 (by norm_num) l b
    have a1 := gs 1 (by norm_num) l b
    have a2 := gs 2 (by norm_num) l b
    omega
  have hs' : ((∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => (ClassQ.slotQ t q D.hs kd TF.res TF.mul).sl x = b),
      ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1 x (D.a0 + l) : ℕ) : ℤ) < 3 * 2 ^ D.fsG := by
    exact_mod_cast hs
  have h3' : ((3 * 2 ^ D.fsG : ℕ) : ℤ) ≤ ((2 ^ (w - 2) : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h3'
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hs' h3')
set_option maxHeartbeats 4000000 in
theorem eis_ok (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompG.GInfo q D t kd W.TF) {j e e' : ℕ} {g : Pilot.CheckP.CXSg}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (hO' : (p.outs o).getD (j + 1) [] = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL
      (Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D.hs D.w cs g
        (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))))
    (Hr : CRep q D t kd W.TF (ClassQ.chq t j) g.P0r g.Wr g.Rr g.Ar g.Mr (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (Hi : CRep q D t kd W.TF (ClassQ.chq t (j + 1)) g.P0i g.Wi g.Ri g.Ai g.Mi (o.getD e' ⟨0, 0, 0, 0, 0⟩))
    (hj : j + 1 < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 3) (hk' : kd.getD (j + 1) 0 = 2)
    (b23 : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyCX23 true 0 D.hs D.w
      cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true)
    {cs : Pilot.ChainH.CS} {V I : ℕ}
    (bA : Pilot.CheckP.bodyCX47 true 0 D.hs D.w cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) V I
      (fun ok _ => ok) = true)
    (hpos : p.pos1.getD j true = g.Ar) (hpos' : p.pos1.getD (j + 1) true = g.Ai) :
    CompG.CompOK p o (CompG.dT q D t kd W.TF) j ∧ CompG.CompOK p o (CompG.dT q D t kd W.TF) (j + 1) := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have hj0 : j < t.J := by omega
  have k23 : ChainCXS.okOf23 true 0 D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true :=
    (box23_okE D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 g (o.getD e ⟨0, 0, 0, 0, 0⟩)
      (o.getD e' ⟨0, 0, 0, 0, 0⟩)).symm.trans b23
  have kA : ChainCXS.okOfA true 0 D.hs D.w g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) = true :=
    (okA_eqE D.hs D.w cs g (o.getD e ⟨0, 0, 0, 0, 0⟩) (o.getD e' ⟨0, 0, 0, 0, 0⟩) V I).symm.trans bA
  have hpnb : ∀ x, ChainCXS.pnb true (ClassQ.chq t j x) (ClassQ.chq t (j + 1) x) 1 := fun x =>
    DomQ.pnb_eis W.TF.res W.TF.chk hj0 hk x
  have hcx := cx_wordsE (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75 hpnb (g := g)
    (re := o.getD e ⟨0, 0, 0, 0, 0⟩) (im := o.getD e' ⟨0, 0, 0, 0, 0⟩) Hr Hi k23 kA GI.GB
  have L1 := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.evenL hcx).trans (ChainCXS.evenL_cx D.hs D.w _ _)))
  have L2 := hO'.trans (congrArg (List.cons (o.getD e' ⟨0, 0, 0, 0, 0⟩).A)
    ((congrArg Pilot.NodesPK.oddL hcx).trans (ChainCXS.oddL_cx D.hs D.w _ _)))
  obtain ⟨n0, nw, nr, na, nm⟩ := BoxG.gq_ns (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  obtain ⟨dp, dw, dr, da, dm⟩ := DomQ.ndom_ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) hpnb D.a0 D.n
    (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
    (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
    (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)
  have B := pair_bndE (LanePlan.aLev_achain D.hs (-1) (-1) D.n (D.n + 1) D.n D.n (D.n + 1)
    ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ (OrdQD.ctQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (ClassQ.chq t j)
      (ClassQ.chq t (j + 1)) D.a0 (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap) (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1) (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap)))
    n0 nw nr na nm dp dw dr da dm
  have HL := lev_lt GI.GB w2 B D.n
  have F1 := CompG.comp_fields (o := o) X (d := CompG.dT q D t kd W.TF) (j := j) (JF.lbj j hj0 h1j)
    (JF.wj j hj0 h1j) (JF.bj j hj0 h1j) (by omega)
    (fun k h2 h7 => by rw [L1]; exact Out95G.cxR_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => (HL k h2 h7 l hl s hs).1) (fun k l b => d_re3 W.TF hk k l b)
  have F2 := CompG.comp_fields (o := o) X (d := CompG.dT q D t kd W.TF) (j := j + 1) (JF.lbj (j + 1) hj (by omega))
    (JF.wj (j + 1) hj (by omega)) (JF.bj (j + 1) hj (by omega)) (by omega)
    (fun k h2 h7 => by rw [L2]; exact Out95G.cxI_get D.hs D.w D.n _ _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => (HL k h2 h7 l hl s hs).2) (fun k l b => d_im3 W.TF hk' hk k l b)
  obtain ⟨pAr, pAi⟩ := BoxG.okA_pos kA
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  have hA2 : ((p.outs o).getD (j + 1) []).getD 0 0 = (o.getD e' ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO').trans rfl
  refine ⟨⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩, ⟨?_, F2.1, F2.2.1, fun k h1 h7 l hl b hb => ?_⟩⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj0 h1j) (JF.lbj j hj0 h1j) (PWord95.CoordRep.av Hr pAr)
      (fun l b _ => (d_one3 W.TF hk l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj0 h1j]
      exact one_lt3 W.TF GI.gs hj0 hk fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
  · rw [hA2, hpos']
    exact One95.one_of X.pn1 X.phs (JF.wj (j + 1) hj (by omega)) (JF.lbj (j + 1) hj (by omega))
      (PWord95.CoordRep.av Hi pAi) (fun l b _ => (CompG.d_one W.TF (Or.inr (Or.inr ⟨hk', by omega⟩)) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj (j + 1) hj (by omega)]
      exact CompG.one_lt' W.TF GI.gs hj (Or.inr (Or.inr ⟨hk', by omega⟩)) fsG1 l b
    · exact F2.2.2 k hk2 h7 l hl b hb
set_option maxHeartbeats 4000000 in
theorem real_okN (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompG.GInfo q D t kd W.TF) {j e : ℕ} {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : CRep q D t kd W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 0)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyR 0 D.hs D.w cs negPW
      (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompG.dT q D t kd W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have px : (o.getD e ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true :=
    (BoxG.boxR_ok D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)).symm.trans hx
  have hrw := r_wordsN (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (w := D.w) (b := D.bG) (a0 := D.a0)
    (n := D.n) w2 (by omega) hs0 hlb2 D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 o3 o4 o5 o6 o7 o75
    (DomQ.chq_abs W.TF.res W.TF.chk hj) hneg H px GI.GB
  have L := hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) hrw)
  have RB := Out95G.real_dom (h := D.hs) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
    (DomQ.domIn_irQ (ClassQ.slotQ t q D.hs kd W.TF.res W.TF.mul) (DomQ.chq_abs W.TF.res W.TF.chk hj) D.a0 D.n
      (ChainLinkG.P0c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Wc (ClassQ.kq q) D.R Node.cap)
      (ChainLinkG.R1c (ClassQ.kq q) D.R Node.cap) (ChainLinkG.Fk (ClassQ.kq q) D.R D.M Node.cap 1)
      (ChainLinkG.Amc (ClassQ.kq q) D.R D.M Node.cap))
  have F1 := CompG.comp_fields (o := o) X (d := CompG.dT q D t kd W.TF) (j := j) (JF.lbj j hj h1j) (JF.wj j hj h1j)
    (JF.bj j hj h1j) (by omega)
    (fun k h2 h7 => by rw [L]; exact Out95G.r_get D.hs D.w D.n _ _ _ k h2 h7)
    (fun k h2 h7 l hl s hs => by
      have gk := Out95G.gb_k GI.GB k h2 h7 l (by interval_cases k <;> exact hl) s hs
      have g' : ((Out95G.gk D.hs (CompG.gQD q D t kd W.TF) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l s : ℕ) : ℤ) <
          2 ^ D.bG := by
        exact_mod_cast gk
      exact CompG.zlt (lt_of_le_of_lt (RB k h2 h7 l s) g') (by omega))
    (fun k l b => CompG.d_r W.TF hk k l b)
  have hA1 : ((p.outs o).getD j []).getD 0 0 = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :=
    (congrArg (fun L => List.getD L 0 0) hO).trans rfl
  refine ⟨?_, F1.1, F1.2.1, fun k h1 h7 l hl b hb => ?_⟩
  · rw [hA1, hpos]
    exact One95.one_of X.pn1 X.phs (JF.wj j hj h1j) (JF.lbj j hj h1j)
      (PWord95.CoordRep.av H (BoxG.x_posA px)) (fun l b _ => (CompG.d_one W.TF (Or.inl hk) l b).symm)
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [JF.wj j hj h1j]
      exact CompG.one_lt' W.TF GI.gs hj (Or.inl hk) fsG1 l b
    · exact F1.2.2 k hk2 h7 l hl b hb
end Comp
end CutSound.EisG
end
end
section
namespace Pilot.Nd55
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 0 [0, 8]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 0 [15, 16]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 0 [23, 24]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 0 [31, 39]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 1 [4, 11]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 1 [12, 19]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 1 [20, 27]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 1 [28, 35]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 2 [2, 6]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 2 [10, 14]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 2 [25, 29]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 2 [33, 37]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 3 [3, 5]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 3 [13, 18]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 3 [21, 26]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 3 [34, 36]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 4 [1, 7]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 4 [9, 17]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 4 [22, 30]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 0 16379 16384 4 [32, 38]
    (fldAt 0 1572384 (Pilot.Th55.tlWf 0)) (fldAt 0 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 0 [0, 8]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 0 [15, 16]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 0 [23, 24]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 0 [31, 39]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 1 [4, 11]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 1 [12, 19]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 1 [20, 27]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 1 [28, 35]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 2 [2, 6]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 2 [10, 14]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 2 [25, 29]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 2 [33, 37]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 3 [3, 5]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 3 [13, 18]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 3 [21, 26]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 3 [34, 36]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 4 [1, 7]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 4 [9, 17]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 4 [22, 30]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 16379 16379 16384 4 [32, 38]
    (fldAt 1572384 1572384 (Pilot.Th55.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 0 [0, 8]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 0 [15, 16]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 0 [23, 24]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 0 [31, 39]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 1 [4, 11]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 1 [12, 19]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 1 [20, 27]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 1 [28, 35]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 2 [2, 6]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 2 [10, 14]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 2 [25, 29]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 2 [33, 37]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 3 [3, 5]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 3 [13, 18]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 3 [21, 26]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 3 [34, 36]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 4 [1, 7]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 4 [9, 17]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 4 [22, 30]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 32758 16379 16384 4 [32, 38]
    (fldAt 3144768 1572384 (Pilot.Th55.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 0 [0, 8]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 0 [15, 16]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 0 [23, 24]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 0 [31, 39]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 1 [4, 11]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 1 [12, 19]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 1 [20, 27]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 1 [28, 35]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 2 [2, 6]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 2 [10, 14]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 2 [25, 29]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 2 [33, 37]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 3 [3, 5]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 3 [13, 18]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 3 [21, 26]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 3 [34, 36]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 4 [1, 7]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 4 [9, 17]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 4 [22, 30]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 49137 16379 16384 4 [32, 38]
    (fldAt 4717152 1572384 (Pilot.Th55.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 0 [0, 8]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 0 [15, 16]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 0 [23, 24]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 0 [31, 39]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 1 [4, 11]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 1 [12, 19]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 1 [20, 27]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 1 [28, 35]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 2 [2, 6]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 2 [10, 14]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 2 [25, 29]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 2 [33, 37]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 3 [3, 5]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 3 [13, 18]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 3 [21, 26]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 3 [34, 36]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 4 [1, 7]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 4 [9, 17]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 4 [22, 30]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65516 15 16384 4 [32, 38]
    (fldAt 6289536 1440 (Pilot.Th55.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th55.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 0 [0, 8]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 0 [15, 16]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 0 [23, 24]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 0 [31, 39]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 1 [4, 11]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 1 [12, 19]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 1 [20, 27]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 1 [28, 35]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 2 [2, 6]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 2 [10, 14]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 2 [25, 29]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 2 [33, 37]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 3 [3, 5]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 3 [13, 18]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 3 [21, 26]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 3 [34, 36]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 4 [1, 7]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 4 [9, 17]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 4 [22, 30]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 65531 16379 16384 4 [32, 38]
    (fldAt 3319776 1572384 (Pilot.Th55.tlWf 1)) (fldAt 3319776 1572384 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 0 [0, 8]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_15 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 0 [15, 16]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_23 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 0 [23, 24]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_31 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 0 [31, 39]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 1 [4, 11]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_12 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 1 [12, 19]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 1 [20, 27]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_28 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 1 [28, 35]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 2 [2, 6]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_10 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 2 [10, 14]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 2 [25, 29]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_33 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 2 [33, 37]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 3 [3, 5]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 3 [13, 18]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 3 [21, 26]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_34 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 3 [34, 36]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 4 [1, 7]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 4 [9, 17]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_22 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 4 [22, 30]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_32 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t55 XsP R1P 81910 14571 14576 4 [32, 38]
    (fldAt 4892160 1398816 (Pilot.Th55.tlWf 1)) (fldAt 4892160 1398816 (Pilot.Th55.thWf 1)) = true := by
  decide +kernel
end Pilot.Nd55
end
section
noncomputable section
namespace CutSound.Inst55N
def ws55 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 8]⟩, ⟨0, 0, 16379, 16384, 0, [15, 16]⟩, ⟨0, 0, 16379, 16384, 0, [23, 24]⟩,
   ⟨0, 0, 16379, 16384, 0, [31, 39]⟩, ⟨0, 0, 16379, 16384, 1, [4, 11]⟩, ⟨0, 0, 16379, 16384, 1, [12, 19]⟩,
   ⟨0, 0, 16379, 16384, 1, [20, 27]⟩, ⟨0, 0, 16379, 16384, 1, [28, 35]⟩, ⟨0, 0, 16379, 16384, 2, [2, 6]⟩,
   ⟨0, 0, 16379, 16384, 2, [10, 14]⟩, ⟨0, 0, 16379, 16384, 2, [25, 29]⟩, ⟨0, 0, 16379, 16384, 2, [33, 37]⟩,
   ⟨0, 0, 16379, 16384, 3, [3, 5]⟩, ⟨0, 0, 16379, 16384, 3, [13, 18]⟩, ⟨0, 0, 16379, 16384, 3, [21, 26]⟩,
   ⟨0, 0, 16379, 16384, 3, [34, 36]⟩, ⟨0, 0, 16379, 16384, 4, [1, 7]⟩, ⟨0, 0, 16379, 16384, 4, [9, 17]⟩,
   ⟨0, 0, 16379, 16384, 4, [22, 30]⟩, ⟨0, 0, 16379, 16384, 4, [32, 38]⟩, ⟨0, 16379, 16379, 16384, 0, [0, 8]⟩,
   ⟨0, 16379, 16379, 16384, 0, [15, 16]⟩, ⟨0, 16379, 16379, 16384, 0, [23, 24]⟩,
   ⟨0, 16379, 16379, 16384, 0, [31, 39]⟩, ⟨0, 16379, 16379, 16384, 1, [4, 11]⟩,
   ⟨0, 16379, 16379, 16384, 1, [12, 19]⟩, ⟨0, 16379, 16379, 16384, 1, [20, 27]⟩,
   ⟨0, 16379, 16379, 16384, 1, [28, 35]⟩, ⟨0, 16379, 16379, 16384, 2, [2, 6]⟩, ⟨0, 16379, 16379, 16384, 2, [10, 14]⟩,
   ⟨0, 16379, 16379, 16384, 2, [25, 29]⟩, ⟨0, 16379, 16379, 16384, 2, [33, 37]⟩, ⟨0, 16379, 16379, 16384, 3, [3, 5]⟩,
   ⟨0, 16379, 16379, 16384, 3, [13, 18]⟩, ⟨0, 16379, 16379, 16384, 3, [21, 26]⟩,
   ⟨0, 16379, 16379, 16384, 3, [34, 36]⟩, ⟨0, 16379, 16379, 16384, 4, [1, 7]⟩, ⟨0, 16379, 16379, 16384, 4, [9, 17]⟩,
   ⟨0, 16379, 16379, 16384, 4, [22, 30]⟩, ⟨0, 16379, 16379, 16384, 4, [32, 38]⟩, ⟨0, 32758, 16379, 16384, 0, [0, 8]⟩,
   ⟨0, 32758, 16379, 16384, 0, [15, 16]⟩, ⟨0, 32758, 16379, 16384, 0, [23, 24]⟩,
   ⟨0, 32758, 16379, 16384, 0, [31, 39]⟩, ⟨0, 32758, 16379, 16384, 1, [4, 11]⟩,
   ⟨0, 32758, 16379, 16384, 1, [12, 19]⟩, ⟨0, 32758, 16379, 16384, 1, [20, 27]⟩,
   ⟨0, 32758, 16379, 16384, 1, [28, 35]⟩, ⟨0, 32758, 16379, 16384, 2, [2, 6]⟩, ⟨0, 32758, 16379, 16384, 2, [10, 14]⟩,
   ⟨0, 32758, 16379, 16384, 2, [25, 29]⟩, ⟨0, 32758, 16379, 16384, 2, [33, 37]⟩, ⟨0, 32758, 16379, 16384, 3, [3, 5]⟩,
   ⟨0, 32758, 16379, 16384, 3, [13, 18]⟩, ⟨0, 32758, 16379, 16384, 3, [21, 26]⟩,
   ⟨0, 32758, 16379, 16384, 3, [34, 36]⟩, ⟨0, 32758, 16379, 16384, 4, [1, 7]⟩, ⟨0, 32758, 16379, 16384, 4, [9, 17]⟩,
   ⟨0, 32758, 16379, 16384, 4, [22, 30]⟩, ⟨0, 32758, 16379, 16384, 4, [32, 38]⟩, ⟨0, 49137, 16379, 16384, 0, [0, 8]⟩,
   ⟨0, 49137, 16379, 16384, 0, [15, 16]⟩, ⟨0, 49137, 16379, 16384, 0, [23, 24]⟩,
   ⟨0, 49137, 16379, 16384, 0, [31, 39]⟩, ⟨0, 49137, 16379, 16384, 1, [4, 11]⟩,
   ⟨0, 49137, 16379, 16384, 1, [12, 19]⟩, ⟨0, 49137, 16379, 16384, 1, [20, 27]⟩,
   ⟨0, 49137, 16379, 16384, 1, [28, 35]⟩, ⟨0, 49137, 16379, 16384, 2, [2, 6]⟩, ⟨0, 49137, 16379, 16384, 2, [10, 14]⟩,
   ⟨0, 49137, 16379, 16384, 2, [25, 29]⟩, ⟨0, 49137, 16379, 16384, 2, [33, 37]⟩, ⟨0, 49137, 16379, 16384, 3, [3, 5]⟩,
   ⟨0, 49137, 16379, 16384, 3, [13, 18]⟩, ⟨0, 49137, 16379, 16384, 3, [21, 26]⟩,
   ⟨0, 49137, 16379, 16384, 3, [34, 36]⟩, ⟨0, 49137, 16379, 16384, 4, [1, 7]⟩, ⟨0, 49137, 16379, 16384, 4, [9, 17]⟩,
   ⟨0, 49137, 16379, 16384, 4, [22, 30]⟩, ⟨0, 49137, 16379, 16384, 4, [32, 38]⟩, ⟨0, 65516, 15, 16384, 0, [0, 8]⟩,
   ⟨0, 65516, 15, 16384, 0, [15, 16]⟩, ⟨0, 65516, 15, 16384, 0, [23, 24]⟩, ⟨0, 65516, 15, 16384, 0, [31, 39]⟩,
   ⟨0, 65516, 15, 16384, 1, [4, 11]⟩, ⟨0, 65516, 15, 16384, 1, [12, 19]⟩, ⟨0, 65516, 15, 16384, 1, [20, 27]⟩,
   ⟨0, 65516, 15, 16384, 1, [28, 35]⟩, ⟨0, 65516, 15, 16384, 2, [2, 6]⟩, ⟨0, 65516, 15, 16384, 2, [10, 14]⟩,
   ⟨0, 65516, 15, 16384, 2, [25, 29]⟩, ⟨0, 65516, 15, 16384, 2, [33, 37]⟩, ⟨0, 65516, 15, 16384, 3, [3, 5]⟩,
   ⟨0, 65516, 15, 16384, 3, [13, 18]⟩, ⟨0, 65516, 15, 16384, 3, [21, 26]⟩, ⟨0, 65516, 15, 16384, 3, [34, 36]⟩,
   ⟨0, 65516, 15, 16384, 4, [1, 7]⟩, ⟨0, 65516, 15, 16384, 4, [9, 17]⟩, ⟨0, 65516, 15, 16384, 4, [22, 30]⟩,
   ⟨0, 65516, 15, 16384, 4, [32, 38]⟩, ⟨1, 65531, 16379, 16384, 0, [0, 8]⟩, ⟨1, 65531, 16379, 16384, 0, [15, 16]⟩,
   ⟨1, 65531, 16379, 16384, 0, [23, 24]⟩, ⟨1, 65531, 16379, 16384, 0, [31, 39]⟩,
   ⟨1, 65531, 16379, 16384, 1, [4, 11]⟩, ⟨1, 65531, 16379, 16384, 1, [12, 19]⟩,
   ⟨1, 65531, 16379, 16384, 1, [20, 27]⟩, ⟨1, 65531, 16379, 16384, 1, [28, 35]⟩, ⟨1, 65531, 16379, 16384, 2, [2, 6]⟩,
   ⟨1, 65531, 16379, 16384, 2, [10, 14]⟩, ⟨1, 65531, 16379, 16384, 2, [25, 29]⟩,
   ⟨1, 65531, 16379, 16384, 2, [33, 37]⟩, ⟨1, 65531, 16379, 16384, 3, [3, 5]⟩, ⟨1, 65531, 16379, 16384, 3, [13, 18]⟩,
   ⟨1, 65531, 16379, 16384, 3, [21, 26]⟩, ⟨1, 65531, 16379, 16384, 3, [34, 36]⟩, ⟨1, 65531, 16379, 16384, 4, [1, 7]⟩,
   ⟨1, 65531, 16379, 16384, 4, [9, 17]⟩, ⟨1, 65531, 16379, 16384, 4, [22, 30]⟩,
   ⟨1, 65531, 16379, 16384, 4, [32, 38]⟩, ⟨1, 81910, 14571, 14576, 0, [0, 8]⟩, ⟨1, 81910, 14571, 14576, 0, [15, 16]⟩,
   ⟨1, 81910, 14571, 14576, 0, [23, 24]⟩, ⟨1, 81910, 14571, 14576, 0, [31, 39]⟩,
   ⟨1, 81910, 14571, 14576, 1, [4, 11]⟩, ⟨1, 81910, 14571, 14576, 1, [12, 19]⟩,
   ⟨1, 81910, 14571, 14576, 1, [20, 27]⟩, ⟨1, 81910, 14571, 14576, 1, [28, 35]⟩, ⟨1, 81910, 14571, 14576, 2, [2, 6]⟩,
   ⟨1, 81910, 14571, 14576, 2, [10, 14]⟩, ⟨1, 81910, 14571, 14576, 2, [25, 29]⟩,
   ⟨1, 81910, 14571, 14576, 2, [33, 37]⟩, ⟨1, 81910, 14571, 14576, 3, [3, 5]⟩, ⟨1, 81910, 14571, 14576, 3, [13, 18]⟩,
   ⟨1, 81910, 14571, 14576, 3, [21, 26]⟩, ⟨1, 81910, 14571, 14576, 3, [34, 36]⟩, ⟨1, 81910, 14571, 14576, 4, [1, 7]⟩,
   ⟨1, 81910, 14571, 14576, 4, [9, 17]⟩, ⟨1, 81910, 14571, 14576, 4, [22, 30]⟩, ⟨1, 81910, 14571, 14576, 4, [32, 38]⟩]
theorem chks55 : ∀ w ∈ ws55, NdG.ChkTrue Pilot.Nd55.pP Pilot.LinT.t55 Pilot.Nd55.XsP Pilot.Nd55.R1P
    ThrQ55.P Pilot.Th55.tlWf Pilot.Th55.thWf w := by
  simp only [ws55, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_0_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_1_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_2_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_3_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk0_4_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_0_4_32,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_0_15,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_0_23,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_0_31,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_1_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_1_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_2_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_2_10,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_2_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_2_33,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_3_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_3_34,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_4_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_4_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd55.chk1_1_4_32,
    fun _ h => by simp at h⟩
theorem slots55 : ∀ w ∈ ws55, w.b < Pilot.Check95.p55.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t55.nc ∧ Pilot.Check95.p55.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def S55 (g : ℕ) : ℕ := [5, 2].getD g 0
def coverB : Bool :=
  (List.range Pilot.LinT.t55.nc).all fun x => (List.range ThrQ55.P.G).all fun g =>
    (List.range (S55 g)).all fun s => ws55.any fun w => w.xs.any (fun y => y == x) && w.g == g &&
      w.gb == ThrQ55.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ55.P.st * (g + 1)) (ThrQ55.P.N + 1) - (ThrQ55.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover55 : ∀ x < Pilot.LinT.t55.nc, ∀ g < ThrQ55.P.G, ∀ s < S55 g, ∃ w ∈ ws55, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ55.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ55.P.st * (g + 1)) (ThrQ55.P.N + 1) - (ThrQ55.P.st * g + 16379 * s)) := by
  intro x hx g hg s hs
  have h0 := coverB_eq
  unfold coverB at h0
  have h1 := List.all_eq_true.mp h0 x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 g (List.mem_range.mpr hg)
  have h3 := List.all_eq_true.mp h2 s (List.mem_range.mpr hs)
  obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hc
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp h4
  have e : y = x := beq_iff_eq.mp hyx
  rw [e] at hy
  exact ⟨w, hw, hy, beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7⟩
theorem hS55 : ∀ g < ThrQ55.P.G, min (ThrQ55.P.st * (g + 1)) (ThrQ55.P.N + 1) ≤
    ThrQ55.P.st * g + 16379 * S55 g := by
  decide +kernel
theorem C55 : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P 2 2 where
  pq := rfl
  ht := rfl
  hN := by decide +kernel
  J0 := by decide +kernel
  hKc := by norm_num
  hhs := by decide +kernel
  pS := rfl
  pL := by decide +kernel
  ph3 := by decide +kernel
  ph16 := by decide +kernel
  pa0 := rfl
  pn1 := rfl
  pbs := rfl
  hbc := by decide +kernel
  hcs19 := by decide +kernel
  hlenK := by
    intro k h2 h7
    interval_cases k <;> rfl
  hW1 := by decide +kernel
  hWtop := by decide +kernel
  hn19 := by decide +kernel
  hoff := by decide +kernel
  hw := by decide +kernel
  hlbw := by decide +kernel
  hbi0 := by decide +kernel
  hbi1 := by decide +kernel
  hbw := by decide +kernel
  ress := by decide +kernel
  fib0 := by decide +kernel
  fibj := by decide +kernel
  kab := by decide +kernel
  hKN := by decide +kernel
  hst := by decide +kernel
  hG := by decide +kernel
  hNG := by decide +kernel
  hJ0 := by decide +kernel
  hPR := rfl
theorem nodeSound55_of {Kc KA : ℕ}
    (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t55.J,
        NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
      ∀ j < Pilot.LinT.t55.J,
        NdG.REC1 Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 Pilot.Nd55.pP Pilot.Nd55.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p55 Pilot.Q55.o55 305 :=
  NdG.nodeSound_of C
    (⟨hrec, hrec1, chks55, slots55, cover55, hS55, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 Pilot.Nd55.pP Pilot.Nd55.XsP Pilot.Nd55.R1P
        ThrQ55.P Pilot.Th55.tlWf Pilot.Th55.thWf ws55 16379 S55)
    ThrQ55.o1 ThrQ55.o2
end CutSound.Inst55N
end
end
section
noncomputable section
namespace CutSound.Inst55R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q55.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 1 []).getD 0 0 = (o.getD 7 Pilot.Q55.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 2 []).getD 0 0 = (o.getD 8 Pilot.Q55.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 3 []).getD 0 0 = (o.getD 4 Pilot.Q55.wz).A := rfl
theorem oA4 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 4 []).getD 0 0 = (o.getD 5 Pilot.Q55.wz).A := rfl
theorem oA5 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 5 []).getD 0 0 = (o.getD 6 Pilot.Q55.wz).A := rfl
theorem oA6 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 6 []).getD 0 0 = (o.getD 2 Pilot.Q55.wz).A := rfl
theorem oA7 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p55.outs o).getD 7 []).getD 0 0 = (o.getD 3 Pilot.Q55.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q55.o55.getD e Pilot.Q55.wz).A = (Pilot.Q55.wr e).A := rfl
theorem hJ : Pilot.LinT.t55.J = 8 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 8) : j < Pilot.LinT.t55.J := lt_of_lt_of_eq h hJ.symm
theorem box0 : Pilot.Nd55.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p55.hs)
    [NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 0,
     NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p55) (o := Pilot.Q55.o55) (t := Pilot.LinT.t55) (R1s := Pilot.Nd55.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd55.x1a.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 Pilot.Q55.o55).trans (wrA 1))
    rfl rfl (by decide +kernel) rfl ((oA1 Pilot.Q55.o55).trans (wrA 7))
theorem box1 : Pilot.Nd55.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p55.hs)
    [NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 2,
     NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p55) (o := Pilot.Q55.o55) (t := Pilot.LinT.t55) (R1s := Pilot.Nd55.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd55.x1b.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA2 Pilot.Q55.o55).trans (wrA 8))
    rfl rfl (by decide +kernel) rfl ((oA3 Pilot.Q55.o55).trans (wrA 4))
theorem box2 : Pilot.Nd55.R1P.getD 2 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p55.hs)
    [NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 4,
     NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 5] :=
  NdRec1G.box_of (p := Pilot.Check95.p55) (o := Pilot.Q55.o55) (t := Pilot.LinT.t55) (R1s := Pilot.Nd55.R1P)
    (i := 2) (j1 := 4) (j2 := 5) Pilot.Nd55.x1c.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA4 Pilot.Q55.o55).trans (wrA 5))
    rfl rfl (by decide +kernel) rfl ((oA5 Pilot.Q55.o55).trans (wrA 6))
theorem box3 : Pilot.Nd55.R1P.getD 3 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p55.hs)
    [NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 6,
     NdRec1G.RB Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 7] :=
  NdRec1G.box_of (p := Pilot.Check95.p55) (o := Pilot.Q55.o55) (t := Pilot.LinT.t55) (R1s := Pilot.Nd55.R1P)
    (i := 3) (j1 := 6) (j2 := 7) Pilot.Nd55.x1d.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA6 Pilot.Q55.o55).trans (wrA 2))
    rfl rfl (by decide +kernel) rfl ((oA7 Pilot.Q55.o55).trans (wrA 3))
theorem hrec1_55 {Kc KA : ℕ} (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
    ∀ j < Pilot.LinT.t55.J,
      NdG.REC1 Pilot.Check95.p55 Pilot.Q55.o55 Pilot.LinT.t55 Pilot.Nd55.pP Pilot.Nd55.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd55.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd55.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  have b2 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd55.R1P) (i := 2) (j1 := 4) (j2 := 5)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box2
  have b3 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd55.R1P) (i := 3) (j1 := 6) (j2 := 7)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box3
  rw [hJ] at hj
  interval_cases j
  · exact b0.1
  · exact b0.2
  · exact b1.1
  · exact b1.2
  · exact b2.1
  · exact b2.2
  · exact b3.1
  · exact b3.2
theorem nodeSound55_r {Kc KA : ℕ} (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t55.J,
        NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p55 Pilot.Q55.o55 305 :=
  Inst55N.nodeSound55_of C hrec (hrec1_55 C)
end CutSound.Inst55R1
end
end
section
noncomputable section
namespace CutSound.ThrQ57
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨46300, 1279316, 106610, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q57_r46300
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th57.c P.N (Pilot.Th57.tlWf (Pilot.Th57.sg k)) (Pilot.Th57.thWf (Pilot.Th57.sg k))
    (gBase P (Pilot.Th57.sg k)) (Pilot.Th57.sA k) (Pilot.Th57.sB k) (Pilot.Th57.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th57.chk0
  · exact Pilot.Th57.chk1
  · exact Pilot.Th57.chk2
  · exact Pilot.Th57.chk3
  · exact Pilot.Th57.chk4
  · exact Pilot.Th57.chk5
  · exact Pilot.Th57.chk6
  · exact Pilot.Th57.chk7
  · exact Pilot.Th57.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q57_r46300 1390022 10924984456086 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th57.c.R (Pilot.Th57.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q57_r46300 (by norm_num) topOk
  show Edge.ideal 46300 1390022 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th57.c.R) 1 (Edge.unit Pilot.Th57.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th57.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th57.c.R) (n := 12) (s := Pilot.Th57.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th57.c.f = Node.fac 57 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 57 = 36 by decide]
  rfl
theorem o2 : O2q 57 P 291 Pilot.Th57.tlWf Pilot.Th57.thWf :=
  ThrGen.o2_gen 57 P Pilot.Th57.c 291 Pilot.Th57.tlWf Pilot.Th57.thWf 9 Pilot.Th57.sg Pilot.Th57.sA Pilot.Th57.sB Pilot.Th57.sp Pilot.Th57.pagesAll Pilot.Th57.s3 Pilot.Th57.jb Pilot.Th57.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th57.jbOk Pilot.Th57.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th57.sp)) chks
end CutSound.ThrQ57
end
end
