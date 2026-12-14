import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd65
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodesLU
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Th65
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd87
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd65n0
section
noncomputable section
namespace CutSound.RtGsG
open Finset CutSound.PDesc
theorem rt_gen {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2 * h * w)
    (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m2) (o6 : m6 ≤ m2) (o7 : m7 ≤ m2) (negPW : Bool)
    (x : Pilot.Check95.WR) (k : Pilot.ChainH.CS → Bool → List ℕ → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyRt h w m3 cs negPW x (k cs)) =
      Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR 0 h w cs negPW x (k cs)) := by
  have hc := ChainR.csRaw_ok h w hw hlb ⟨m2, m3, m4, m5, m6, m7⟩ o3 o4 o5 o6 o7
  have hmh : (ChainR.csRaw h w m2 m3 m4 m5 m6 m7).mh3 < 2 ^ (m3 * (2 * h * w)) :=
    lt_of_eq_of_lt hc.mh3 (ChainPXS.mhW_lt' h w m3)
  have hf : Pilot.CheckP.foldC 0 h w = Pilot.ChainH.cm h w := rfl
  rw [ChainR.cstS_spec, ChainR.cstS_spec, ChainCXS.bodyRt_eq, ChainCXS.bodyR_eq,
    ChainPXS.chainRt_eq h _ w m3 hmh, ← ChainPXS.chainRc_cm, hf]
theorem rt_fix (h w m2 m3 m4 m5 m6 m7 : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2 * h * w)
    (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m2) (o6 : m6 ≤ m2) (o7 : m7 ≤ m2) (negPW sm sa : Bool)
    (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyRt h w m3 cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7
        (fun cs => Pilot.CheckP.bodyR 0 h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) :=
  rt_gen h w m2 m3 m4 m5 m6 m7 hw hlb o3 o4 o5 o6 o7 negPW x (fun cs _ F => Pilot.CheckP.fixR cs sm sa F)
theorem rt_ok (h w m2 m3 m4 m5 m6 m7 : ℕ) (hw : 0 < w) (hlb : 2 ≤ 2 * h * w)
    (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m2) (o6 : m6 ≤ m2) (o7 : m7 ≤ m2) (negPW : Bool)
    (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyRt h w m3 cs negPW x (fun ok _ => ok)) =
      Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR 0 h w cs negPW x (fun ok _ => ok)) :=
  rt_gen h w m2 m3 m4 m5 m6 m7 hw hlb o3 o4 o5 o6 o7 negPW x (fun _ ok _ => ok)
theorem gts_gen {α : Type} (h w b m2 m3 m4 m5 m6 m7 s TW B t2 t3 t4 t5 t6 t7 : ℕ) (hlb : 2 ≤ 2 * h * w)
    (o3 : m3 ≤ m2) (o4 : m4 ≤ m2) (o5 : m5 ≤ m2) (o6 : m6 ≤ m2) (o7 : m7 ≤ m2) (hs : s ≤ m3)
    (G T : Pilot.Check95.WR) (k : Bool → List ℕ → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7
        (fun cu => Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T k) =
      Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7
        (fun cu => Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T k) := by
  rw [BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ o3 o4 o5 o6 o7, BoxG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ o3 o4 o5 o6 o7,
    ChainCXS.bodyGTs_eq, ChainCXS.bodyGT_eq,
    ChainCXS.chainGs_eqW h (BoxG.cuW h w m2 m3 m4 m5 m6 m7) w m2 m3 s _ _ _ _ _ _ _ rfl rfl o3 hs]
section Comp
variable {α : Type*} {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ}
  {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} {hh jj vv : α → ℕ} {R3 cap K : ℕ}
  {segs : List α} {hl ls : List ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
theorem g_okS (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) {us : List ℕ} (T : PWordG.FineT hh jj vv q R3 cap D.ft cfg us segs)
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    {i0 pre0 F0 FT s : ℕ} (hs : s ≤ D.m3)
    (hO : (p.outs o).getD 0 [] = (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5
      D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGTs D.hs D.wG D.bG D.m3 s D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu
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
    (hG : Pilot.ChainH.cstU D.hs D.wG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cu => Pilot.CheckP.bodyGTs D.hs D.wG D.bG
      D.m3 s D.TW D.wG D.t2 D.t3 D.t4 D.t5 D.t6 D.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩)
        (fun ok _ => ok)) = true) :
    CompG.CompOK p o (CompG.dT q D t kd W.TF) 0 ∧ CompG.GInfo q D t kd W.TF := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have e1 := gts_gen (α := List ℕ) D.hs D.wG D.bG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 s D.TW D.wG D.t2 D.t3 D.t4 D.t5
    D.t6 D.t7 hlbG2 o3 o4 (by omega) (by omega) (by omega) hs (o.getD 1 ⟨0, 0, 0, 0, 0⟩)
    (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)
  have e2 := gts_gen (α := Bool) D.hs D.wG D.bG D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 s D.TW D.wG D.t2 D.t3 D.t4 D.t5
    D.t6 D.t7 hlbG2 o3 o4 (by omega) (by omega) (by omega) hs (o.getD 1 ⟨0, 0, 0, 0, 0⟩)
    (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)
  exact CompG.g_ok W X JF T hp (hO.trans (congrArg (List.cons (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A) e1)) hE1 hE0 hpm hic
    hpt hneg hpre hF0 hlw hFT lit hlk (e2.symm.trans hG)
theorem real_okT (W : CompG.WordCtx q D t kd pm ck cfg hh jj vv R3 cap K segs hl ls) (X : PCtx q D p)
    (JF : CompG.JFacts D p t kd) (GI : CompG.GInfo q D t kd W.TF) {j e : ℕ} {s0 sw sr sa sm negPW : Bool}
    (hO : (p.outs o).getD j [] = (o.getD e ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6
      D.m7 (fun cs => Pilot.CheckP.bodyRt D.hs D.w D.m3 cs negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs sm sa F)))
    (H : EisG.CRep q D t kd W.TF (ClassQ.chq t j) s0 sw sr sa sm (o.getD e ⟨0, 0, 0, 0, 0⟩))
    (hneg : negPW = !(Pilot.ChainH.sx s0 sw))
    (hj : j < t.J) (h1j : 1 ≤ j) (hk : kd.getD j 0 = 0)
    (hx : Pilot.ChainH.cstS D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (fun cs => Pilot.CheckP.bodyRt D.hs D.w D.m3 cs
      negPW (o.getD e ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true)
    (hpos : p.pos1.getD j true = sa) :
    CompG.CompOK p o (CompG.dT q D t kd W.TF) j := by
  obtain ⟨R0, n2, lmn, p02, rt2, a01, hlo, hhi, hs0, wG2, w2, bG2, fsG1, fsG0, ft0, hTW, hT5, o3, o4, o5, o6, o7,
    o75, hlb, hlbG, hlb2, hlbG2⟩ := W.N
  have e1 := rt_fix D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (by omega) hlb2 o3 o4 (by omega) (by omega) (by omega)
    negPW sm sa (o.getD e ⟨0, 0, 0, 0, 0⟩)
  have e2 := rt_ok D.hs D.w D.m2 D.m3 D.m4 D.m5 D.m6 D.m7 (by omega) hlb2 o3 o4 (by omega) (by omega) (by omega)
    negPW (o.getD e ⟨0, 0, 0, 0, 0⟩)
  exact EisG.real_okN W X JF GI (hO.trans (congrArg (List.cons (o.getD e ⟨0, 0, 0, 0, 0⟩).A) e1)) H hneg hj h1j hk
    (e2.symm.trans hx) hpos
end Comp
end CutSound.RtGsG
end
end
section
namespace Pilot.Nd69
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 0 [0, 14, 29, 43]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 1 [2, 12, 31, 41]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 2 [4, 10, 33, 39]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 3 [3, 17, 26, 40]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 4 [13, 16, 27, 30]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 5 [7, 21, 22, 36]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 6 [1, 15, 28, 42]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 7 [5, 19, 24, 38]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 8 [9, 20, 23, 34]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 9 [6, 8, 35, 37]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 0 16379 16384 10 [11, 18, 25, 32]
    (fldAt 0 1572384 (Pilot.Th69.tlWf 0)) (fldAt 0 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 0 [0, 14, 29, 43]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 1 [2, 12, 31, 41]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 2 [4, 10, 33, 39]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 3 [3, 17, 26, 40]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 4 [13, 16, 27, 30]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 5 [7, 21, 22, 36]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 6 [1, 15, 28, 42]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 7 [5, 19, 24, 38]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 8 [9, 20, 23, 34]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 9 [6, 8, 35, 37]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 16379 16379 16384 10 [11, 18, 25, 32]
    (fldAt 1572384 1572384 (Pilot.Th69.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 0 [0, 14, 29, 43]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 1 [2, 12, 31, 41]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 2 [4, 10, 33, 39]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 3 [3, 17, 26, 40]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 4 [13, 16, 27, 30]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 5 [7, 21, 22, 36]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 6 [1, 15, 28, 42]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 7 [5, 19, 24, 38]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 8 [9, 20, 23, 34]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 9 [6, 8, 35, 37]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 32758 16379 16384 10 [11, 18, 25, 32]
    (fldAt 3144768 1572384 (Pilot.Th69.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 0 [0, 14, 29, 43]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 1 [2, 12, 31, 41]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 2 [4, 10, 33, 39]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 3 [3, 17, 26, 40]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 4 [13, 16, 27, 30]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 5 [7, 21, 22, 36]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 6 [1, 15, 28, 42]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 7 [5, 19, 24, 38]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 8 [9, 20, 23, 34]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 9 [6, 8, 35, 37]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 49137 16379 16384 10 [11, 18, 25, 32]
    (fldAt 4717152 1572384 (Pilot.Th69.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 0 [0, 14, 29, 43]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 1 [2, 12, 31, 41]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 2 [4, 10, 33, 39]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 3 [3, 17, 26, 40]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 4 [13, 16, 27, 30]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 5 [7, 21, 22, 36]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 6 [1, 15, 28, 42]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 7 [5, 19, 24, 38]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 8 [9, 20, 23, 34]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 9 [6, 8, 35, 37]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65516 15 16384 10 [11, 18, 25, 32]
    (fldAt 6289536 1440 (Pilot.Th69.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th69.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 0 [0, 14, 29, 43]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 1 [2, 12, 31, 41]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 2 [4, 10, 33, 39]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 3 [3, 17, 26, 40]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 4 [13, 16, 27, 30]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 5 [7, 21, 22, 36]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 6 [1, 15, 28, 42]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 7 [5, 19, 24, 38]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 8 [9, 20, 23, 34]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 9 [6, 8, 35, 37]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 65531 16379 16384 10 [11, 18, 25, 32]
    (fldAt 4447200 1572384 (Pilot.Th69.tlWf 1)) (fldAt 4447200 1572384 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 0 [0, 14, 29, 43]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_1_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 1 [2, 12, 31, 41]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_2_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 2 [4, 10, 33, 39]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_3_3 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 3 [3, 17, 26, 40]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_4_13 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 4 [13, 16, 27, 30]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 5 [7, 21, 22, 36]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_6_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 6 [1, 15, 28, 42]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_7_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 7 [5, 19, 24, 38]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_8_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 8 [9, 20, 23, 34]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_9_6 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 9 [6, 8, 35, 37]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_1_10_11 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t69 XsP R1P 81910 2827 2832 10 [11, 18, 25, 32]
    (fldAt 6019584 271392 (Pilot.Th69.tlWf 1)) (fldAt 6019584 271392 (Pilot.Th69.thWf 1)) = true := by
  decide +kernel
end Pilot.Nd69
end
section
noncomputable section
namespace CutSound.Inst69N
def ws69 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 14, 29, 43]⟩, ⟨0, 0, 16379, 16384, 1, [2, 12, 31, 41]⟩,
   ⟨0, 0, 16379, 16384, 2, [4, 10, 33, 39]⟩, ⟨0, 0, 16379, 16384, 3, [3, 17, 26, 40]⟩,
   ⟨0, 0, 16379, 16384, 4, [13, 16, 27, 30]⟩, ⟨0, 0, 16379, 16384, 5, [7, 21, 22, 36]⟩,
   ⟨0, 0, 16379, 16384, 6, [1, 15, 28, 42]⟩, ⟨0, 0, 16379, 16384, 7, [5, 19, 24, 38]⟩,
   ⟨0, 0, 16379, 16384, 8, [9, 20, 23, 34]⟩, ⟨0, 0, 16379, 16384, 9, [6, 8, 35, 37]⟩,
   ⟨0, 0, 16379, 16384, 10, [11, 18, 25, 32]⟩, ⟨0, 16379, 16379, 16384, 0, [0, 14, 29, 43]⟩,
   ⟨0, 16379, 16379, 16384, 1, [2, 12, 31, 41]⟩, ⟨0, 16379, 16379, 16384, 2, [4, 10, 33, 39]⟩,
   ⟨0, 16379, 16379, 16384, 3, [3, 17, 26, 40]⟩, ⟨0, 16379, 16379, 16384, 4, [13, 16, 27, 30]⟩,
   ⟨0, 16379, 16379, 16384, 5, [7, 21, 22, 36]⟩, ⟨0, 16379, 16379, 16384, 6, [1, 15, 28, 42]⟩,
   ⟨0, 16379, 16379, 16384, 7, [5, 19, 24, 38]⟩, ⟨0, 16379, 16379, 16384, 8, [9, 20, 23, 34]⟩,
   ⟨0, 16379, 16379, 16384, 9, [6, 8, 35, 37]⟩, ⟨0, 16379, 16379, 16384, 10, [11, 18, 25, 32]⟩,
   ⟨0, 32758, 16379, 16384, 0, [0, 14, 29, 43]⟩, ⟨0, 32758, 16379, 16384, 1, [2, 12, 31, 41]⟩,
   ⟨0, 32758, 16379, 16384, 2, [4, 10, 33, 39]⟩, ⟨0, 32758, 16379, 16384, 3, [3, 17, 26, 40]⟩,
   ⟨0, 32758, 16379, 16384, 4, [13, 16, 27, 30]⟩, ⟨0, 32758, 16379, 16384, 5, [7, 21, 22, 36]⟩,
   ⟨0, 32758, 16379, 16384, 6, [1, 15, 28, 42]⟩, ⟨0, 32758, 16379, 16384, 7, [5, 19, 24, 38]⟩,
   ⟨0, 32758, 16379, 16384, 8, [9, 20, 23, 34]⟩, ⟨0, 32758, 16379, 16384, 9, [6, 8, 35, 37]⟩,
   ⟨0, 32758, 16379, 16384, 10, [11, 18, 25, 32]⟩, ⟨0, 49137, 16379, 16384, 0, [0, 14, 29, 43]⟩,
   ⟨0, 49137, 16379, 16384, 1, [2, 12, 31, 41]⟩, ⟨0, 49137, 16379, 16384, 2, [4, 10, 33, 39]⟩,
   ⟨0, 49137, 16379, 16384, 3, [3, 17, 26, 40]⟩, ⟨0, 49137, 16379, 16384, 4, [13, 16, 27, 30]⟩,
   ⟨0, 49137, 16379, 16384, 5, [7, 21, 22, 36]⟩, ⟨0, 49137, 16379, 16384, 6, [1, 15, 28, 42]⟩,
   ⟨0, 49137, 16379, 16384, 7, [5, 19, 24, 38]⟩, ⟨0, 49137, 16379, 16384, 8, [9, 20, 23, 34]⟩,
   ⟨0, 49137, 16379, 16384, 9, [6, 8, 35, 37]⟩, ⟨0, 49137, 16379, 16384, 10, [11, 18, 25, 32]⟩,
   ⟨0, 65516, 15, 16384, 0, [0, 14, 29, 43]⟩, ⟨0, 65516, 15, 16384, 1, [2, 12, 31, 41]⟩,
   ⟨0, 65516, 15, 16384, 2, [4, 10, 33, 39]⟩, ⟨0, 65516, 15, 16384, 3, [3, 17, 26, 40]⟩,
   ⟨0, 65516, 15, 16384, 4, [13, 16, 27, 30]⟩, ⟨0, 65516, 15, 16384, 5, [7, 21, 22, 36]⟩,
   ⟨0, 65516, 15, 16384, 6, [1, 15, 28, 42]⟩, ⟨0, 65516, 15, 16384, 7, [5, 19, 24, 38]⟩,
   ⟨0, 65516, 15, 16384, 8, [9, 20, 23, 34]⟩, ⟨0, 65516, 15, 16384, 9, [6, 8, 35, 37]⟩,
   ⟨0, 65516, 15, 16384, 10, [11, 18, 25, 32]⟩, ⟨1, 65531, 16379, 16384, 0, [0, 14, 29, 43]⟩,
   ⟨1, 65531, 16379, 16384, 1, [2, 12, 31, 41]⟩, ⟨1, 65531, 16379, 16384, 2, [4, 10, 33, 39]⟩,
   ⟨1, 65531, 16379, 16384, 3, [3, 17, 26, 40]⟩, ⟨1, 65531, 16379, 16384, 4, [13, 16, 27, 30]⟩,
   ⟨1, 65531, 16379, 16384, 5, [7, 21, 22, 36]⟩, ⟨1, 65531, 16379, 16384, 6, [1, 15, 28, 42]⟩,
   ⟨1, 65531, 16379, 16384, 7, [5, 19, 24, 38]⟩, ⟨1, 65531, 16379, 16384, 8, [9, 20, 23, 34]⟩,
   ⟨1, 65531, 16379, 16384, 9, [6, 8, 35, 37]⟩, ⟨1, 65531, 16379, 16384, 10, [11, 18, 25, 32]⟩,
   ⟨1, 81910, 2827, 2832, 0, [0, 14, 29, 43]⟩, ⟨1, 81910, 2827, 2832, 1, [2, 12, 31, 41]⟩,
   ⟨1, 81910, 2827, 2832, 2, [4, 10, 33, 39]⟩, ⟨1, 81910, 2827, 2832, 3, [3, 17, 26, 40]⟩,
   ⟨1, 81910, 2827, 2832, 4, [13, 16, 27, 30]⟩, ⟨1, 81910, 2827, 2832, 5, [7, 21, 22, 36]⟩,
   ⟨1, 81910, 2827, 2832, 6, [1, 15, 28, 42]⟩, ⟨1, 81910, 2827, 2832, 7, [5, 19, 24, 38]⟩,
   ⟨1, 81910, 2827, 2832, 8, [9, 20, 23, 34]⟩, ⟨1, 81910, 2827, 2832, 9, [6, 8, 35, 37]⟩,
   ⟨1, 81910, 2827, 2832, 10, [11, 18, 25, 32]⟩]
theorem chks69 : ∀ w ∈ ws69, NdG.ChkTrue Pilot.Nd69.pP Pilot.LinT.t69 Pilot.Nd69.XsP Pilot.Nd69.R1P
    ThrQ69.P Pilot.Th69.tlWf Pilot.Th69.thWf w := by
  simp only [ws69, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_0_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_1_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_2_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_3_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk0_4_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_0_10_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_1_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_2_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_3_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_4_13,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_6_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_7_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_8_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_9_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd69.chk1_1_10_11,
    fun _ h => by simp at h⟩
theorem slots69 : ∀ w ∈ ws69, w.b < Pilot.Check95.p69.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t69.nc ∧ Pilot.Check95.p69.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def S69 (g : ℕ) : ℕ := [5, 2].getD g 0
def coverB : Bool :=
  (List.range Pilot.LinT.t69.nc).all fun x => (List.range ThrQ69.P.G).all fun g =>
    (List.range (S69 g)).all fun s => ws69.any fun w => w.xs.any (fun y => y == x) && w.g == g &&
      w.gb == ThrQ69.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ69.P.st * (g + 1)) (ThrQ69.P.N + 1) - (ThrQ69.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover69 : ∀ x < Pilot.LinT.t69.nc, ∀ g < ThrQ69.P.G, ∀ s < S69 g, ∃ w ∈ ws69, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ69.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ69.P.st * (g + 1)) (ThrQ69.P.N + 1) - (ThrQ69.P.st * g + 16379 * s)) := by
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
theorem hS69 : ∀ g < ThrQ69.P.G, min (ThrQ69.P.st * (g + 1)) (ThrQ69.P.N + 1) ≤
    ThrQ69.P.st * g + 16379 * S69 g := by
  decide +kernel
theorem C69 : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P 4 1 where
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
theorem nodeSound69_of {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t69.J,
        NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
      ∀ j < Pilot.LinT.t69.J,
        NdG.REC1 Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 Pilot.Nd69.pP Pilot.Nd69.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p69 Pilot.Q69.o69 236 :=
  NdG.nodeSound_of C
    (⟨hrec, hrec1, chks69, slots69, cover69, hS69, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 Pilot.Nd69.pP Pilot.Nd69.XsP Pilot.Nd69.R1P
        ThrQ69.P Pilot.Th69.tlWf Pilot.Th69.thWf ws69 16379 S69)
    ThrQ69.o1 ThrQ69.o2
end CutSound.Inst69N
end
end
section
noncomputable section
namespace CutSound.Inst69R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p69.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q69.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p69.outs o).getD 1 []).getD 0 0 = (o.getD 4 Pilot.Q69.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p69.outs o).getD 2 []).getD 0 0 = (o.getD 2 Pilot.Q69.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p69.outs o).getD 3 []).getD 0 0 = (o.getD 3 Pilot.Q69.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q69.o69.getD e Pilot.Q69.wz).A = (Pilot.Q69.wr e).A := rfl
theorem hJ : Pilot.LinT.t69.J = 4 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 4) : j < Pilot.LinT.t69.J := lt_of_lt_of_eq h hJ.symm
theorem box0 : Pilot.Nd69.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p69.hs)
    [NdRec1G.RB Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 0,
     NdRec1G.RB Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p69) (o := Pilot.Q69.o69) (t := Pilot.LinT.t69) (R1s := Pilot.Nd69.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd69.x1a.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 Pilot.Q69.o69).trans (wrA 1))
    rfl rfl (by decide +kernel) rfl ((oA1 Pilot.Q69.o69).trans (wrA 4))
theorem box1 : Pilot.Nd69.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p69.hs)
    [NdRec1G.RB Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 2,
     NdRec1G.RB Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p69) (o := Pilot.Q69.o69) (t := Pilot.LinT.t69) (R1s := Pilot.Nd69.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd69.x1b.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA2 Pilot.Q69.o69).trans (wrA 2))
    rfl rfl (by decide +kernel) rfl ((oA3 Pilot.Q69.o69).trans (wrA 3))
theorem hrec1_69 {Kc KA : ℕ} (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
    ∀ j < Pilot.LinT.t69.J,
      NdG.REC1 Pilot.Check95.p69 Pilot.Q69.o69 Pilot.LinT.t69 Pilot.Nd69.pP Pilot.Nd69.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd69.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd69.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  rw [hJ] at hj
  interval_cases j
  · exact b0.1
  · exact b0.2
  · exact b1.1
  · exact b1.2
theorem nodeSound69_r {Kc KA : ℕ} (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t69.J,
        NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p69 Pilot.Q69.o69 236 :=
  Inst69N.nodeSound69_of C hrec (hrec1_69 C)
end CutSound.Inst69R1
end
end
section
noncomputable section
namespace CutSound.S1G69
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q69.sg) := Pilot.S69.s22 ++ Pilot.S69.s23 ++ Pilot.S69.s24
theorem ok : segs.all (fun x => Pilot.Q69.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ (all_append _ _ _ Pilot.S69.ok22 Pilot.S69.ok23) Pilot.S69.ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q69.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S69.l22 ++ Pilot.S69.l23 ++ Pilot.S69.l24 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S69.l22 Pilot.S69.l23 Pilot.S69.l24 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q69.okS x.1 (@sgOf Pilot.Q69.sg x) = true :=
  segbox_flags (sg := Pilot.Q69.sg) (okS := Pilot.Q69.okS) segs ok
theorem cover : Edge.Covers 110400 1 (Edge.unit Pilot.Q69.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 110400 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 110400 by norm_num)
    (show (1 : ℝ) / 110400 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q69.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 110400) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 110400) ≤ ((Pilot.Q69.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q69.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 69 / 2 * 2 + 1 = 69 := by norm_num
theorem hq3 : 3 ≤ 69 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 69).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 12, 9, 8, 5, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 12, 9, 8, 5, 3], (HEdge.mhi Pilot.Q69.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q69.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 12, 9, 8, 5, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q69.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q69.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q69.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 69 Pilot.Q69.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 69 27 Pilot.Q69.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q69.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q69.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q69.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 1177 x.1 (Pilot.SegP.segRecP 69 Pilot.Q69.seed 1000000001 138412 27 Pilot.Q69.us Pilot.Q69.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q69.okS sgOf Pilot.Q69.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q69.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q69.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 138412) 3) (bcnt 69 110400 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q69.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q69.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q69.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q69.us (bcnt 69 110400 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q69.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G69
end
end
section
noncomputable section
namespace CutSound.ThrQ87
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨29000, 801299, 66776, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q87_r29000
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th87.c P.N (Pilot.Th87.tlWf (Pilot.Th87.sg k)) (Pilot.Th87.thWf (Pilot.Th87.sg k))
    (gBase P (Pilot.Th87.sg k)) (Pilot.Th87.sA k) (Pilot.Th87.sB k) (Pilot.Th87.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th87.chk0
  · exact Pilot.Th87.chk1
  · exact Pilot.Th87.chk2
  · exact Pilot.Th87.chk3
  · exact Pilot.Th87.chk4
  · exact Pilot.Th87.chk5
  · exact Pilot.Th87.chk6
  · exact Pilot.Th87.chk7
  · exact Pilot.Th87.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q87_r29000 872171 11517192892365 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th87.c.R (Pilot.Th87.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q87_r29000 (by norm_num) topOk
  show Edge.ideal 29000 872171 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th87.c.R) 1 (Edge.unit Pilot.Th87.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th87.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th87.c.R) (n := 12) (s := Pilot.Th87.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th87.c.f = Node.fac 87 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 87 = 56 by decide]
  rfl
theorem o2 : O2q 87 P 242 Pilot.Th87.tlWf Pilot.Th87.thWf :=
  ThrGen.o2_gen 87 P Pilot.Th87.c 242 Pilot.Th87.tlWf Pilot.Th87.thWf 9 Pilot.Th87.sg Pilot.Th87.sA Pilot.Th87.sB Pilot.Th87.sp Pilot.Th87.pagesAll Pilot.Th87.s3 Pilot.Th87.jb Pilot.Th87.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th87.jbOk Pilot.Th87.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th87.sp)) chks
end CutSound.ThrQ87
end
end
