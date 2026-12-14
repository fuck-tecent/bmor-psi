import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91n0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K25
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K33
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K36
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91n2
section
namespace CutSound.CMap93
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t93
def res : ClassQ.resB t 93 = true := LinQG93.res
def mul : ClassQ.mulB t 93 10 LinQG93.kd = true := LinQG93.mul
def pm : List (List ℕ) := [[0], [2], [3], [1], [4], [5]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5]]
def wix : List ℕ := [1, 3, 4, 2, 5, 6]
def jx : List ℕ := [6, 0, 3, 1, 2, 4, 5]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (47, 8, 1), (48, 6, 1), (2, 0, 1), (3, 6, 1), (50, 4, 1), (51, 8, 1), (5, 1, 1), (6, 7, 1), (53, 4, 1), (54, 2, 1), (8, 9, 1), (9, 8, 1), (56, 6, 1), (57, 9, 1), (11, 9, 1), (12, 0, 1), (59, 5, 1), (60, 2, 1), (14, 3, 1), (62, 0, 1), (63, 7, 1), (17, 6, 1), (18, 5, 1), (65, 6, 1), (66, 4, 1), (20, 8, 1), (21, 3, 1), (68, 7, 1), (69, 7, 1), (23, 2, 1), (24, 2, 1), (71, 8, 1), (72, 3, 1), (26, 9, 1), (27, 1, 1), (74, 0, 1), (75, 1, 1), (29, 2, 1), (30, 5, 1), (78, 8, 1), (32, 7, 1), (33, 0, 1), (80, 5, 1), (81, 4, 1), (35, 4, 1), (36, 1, 1), (83, 3, 1), (84, 4, 1), (38, 7, 1), (39, 9, 1), (86, 2, 1), (87, 6, 1), (41, 3, 1), (42, 9, 1), (89, 1, 1), (90, 5, 1), (44, 1, 1), (45, 3, 1), (92, 5, 1)],
   [(0, 0, 1), (47, 8, 1), (48, 6, 1), (2, 0, -1), (3, 6, 0), (50, 4, 1), (51, 8, -1), (5, 1, -1), (6, 7, -1), (53, 4, 0), (54, 2, 1), (8, 9, 0), (9, 8, 0), (56, 6, -1), (57, 9, -1), (11, 9, 1), (12, 0, 0), (59, 5, -1), (60, 2, 0), (14, 3, 1), (62, 0, 1), (63, 7, 0), (17, 6, 1), (18, 5, 0), (65, 6, 0), (66, 4, -1), (20, 8, -1), (21, 3, 0), (68, 7, -1), (69, 7, 1), (23, 2, 1), (24, 2, -1), (71, 8, 0), (72, 3, -1), (26, 9, -1), (27, 1, 0), (74, 0, 0), (75, 1, 1), (29, 2, 0), (30, 5, 1), (78, 8, 1), (32, 7, 0), (33, 0, -1), (80, 5, 0), (81, 4, 1), (35, 4, -1), (36, 1, -1), (83, 3, 0), (84, 4, 0), (38, 7, 1), (39, 9, 0), (86, 2, -1), (87, 6, -1), (41, 3, -1), (42, 9, 1), (89, 1, 0), (90, 5, -1), (44, 1, 1), (45, 3, 1), (92, 5, 1)],
   [(0, 0, 0), (47, 8, 0), (48, 6, 0), (2, 0, -1), (3, 6, 1), (50, 4, 0), (51, 8, -1), (5, 1, -1), (6, 7, -1), (53, 4, 1), (54, 2, 0), (8, 9, 1), (9, 8, 1), (56, 6, -1), (57, 9, -1), (11, 9, 0), (12, 0, 1), (59, 5, -1), (60, 2, 1), (14, 3, 0), (62, 0, 0), (63, 7, 1), (17, 6, 0), (18, 5, 1), (65, 6, 1), (66, 4, -1), (20, 8, -1), (21, 3, 1), (68, 7, -1), (69, 7, 0), (23, 2, 0), (24, 2, -1), (71, 8, 1), (72, 3, -1), (26, 9, -1), (27, 1, 1), (74, 0, 1), (75, 1, 0), (29, 2, 1), (30, 5, 0), (78, 8, 0), (32, 7, 1), (33, 0, -1), (80, 5, 1), (81, 4, 0), (35, 4, -1), (36, 1, -1), (83, 3, 1), (84, 4, 1), (38, 7, 0), (39, 9, 1), (86, 2, -1), (87, 6, -1), (41, 3, -1), (42, 9, 0), (89, 1, 1), (90, 5, -1), (44, 1, 0), (45, 3, 0), (92, 5, 0)],
   [(0, 0, 1), (47, 8, -1), (48, 6, 1), (2, 0, -1), (3, 6, 1), (50, 4, -1), (51, 8, 1), (5, 1, -1), (6, 7, 1), (53, 4, -1), (54, 2, 1), (8, 9, -1), (9, 8, 1), (56, 6, -1), (57, 9, 1), (11, 9, -1), (12, 0, 1), (59, 5, -1), (60, 2, 1), (14, 3, -1), (62, 0, -1), (63, 7, 1), (17, 6, -1), (18, 5, 1), (65, 6, -1), (66, 4, 1), (20, 8, -1), (21, 3, 1), (68, 7, -1), (69, 7, 1), (23, 2, -1), (24, 2, 1), (71, 8, -1), (72, 3, 1), (26, 9, -1), (27, 1, 1), (74, 0, -1), (75, 1, 1), (29, 2, -1), (30, 5, 1), (78, 8, 1), (32, 7, -1), (33, 0, 1), (80, 5, -1), (81, 4, 1), (35, 4, -1), (36, 1, 1), (83, 3, -1), (84, 4, 1), (38, 7, -1), (39, 9, 1), (86, 2, -1), (87, 6, 1), (41, 3, -1), (42, 9, 1), (89, 1, -1), (90, 5, 1), (44, 1, -1), (45, 3, 1), (92, 5, -1)],
   [(0, 0, 1), (47, 8, -1), (48, 6, 1), (2, 0, 1), (3, 6, 0), (50, 4, -1), (51, 8, -1), (5, 1, 1), (6, 7, -1), (53, 4, 0), (54, 2, 1), (8, 9, 0), (9, 8, 0), (56, 6, 1), (57, 9, -1), (11, 9, -1), (12, 0, 0), (59, 5, 1), (60, 2, 0), (14, 3, -1), (62, 0, -1), (63, 7, 0), (17, 6, -1), (18, 5, 0), (65, 6, 0), (66, 4, -1), (20, 8, 1), (21, 3, 0), (68, 7, 1), (69, 7, 1), (23, 2, -1), (24, 2, -1), (71, 8, 0), (72, 3, -1), (26, 9, 1), (27, 1, 0), (74, 0, 0), (75, 1, 1), (29, 2, 0), (30, 5, 1), (78, 8, 1), (32, 7, 0), (33, 0, -1), (80, 5, 0), (81, 4, 1), (35, 4, 1), (36, 1, -1), (83, 3, 0), (84, 4, 0), (38, 7, -1), (39, 9, 0), (86, 2, 1), (87, 6, -1), (41, 3, 1), (42, 9, 1), (89, 1, 0), (90, 5, -1), (44, 1, -1), (45, 3, 1), (92, 5, -1)],
   [(0, 0, 0), (47, 8, 0), (48, 6, 0), (2, 0, 1), (3, 6, 1), (50, 4, 0), (51, 8, -1), (5, 1, 1), (6, 7, -1), (53, 4, -1), (54, 2, 0), (8, 9, -1), (9, 8, 1), (56, 6, 1), (57, 9, -1), (11, 9, 0), (12, 0, 1), (59, 5, 1), (60, 2, 1), (14, 3, 0), (62, 0, 0), (63, 7, 1), (17, 6, 0), (18, 5, 1), (65, 6, -1), (66, 4, -1), (20, 8, 1), (21, 3, 1), (68, 7, 1), (69, 7, 0), (23, 2, 0), (24, 2, -1), (71, 8, -1), (72, 3, -1), (26, 9, 1), (27, 1, 1), (74, 0, -1), (75, 1, 0), (29, 2, -1), (30, 5, 0), (78, 8, 0), (32, 7, -1), (33, 0, -1), (80, 5, -1), (81, 4, 0), (35, 4, 1), (36, 1, -1), (83, 3, -1), (84, 4, 1), (38, 7, 0), (39, 9, 1), (86, 2, 1), (87, 6, -1), (41, 3, 1), (42, 9, 0), (89, 1, -1), (90, 5, -1), (44, 1, 0), (45, 3, 0), (92, 5, 0)]]
theorem hJ : t.J = 6 := by decide +kernel
def tab : S1DigQ.tabB t 93 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q93.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 6, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 6, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 7, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 6) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q93.cfg hb (SegQ.bcnt 93 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 93 10 LinQG93.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 93) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 93 10 LinQG93.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG93.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap93
end
section
noncomputable section
namespace CutSound.Glue93
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig93 : contig (fun x : Pilot.SegBox Pilot.Q93.sg => x.1) (fun x => x.2.2.2.1) 311427 S1G93.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end93 : endJ (fun x : Pilot.SegBox Pilot.Q93.sg => x.1) 311427 S1G93.segs = 1715887 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len93 : S1G93.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo93w : Edge.edgeOk Pilot.Q93.seed 311427 43 = true := by
  decide +kernel
theorem hi93w : Edge.edgeOk Pilot.Q93.seed 1715887 1000007110 = true := by
  decide +kernel
theorem mx93w : Edge.edgeOk Pilot.Q93.seed 1171784 1399998 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 27600) 311427 ≤ 43 := by
  rw [show (3:ℕ) * 27600 = 82800 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G93.cover (by norm_num) lo93w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 27600) 1715887 := by
  rw [show (3:ℕ) * 27600 = 82800 by norm_num, ← Edge.edgeOk_sound S1G93.cover (by norm_num) hi93w]
  decide
theorem e_mx : 1399998 = Edge.ideal (3 * 27600) (3 * (103809 + 286785) + 2) := by
  rw [show (3:ℕ) * 27600 = 82800 by norm_num, show 3 * (103809 + 286785) + 2 = 1171784 by norm_num]
  exact Edge.edgeOk_sound S1G93.cover (by norm_num) mx93w
theorem WC93 : PWordG.WinCtx 27600 1399998 Node.cap 103809 468154 286785 0 0 311427 1715887 where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := e_lo
  ehi := e_hi
  emx := e_mx
theorem perm93 : ((List.range CMap93.t.nc).map
    (fun x => S1DigQ.rowI 93 (CMap93.t.res.getD x 0))).Perm Pilot.Q93.us := by
  decide +kernel
theorem FC93 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q93.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 93 82800 1000000001 103809 311427 1715887 468154 20 Pilot.Q93.cfg S1G93.segs
    (Pilot.WordsP.hsOf Pilot.Q93.rs) (Pilot.S93.l30 ++ Pilot.S93.l31) where
  cfgOk := List.all_eq_true.mp S1G93.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G93.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G93.elem hx
    exact PWordSeg.bcnt64 S1G93.cover hj ⟨hb1, hb2⟩ h3 h17 S1G93.hodd S1G93.hq3 S1G93.hqL S1G93.hcap
      (S1G93.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G93.part hx hsp
  hc := contig93
  hend := end93
  len := len93
  ha := by decide
  hS := by decide
  ehl := S1G93.hl
  els := S1G93.lval
theorem T93 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q93.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 93 82800 1000000001 27 Pilot.Q93.cfg Pilot.Q93.us S1G93.segs where
  tsl := fun x hx => S1G93.tslice hx
  tOk := S1G93.tOk
end CutSound.Glue93
end
end
section
noncomputable section
namespace CutSound.Inst93G
def D93 : PDesc.PDesc := ⟨27600, 1399998, 103809, 468154, 286785, 0, 0, 311427, 1715887, 10, 29, 9, 27, 9, 27, 81, 25,
  1640, 618553, 514745, 410937, 307130, 203321, 99514, 618552, 514743, 410934, 307126, 203316, 99508, 540, 580⟩
theorem N93 : PDesc.NumOK D93 where
  R0 := by decide
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  hs0 := by decide
  wG2 := by decide
  w2 := by decide
  bG2 := by decide
  fsG1 := by decide +kernel
  fsG0 := by decide +kernel
  ft0 := by decide
  hTW := by decide
  hT5 := by decide +kernel
  o3 := by decide
  o4 := by decide
  o5 := by decide
  o6 := by decide
  o7 := by decide
  o75 := by decide
  hlb := by decide
  hlbG := by decide
  hlb2 := by decide
  hlbG2 := by decide
theorem X93 : PDesc.PCtx 93 D93 Pilot.Check95.p93 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF93 : CompG.TabFacts 93 D93.hs CMap93.t LinQG93.kd where
  res := CMap93.res
  mul := CMap93.mul
  kds := LinQG93.kds
  chk := LinQG93.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestD.orth93
  dvd := LinQG93.dvd
theorem TC93 : PWordG.TabCtx 93 CMap93.t CMap93.pm CMap93.ck Pilot.Q93.cfg where
  res := CMap93.res
  tabk := CMap93.tab
  cfgk := CMap93.cfgok
  dvd := LinQG93.dvd
  odd := by decide
theorem W93 : CompG.WordCtx 93 D93 CMap93.t LinQG93.kd CMap93.pm CMap93.ck Pilot.Q93.cfg
    (fun x : Pilot.SegBox Pilot.Q93.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 82800 1000000001 20
    S1G93.segs (Pilot.WordsP.hsOf Pilot.Q93.rs) (Pilot.S93.l30 ++ Pilot.S93.l31) where
  TF := TF93
  TC := TC93
  WC := Glue93.WC93
  C := Glue93.FC93
  hR3 := by decide
  hcap := by decide +kernel
  N := N93
theorem JF93 : CompG.JFacts D93 Pilot.Check95.p93 CMap93.t LinQG93.kd where
  hJ := by decide +kernel
  J0 := by decide +kernel
  k0 := by decide +kernel
  lb0 := by decide +kernel
  w0 := by decide +kernel
  b0 := by decide +kernel
  pos0 := rfl
  lbj := by decide +kernel
  wj := by decide +kernel
  bj := by decide +kernel
theorem htc93 : CompG.tabC Pilot.Check95.p93 = CMap93.t := by
  have h : Pilot.Check95.p93.slot = Pilot.Check95.p93.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot93 : ∀ x < Pilot.Check95.p93.t.nc, Pilot.Check95.p93.slot.getD x 0 < Pilot.Check95.p93.hs := by
  decide +kernel
theorem hJ6 : Pilot.Check95.p93.t.J = 6 := by
  decide +kernel
theorem len93 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).length = Pilot.Check95.p93.t.J := by
  have h1 : (Pilot.Check95.p93.outs o).length = 6 := rfl
  rw [h1, hJ6]
def g34 : Pilot.CheckP.CXSg := ⟨true, true, false, false, false, false, true, true, true, false, true, true, false,
  true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, true, true, true, false, true, true, true, true, true, true, false, true, false,
  false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D93.hs D93.wG D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7
      (fun cu => Pilot.CheckP.bodyGT D93.hs D93.wG D93.bG D93.TW D93.wG D93.t2 D93.t3 D93.t4 D93.t5 D93.t6 D93.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD 1 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5
      D93.m6 D93.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D93.hs D93.w cs g34 (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (o.getD 4
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD (1 + 1) [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5
      D93.m6 D93.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D93.hs D93.w cs g34 (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (o.getD 4
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD 3 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7
      (fun cs => Pilot.CheckP.bodyR 0 D93.hs D93.w cs false (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs false false F)) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5
      D93.m6 D93.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D93.hs D93.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p93.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5
      D93.m6 D93.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D93.hs D93.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem eG : (Pilot.Q93.o93.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.wG D93.fsG D93.n D93.lm D93.p0 D93.rt 0 0 true [Pilot.Fw93.f0.val],
     Pilot.WordsP.wordB D93.hs D93.wG D93.fsG D93.n D93.lm D93.p0 D93.rt 1 0 true [Pilot.Fw93.f0.val],
     Pilot.WordsP.wordB D93.hs D93.wG D93.fsG D93.n D93.lm D93.p0 D93.rt 2 0 true [Pilot.Fw93.f0.val],
     Pilot.WordsP.wordB D93.hs D93.wG D93.fsG D93.n D93.lm D93.p0 D93.rt 3 0 true [Pilot.Fw93.f0.val],
     Pilot.WordsP.wordB D93.hs D93.wG D93.fsG D93.n D93.lm D93.p0 D93.rt 4 0 true [Pilot.Fw93.f0.val]⟩ := rfl
theorem eT : (Pilot.Q93.o93.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D93.ft D93.n D93.lm 0 Pilot.Fw93.fT.val,
     Pilot.Words9.kind D93.ft D93.n D93.lm 1 Pilot.Fw93.fT.val,
     Pilot.Words9.kind D93.ft D93.n D93.lm 2 Pilot.Fw93.fT.val,
     Pilot.Words9.kind D93.ft D93.n D93.lm 3 Pilot.Fw93.fT.val,
     Pilot.Words9.kind D93.ft D93.n D93.lm 4 Pilot.Fw93.fT.val⟩ := rfl
theorem e3 : (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 0 1 g34.P0r [Pilot.Fw93.f2.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 1 1 g34.Wr [Pilot.Fw93.f2.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 2 1 g34.Rr [Pilot.Fw93.f2.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 3 1 g34.Ar [Pilot.Fw93.f2.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 4 1 g34.Mr [Pilot.Fw93.f2.val]⟩ := rfl
theorem e4 : (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 0 1 g34.P0i [Pilot.Fw93.f3.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 1 1 g34.Wi [Pilot.Fw93.f3.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 2 1 g34.Ri [Pilot.Fw93.f3.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 3 1 g34.Ai [Pilot.Fw93.f3.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 4 1 g34.Mi [Pilot.Fw93.f3.val]⟩ := rfl
theorem e2 : (Pilot.Q93.o93.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 0 1 false [Pilot.Fw93.f1.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 1 1 false [Pilot.Fw93.f1.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 2 1 false [Pilot.Fw93.f1.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 3 1 false [Pilot.Fw93.f1.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 4 1 false [Pilot.Fw93.f1.val]⟩ := rfl
theorem e5 : (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 0 1 g56.P0r [Pilot.Fw93.f4.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 1 1 g56.Wr [Pilot.Fw93.f4.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 2 1 g56.Rr [Pilot.Fw93.f4.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 3 1 g56.Ar [Pilot.Fw93.f4.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 4 1 g56.Mr [Pilot.Fw93.f4.val]⟩ := rfl
theorem e6 : (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 0 1 g56.P0i [Pilot.Fw93.f5.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 1 1 g56.Wi [Pilot.Fw93.f5.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 2 1 g56.Ri [Pilot.Fw93.f5.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 3 1 g56.Ai [Pilot.Fw93.f5.val],
     Pilot.WordsP.wordB D93.hs D93.w D93.fs D93.n D93.lm D93.p0 D93.rt 4 1 g56.Mi [Pilot.Fw93.f5.val]⟩ := rfl
structure Box93 : Prop where
  hG : Pilot.ChainH.cstU 10 29 618553 514745 410937 307130 203321 99514 (fun cu =>
    Pilot.CheckP.bodyGT 10 29 25 81 29 618552 514743 410934 307126 203316 99508 cu
      (Pilot.Q93.o93.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q93.o93.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  ok34 : ChainCXS.okOf23 true 0 10 27 g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) = true
  okA34 : ChainCXS.okOfA true 0 10 27 g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) = true
  pos2 : (Pilot.Q93.o93.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok56 : ChainCXS.okOf23 true 0 10 27 g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA true 0 10 27 g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
theorem lit93 : S1I.TLit 81 29 ⟨618552, 514743, 410934, 307126, 203316, 99508⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link93 : ChainLink.LinkLen ⟨618553, 514745, 410937, 307130, 203321, 99514⟩ ⟨618552, 514743, 410934, 307126,
    203316, 99508⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box93) : Pilot.ChainH.cstU D93.hs D93.wG D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 (fun cu =>
    Pilot.CheckP.bodyGT D93.hs D93.wG D93.bG D93.TW D93.wG D93.t2 D93.t3 D93.t4 D93.t5 D93.t6 D93.t7 cu
      (Pilot.Q93.o93.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q93.o93.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem k34 (B : Box93) : ChainCXS.okOf23 true 0 D93.hs D93.w g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok34
theorem kA34 (B : Box93) : ChainCXS.okOfA true 0 D93.hs D93.w g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA34
theorem b34 (B : Box93) : Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D93.hs D93.w cs g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 g34
    (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans (k34 B)
theorem bA34 (B : Box93) : Pilot.CheckP.bodyCX47 true 0 D93.hs D93.w cs0 g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D93.hs D93.w cs0 g34 (Pilot.Q93.o93.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 4 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA34 B)
theorem x2 (B : Box93) : Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D93.hs D93.w cs false (Pilot.Q93.o93.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 false
    (Pilot.Q93.o93.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem k56 (B : Box93) : ChainCXS.okOf23 true 0 D93.hs D93.w g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box93) : ChainCXS.okOfA true 0 D93.hs D93.w g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
theorem b56 (B : Box93) : Pilot.ChainH.cstS D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D93.hs D93.w cs g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D93.hs D93.w D93.m2 D93.m3 D93.m4 D93.m5 D93.m6 D93.m7 g56
    (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩)).trans (k56 B)
theorem bA56 (B : Box93) : Pilot.CheckP.bodyCX47 true 0 D93.hs D93.w cs0 g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D93.hs D93.w cs0 g56 (Pilot.Q93.o93.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q93.o93.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA56 B)
set_option maxHeartbeats 1000000 in
theorem g93 (B : Box93) : CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF)
    0 ∧
    CompG.GInfo 93 D93 CMap93.t LinQG93.kd W93.TF :=
  CompG.g_ok (o := Pilot.Q93.o93) (us := Pilot.Q93.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw93.f0.val)
    (FT := Pilot.Fw93.fT.val) W93 X93 JF93 Glue93.T93 Glue93.perm93 (outs0 Pilot.Q93.o93) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw93.f0.property
    (by decide +kernel) Pilot.Fw93.fT.property lit93 link93 (hG B)
set_option maxHeartbeats 1000000 in
theorem p12 (B : Box93) : CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF)
    1 ∧
    CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF) (1 + 1) :=
  EisG.eis_ok (o := Pilot.Q93.o93) (j := 1) (e := 3) (e' := 4) (g := g34) W93 X93 JF93 (g93 B).2
    (outs1 Pilot.Q93.o93) (outs2 Pilot.Q93.o93)
    (EisG.crep_of W93 (j := 1) (i := 2) (pre := 560) (F := Pilot.Fw93.f2.val) e3 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw93.f2.property)
    (EisG.crep_of W93 (j := 1 + 1) (i := 3) (pre := 830) (F := Pilot.Fw93.f3.val) e4 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw93.f3.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b34 B) (bA34 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem r3 (B : Box93) : CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF)
    3 :=
  CompG.real_ok (o := Pilot.Q93.o93) (j := 3) (e := 2) (i := 1) (pre := 290) (F := Pilot.Fw93.f1.val)
    (s0 := false) (sw := false) (sr := false) (sa := false) (sm := false) W93 X93 JF93 (g93 B).2
    (outs3 Pilot.Q93.o93) e2 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw93.f1.property (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem p45 (B : Box93) : CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF)
    4 ∧
    CompG.CompOK Pilot.Check95.p93 Pilot.Q93.o93 (CompG.dT 93 D93 CMap93.t LinQG93.kd W93.TF) (4 + 1) :=
  EisG.eis_ok (o := Pilot.Q93.o93) (j := 4) (e := 5) (e' := 6) (g := g56) W93 X93 JF93 (g93 B).2
    (outs4 Pilot.Q93.o93) (outs5 Pilot.Q93.o93)
    (EisG.crep_of W93 (j := 4) (i := 4) (pre := 1100) (F := Pilot.Fw93.f4.val) e5 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw93.f4.property)
    (EisG.crep_of W93 (j := 4 + 1) (i := 5) (pre := 1370) (F := Pilot.Fw93.f5.val) e6 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw93.f5.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b56 B) (bA56 B) rfl rfl
theorem lowCert93_of (hN : BridgeP.NodeSoundP Pilot.Check95.p93 Pilot.Q93.o93 275) (B : Box93) : LowCert 93 := by
  refine CompG.lowCert_of X93 N93 W93.TF htc93 W93.WC (by decide) LongQ93.longCert hN hslot93
    (len93 Pilot.Q93.o93) ?_
  intro j hj
  rw [hJ6] at hj
  interval_cases j
  · exact (g93 B).1
  · exact (p12 B).1
  · exact (p12 B).2
  · exact (r3 B)
  · exact (p45 B).1
  · exact (p45 B).2
theorem lowCert93 {Kc KA : ℕ} (C : NdG.NdCtx 93 Pilot.Check95.p93 Pilot.LinT.t93 Pilot.Nd93.pP ThrQ93.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p93 (Pilot.Check95.p93.outs Pilot.Q93.o93) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t93.J,
        NdG.RecP Pilot.Check95.p93 Pilot.Q93.o93 Pilot.Nd93.pP Pilot.Nd93.XsP k j)
    (B : Box93) : LowCert 93 :=
  lowCert93_of (Inst93R1.nodeSound93_r C hrec) B
end CutSound.Inst93G
end
end
