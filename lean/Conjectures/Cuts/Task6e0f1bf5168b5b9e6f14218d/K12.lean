import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
section
namespace CutSound.CMap95
abbrev t : Pilot.NodesL.Tab := S1DigQ.relabT Pilot.LinT.t95 4 9
def res : ClassQ.resB t 95 = true := (S1DigQ.resB_relab Pilot.LinT.t95 4 9 95).trans LinQG95.res
def mul : ClassQ.mulB t 95 9 LinQG95.kd = true := S1DigQ.mulB_relab 4 LinQG95.mul
def kds : ClassQ.kdB LinQG95.kd t.J = true :=
  (congrArg (ClassQ.kdB LinQG95.kd) (S1DigQ.J_relab Pilot.LinT.t95 4 9)).trans LinQG95.kds
def chk : DomQ.chB t LinQG95.kd = true := (S1DigQ.chB_relab Pilot.LinT.t95 4 9 LinQG95.kd).trans LinQG95.chk
theorem orth : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
    (fun j x => t.kA j x.val) :=
  S1DigQ.orth_relab (v := 7) (by decide) LinQG95.mul (PagesL1b.orth_ofK Pilot.LinTTestD.orth95)
def pm : List (List ℕ) := [[0], [6], [7], [3], [4], [5], [1], [2]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5], [6], [7]]
def wix : List ℕ := [1, 7, 8, 4, 5, 6, 2, 3]
def jx : List ℕ := [8, 0, 6, 7, 3, 4, 5, 1, 2]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (48, 1, 1), (1, 4, 1), (49, 2, 1), (50, 5, 1), (3, 6, 1), (51, 3, 1), (4, 8, 1), (5, 3, 1), (53, 6, 1), (6, 5, 1), (54, 7, 1), (55, 4, 1), (8, 1, 1), (56, 0, 1), (10, 1, 1), (58, 4, 1), (11, 2, 1), (59, 7, 1), (60, 6, 1), (13, 3, 1), (61, 8, 1), (14, 8, 1), (15, 6, 1), (63, 5, 1), (16, 7, 1), (64, 2, 1), (65, 1, 1), (18, 0, 1), (19, 0, 1), (20, 4, 1), (68, 2, 1), (21, 7, 1), (69, 5, 1), (70, 3, 1), (23, 8, 1), (71, 8, 1), (24, 3, 1), (25, 5, 1), (73, 7, 1), (26, 2, 1), (74, 4, 1), (75, 0, 1), (76, 0, 1), (29, 1, 1), (30, 2, 1), (78, 7, 1), (31, 5, 1), (79, 6, 1), (80, 8, 1), (33, 8, 1), (81, 3, 1), (34, 6, 1), (35, 7, 1), (83, 2, 1), (36, 4, 1), (84, 1, 1), (38, 0, 1), (86, 1, 1), (39, 4, 1), (40, 7, 1), (88, 5, 1), (41, 6, 1), (89, 3, 1), (90, 8, 1), (43, 3, 1), (91, 6, 1), (44, 5, 1), (45, 2, 1), (93, 4, 1), (46, 1, 1), (94, 0, 1)],
   [(0, 0, 1), (48, 1, 0), (1, 4, 0), (49, 2, -1), (50, 5, 1), (3, 6, 0), (51, 3, 0), (4, 8, -1), (5, 3, 1), (53, 6, 0), (6, 5, 0), (54, 7, 1), (55, 4, 1), (8, 1, 0), (56, 0, 0), (10, 1, -1), (58, 4, 0), (11, 2, 0), (59, 7, -1), (60, 6, 1), (13, 3, 0), (61, 8, 0), (14, 8, 1), (15, 6, -1), (63, 5, 0), (16, 7, 0), (64, 2, 1), (65, 1, 1), (18, 0, 0), (19, 0, -1), (20, 4, -1), (68, 2, 0), (21, 7, 0), (69, 5, -1), (70, 3, -1), (23, 8, 0), (71, 8, 0), (24, 3, -1), (25, 5, -1), (73, 7, 0), (26, 2, 0), (74, 4, -1), (75, 0, -1), (76, 0, 0), (29, 1, 1), (30, 2, 1), (78, 7, 0), (31, 5, 0), (79, 6, -1), (80, 8, 1), (33, 8, 0), (81, 3, 0), (34, 6, 1), (35, 7, -1), (83, 2, 0), (36, 4, 0), (84, 1, -1), (38, 0, 0), (86, 1, 0), (39, 4, 1), (40, 7, 1), (88, 5, 0), (41, 6, 0), (89, 3, 1), (90, 8, -1), (43, 3, 0), (91, 6, 0), (44, 5, 1), (45, 2, -1), (93, 4, 0), (46, 1, 0), (94, 0, 1)],
   [(0, 0, 0), (48, 1, 1), (1, 4, -1), (49, 2, 0), (50, 5, 0), (3, 6, -1), (51, 3, -1), (4, 8, 0), (5, 3, 0), (53, 6, 1), (6, 5, -1), (54, 7, 0), (55, 4, 0), (8, 1, -1), (56, 0, -1), (10, 1, 0), (58, 4, 1), (11, 2, 1), (59, 7, 0), (60, 6, 0), (13, 3, 1), (61, 8, 1), (14, 8, 0), (15, 6, 0), (63, 5, 1), (16, 7, -1), (64, 2, 0), (65, 1, 0), (18, 0, 1), (19, 0, 0), (20, 4, 0), (68, 2, -1), (21, 7, 1), (69, 5, 0), (70, 3, 0), (23, 8, -1), (71, 8, -1), (24, 3, 0), (25, 5, 0), (73, 7, 1), (26, 2, -1), (74, 4, 0), (75, 0, 0), (76, 0, 1), (29, 1, 0), (30, 2, 0), (78, 7, -1), (31, 5, 1), (79, 6, 0), (80, 8, 0), (33, 8, 1), (81, 3, 1), (34, 6, 0), (35, 7, 0), (83, 2, 1), (36, 4, 1), (84, 1, 0), (38, 0, -1), (86, 1, -1), (39, 4, 0), (40, 7, 0), (88, 5, -1), (41, 6, 1), (89, 3, 0), (90, 8, 0), (43, 3, -1), (91, 6, -1), (44, 5, 0), (45, 2, 0), (93, 4, -1), (46, 1, 1), (94, 0, 0)],
   [(0, 0, 1), (48, 1, -1), (1, 4, -1), (49, 2, 1), (50, 5, 1), (3, 6, 1), (51, 3, -1), (4, 8, 1), (5, 3, 1), (53, 6, -1), (6, 5, -1), (54, 7, -1), (55, 4, 1), (8, 1, 1), (56, 0, -1), (10, 1, -1), (58, 4, -1), (11, 2, 1), (59, 7, 1), (60, 6, 1), (13, 3, -1), (61, 8, 1), (14, 8, -1), (15, 6, -1), (63, 5, -1), (16, 7, -1), (64, 2, -1), (65, 1, 1), (18, 0, -1), (19, 0, 1), (20, 4, -1), (68, 2, 1), (21, 7, 1), (69, 5, 1), (70, 3, -1), (23, 8, 1), (71, 8, -1), (24, 3, 1), (25, 5, -1), (73, 7, -1), (26, 2, -1), (74, 4, 1), (75, 0, -1), (76, 0, 1), (29, 1, -1), (30, 2, 1), (78, 7, 1), (31, 5, 1), (79, 6, 1), (80, 8, 1), (33, 8, -1), (81, 3, 1), (34, 6, -1), (35, 7, -1), (83, 2, -1), (36, 4, 1), (84, 1, 1), (38, 0, 1), (86, 1, -1), (39, 4, -1), (40, 7, 1), (88, 5, 1), (41, 6, 1), (89, 3, -1), (90, 8, -1), (43, 3, 1), (91, 6, -1), (44, 5, -1), (45, 2, -1), (93, 4, 1), (46, 1, 1), (94, 0, -1)],
   [(0, 0, 1), (48, 1, 0), (1, 4, 0), (49, 2, -1), (50, 5, 1), (3, 6, 0), (51, 3, 0), (4, 8, -1), (5, 3, 1), (53, 6, 0), (6, 5, 0), (54, 7, -1), (55, 4, 1), (8, 1, 0), (56, 0, 0), (10, 1, 1), (58, 4, 0), (11, 2, 0), (59, 7, -1), (60, 6, 1), (13, 3, 0), (61, 8, 0), (14, 8, -1), (15, 6, 1), (63, 5, 0), (16, 7, 0), (64, 2, -1), (65, 1, 1), (18, 0, 0), (19, 0, -1), (20, 4, 1), (68, 2, 0), (21, 7, 0), (69, 5, -1), (70, 3, 1), (23, 8, 0), (71, 8, 0), (24, 3, -1), (25, 5, 1), (73, 7, 0), (26, 2, 0), (74, 4, -1), (75, 0, 1), (76, 0, 0), (29, 1, -1), (30, 2, 1), (78, 7, 0), (31, 5, 0), (79, 6, -1), (80, 8, 1), (33, 8, 0), (81, 3, 0), (34, 6, -1), (35, 7, 1), (83, 2, 0), (36, 4, 0), (84, 1, -1), (38, 0, 0), (86, 1, 0), (39, 4, -1), (40, 7, 1), (88, 5, 0), (41, 6, 0), (89, 3, -1), (90, 8, 1), (43, 3, 0), (91, 6, 0), (44, 5, -1), (45, 2, 1), (93, 4, 0), (46, 1, 0), (94, 0, -1)],
   [(0, 0, 0), (48, 1, 1), (1, 4, -1), (49, 2, 0), (50, 5, 0), (3, 6, 1), (51, 3, -1), (4, 8, 0), (5, 3, 0), (53, 6, 1), (6, 5, -1), (54, 7, 0), (55, 4, 0), (8, 1, 1), (56, 0, -1), (10, 1, 0), (58, 4, 1), (11, 2, -1), (59, 7, 0), (60, 6, 0), (13, 3, 1), (61, 8, -1), (14, 8, 0), (15, 6, 0), (63, 5, 1), (16, 7, -1), (64, 2, 0), (65, 1, 0), (18, 0, 1), (19, 0, 0), (20, 4, 0), (68, 2, 1), (21, 7, -1), (69, 5, 0), (70, 3, 0), (23, 8, 1), (71, 8, -1), (24, 3, 0), (25, 5, 0), (73, 7, 1), (26, 2, -1), (74, 4, 0), (75, 0, 0), (76, 0, -1), (29, 1, 0), (30, 2, 0), (78, 7, 1), (31, 5, -1), (79, 6, 0), (80, 8, 0), (33, 8, 1), (81, 3, -1), (34, 6, 0), (35, 7, 0), (83, 2, 1), (36, 4, -1), (84, 1, 0), (38, 0, 1), (86, 1, -1), (39, 4, 0), (40, 7, 0), (88, 5, 1), (41, 6, -1), (89, 3, 0), (90, 8, 0), (43, 3, 1), (91, 6, -1), (44, 5, 0), (45, 2, 0), (93, 4, 1), (46, 1, -1), (94, 0, 0)],
   [(0, 0, 1), (48, 1, -1), (1, 4, -1), (49, 2, 1), (50, 5, 1), (3, 6, -1), (51, 3, -1), (4, 8, 1), (5, 3, 1), (53, 6, -1), (6, 5, -1), (54, 7, 1), (55, 4, 1), (8, 1, -1), (56, 0, -1), (10, 1, 1), (58, 4, -1), (11, 2, -1), (59, 7, 1), (60, 6, 1), (13, 3, -1), (61, 8, -1), (14, 8, 1), (15, 6, 1), (63, 5, -1), (16, 7, -1), (64, 2, 1), (65, 1, 1), (18, 0, -1), (19, 0, 1), (20, 4, 1), (68, 2, -1), (21, 7, -1), (69, 5, 1), (70, 3, 1), (23, 8, -1), (71, 8, -1), (24, 3, 1), (25, 5, 1), (73, 7, -1), (26, 2, -1), (74, 4, 1), (75, 0, 1), (76, 0, -1), (29, 1, 1), (30, 2, 1), (78, 7, -1), (31, 5, -1), (79, 6, 1), (80, 8, 1), (33, 8, -1), (81, 3, -1), (34, 6, 1), (35, 7, 1), (83, 2, -1), (36, 4, -1), (84, 1, 1), (38, 0, -1), (86, 1, -1), (39, 4, 1), (40, 7, 1), (88, 5, -1), (41, 6, -1), (89, 3, 1), (90, 8, 1), (43, 3, -1), (91, 6, -1), (44, 5, 1), (45, 2, 1), (93, 4, -1), (46, 1, -1), (94, 0, 1)],
   [(0, 0, 1), (48, 1, 1), (1, 4, 1), (49, 2, 1), (50, 5, 1), (3, 6, -1), (51, 3, 1), (4, 8, 1), (5, 3, 1), (53, 6, 1), (6, 5, 1), (54, 7, -1), (55, 4, 1), (8, 1, -1), (56, 0, 1), (10, 1, -1), (58, 4, 1), (11, 2, -1), (59, 7, 1), (60, 6, 1), (13, 3, 1), (61, 8, -1), (14, 8, -1), (15, 6, -1), (63, 5, 1), (16, 7, 1), (64, 2, -1), (65, 1, 1), (18, 0, 1), (19, 0, 1), (20, 4, -1), (68, 2, -1), (21, 7, -1), (69, 5, 1), (70, 3, -1), (23, 8, -1), (71, 8, 1), (24, 3, 1), (25, 5, -1), (73, 7, 1), (26, 2, 1), (74, 4, 1), (75, 0, -1), (76, 0, -1), (29, 1, -1), (30, 2, 1), (78, 7, -1), (31, 5, -1), (79, 6, 1), (80, 8, 1), (33, 8, 1), (81, 3, -1), (34, 6, -1), (35, 7, -1), (83, 2, 1), (36, 4, -1), (84, 1, 1), (38, 0, -1), (86, 1, 1), (39, 4, -1), (40, 7, 1), (88, 5, -1), (41, 6, -1), (89, 3, -1), (90, 8, -1), (43, 3, -1), (91, 6, 1), (44, 5, -1), (45, 2, -1), (93, 4, -1), (46, 1, -1), (94, 0, -1)]]
theorem hJ : t.J = 8 := by decide +kernel
def tab : S1DigQ.tabB t 95 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q95.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 8, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 8, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 9, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 8) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q95.cfg hb (SegQ.bcnt 95 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 95 9 LinQG95.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 95) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 95 9 LinQG95.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG95.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap95
end
section
noncomputable section
namespace CutSound.PWord95
open CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PWordKind
def WRep (h w n : ℕ) (s : Bool) (V : ℕ) (X : ℕ → ℕ → ℤ) : Prop :=
  1 ≤ V → (V : ℤ) = ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) h n X)
structure CoordRep {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (w : ℕ)
    (c : G → ℤ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (s0 sw sr sa sm : Bool) (V0 Vw Vr Va Vm : ℕ) : Prop where
  p0 : WRep h w n s0 V0 (fun l b => LinkG.prjc S c P0 (a0 + l) b)
  wv : WRep h w (n + 1) sw Vw (fun l b => LinkG.prjc S c W (a0 + l) b)
  r1 : WRep h w n sr Vr (fun l b => LinkG.prjc S c R1 (a0 + l) b)
  av : WRep h w n sa Va (fun l b => LinkG.prjc S c A (a0 + l) b)
  am : WRep h w (n + 1) sm Vm (fun l b => LinkG.prjc S c Am (a0 + l) b)
structure GRep {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (w a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (V0 Vw Vr Va Vm : ℕ) : Prop where
  p0 : V0 = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), P0 x (a0 + l))
  wv : Vw = Layout.enc (2 ^ w) h (n + 1)
    (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), W x (a0 + l))
  r1 : Vr = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), R1 x (a0 + l))
  av : Va = Layout.enc (2 ^ w) h n (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), A x (a0 + l))
  am : Vm = Layout.enc (2 ^ w) h (n + 1)
    (fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), Am x (a0 + l))
theorem irQ_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (c : G → ℤ)
    (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) :
    OrdQD.irQ S c a0 n P0 W R1 A Am = ⟨n, n + 1, n, n, n + 1, fun l b => LinkG.prjc S c P0 (a0 + l) b,
      fun l b => LinkG.prjc S c W (a0 + l) b, fun l b => LinkG.prjc S c R1 (a0 + l) b,
      fun l b => LinkG.prjc S c A (a0 + l) b, fun l b => LinkG.prjc S c Am (a0 + l) b⟩ := rfl
theorem gQ_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) :
    DomQ.gQ S a0 n P0 W R1 A Am = ⟨n, n + 1, n, n, n + 1,
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), P0 x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), W x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), R1 x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), A x (a0 + l),
      fun l b => ∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), Am x (a0 + l)⟩ := rfl
theorem nthD_getD {β : Type*} (d : β) : ∀ (l : List β) (i : ℕ), PWordQ95.nthD l i d = l.getD i d
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | _ :: r, i + 1 => nthD_getD d r i
theorem esq_ent (i : ℕ) : PWordQ95.esq i = S1DigQ.ent Pilot.Q95.cfg i := by
  unfold PWordQ95.esq PWordQ95.Xq S1DigQ.ent
  rw [nthD_getD]
  rfl
theorem prjc_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) (c : G → ℤ)
    {F : G → ℕ → ℕ} {L : ℕ} (hF : ∀ x, F x L = 0) (b : ℕ) : LinkG.prjc S c F L b = 0 := by
  unfold LinkG.prjc LaneG.prj
  exact Finset.sum_eq_zero (fun x _ => by rw [hF x, Nat.cast_zero, mul_zero])
theorem prjc_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} (S : LinkG.Slot G h) {c : G → ℤ}
    (hc : ∀ x, c x = 1) (F : G → ℕ → ℕ) (L b : ℕ) :
    LinkG.prjc S c F L b = ((∑ x ∈ Finset.univ.filter (fun x : G => S.sl x = b), F x L : ℕ) : ℤ) := by
  unfold LinkG.prjc LaneG.prj
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [hc x, one_mul])
theorem enc_natCast (w h n : ℕ) (Y : ℕ → ℕ → ℕ) :
    ((Layout.enc (2 ^ w) h n Y : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) h n (fun l s => (Y l s : ℤ)) := by
  rw [← dw_enc]
  exact dw_cast w h n Y
theorem g_of {w h n V : ℕ} {X : ℕ → ℕ → ℤ} {Y : ℕ → ℕ → ℕ} (hV : (V : ℤ) = Layout.enc ((2:ℤ) ^ w) h n X)
    (hX : ∀ l s, s < h → X l s = (Y l s : ℤ)) : V = Layout.enc (2 ^ w) h n Y := by
  have e : ((Layout.enc (2 ^ w) h n Y : ℕ) : ℤ) = Layout.enc ((2:ℤ) ^ w) h n X := by
    rw [enc_natCast]
    exact PWordW5.enc_congr _ h n (fun l s hs => (hX l s hs).symm)
  exact Nat.cast_injective (hV.trans e.symm)
theorem sumF_neg0 (F : ℕ → ℕ → ℕ) (b J : ℕ) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.2.2 = false) → sumF F b J true es = 0
  | [], _ => rfl
  | (a, c, g) :: r, hpos => by
    have hg : g = false := hpos (a, c, g) List.mem_cons_self
    have ih := sumF_neg0 F b J r (fun e he => hpos e (List.mem_cons_of_mem _ he))
    show (if c = b ∧ g = true then F a J else 0) + sumF F b J true r = 0
    rw [if_neg (fun hh : c = b ∧ g = true => absurd (hg.symm.trans hh.2) (by decide)), ih]
theorem digF0_lt {q hs w fs mode : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, 0, es) = true) {F : ℕ → ℕ → ℕ} {J : ℕ}
    (hF : ∀ a < q, F a J < 64) (b : ℕ) : digF fs 0 F es b J < 2 ^ fs := by
  obtain ⟨_, _, _, _, hes, hslot⟩ := SegPSem.partOk_iff hX
  have hrows : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hP := PWordW5.sumF_le F hF false es hrows (b := b)
  have hp1 : 0 < 2 ^ fs := Nat.two_pow_pos fs
  have hd : digF fs 0 F es b J = sumF F b J false es := by
    unfold digF
    exact if_pos rfl
  rw [hd]
  by_cases hb : b < hs
  · have hsb := (SegPSem.slot_bounds (hslot b hb)).1 rfl
    omega
  · have z0 := PWordW5.cntS_zero false (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    omega
theorem phi0_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ} {r b : ℕ}
    (hneg : ∀ J, sumF F b J true es = 0)
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      ((sumF F b (3 * L + r) false es : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es : ℕ) : ℤ) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    pZ (digF fs 0 F es) lo hi a0 r l b = Ψ r (a0 + l) b := by
  unfold pZ pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · have hd : digF fs 0 F es b (3 * (a0 + l) + r) = sumF F b (3 * (a0 + l) + r) false es := by
      unfold digF
      exact if_pos rfl
    rw [if_pos hw, hd, ← hP (a0 + l) hw.1 hw.2, hneg, Nat.cast_zero, sub_zero]
  · rw [if_neg hw, hZ (a0 + l) (by omega), Nat.cast_zero]
theorem split95 {i hs w fs mode bia : ℕ} (hi : i < 8)
    (hXi : PWordQ95.Xq i = (hs, w, fs, mode, bia, PWordQ95.esq i)) :
    Pilot.Q95.cfg = Pilot.Q95.cfg.take i ++ (hs, w, fs, mode, bia, PWordQ95.esq i) :: Pilot.Q95.cfg.drop (i + 1) := by
  have hlen : Pilot.Q95.cfg.length = 8 := rfl
  rw [← hXi]
  exact PWordQ95.split_at PWordQ95.dX Pilot.Q95.cfg i (by rw [hlen]; exact hi)
theorem partOk95 {i hs w fs mode bia : ℕ} (hi : i < 8)
    (hXi : PWordQ95.Xq i = (hs, w, fs, mode, bia, PWordQ95.esq i)) :
    SegPSem.partOk 95 (hs, w, fs, mode, bia, PWordQ95.esq i) = true := by
  have hsp := split95 hi hXi
  have hall : ∀ X ∈ Pilot.Q95.cfg, SegPSem.partOk 95 X = true := List.all_eq_true.mp S1G95.cfgOk
  exact hall _ (by rw [hsp]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
theorem segOK95 {i hs w fs mode bia pre : ℕ} (hi : i < 8)
    (hXi : PWordQ95.Xq i = (hs, w, fs, mode, bia, PWordQ95.esq i)) (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) :
    ∀ x ∈ S1G95.segs,
      SegOK 95 67200 1000000001 84250 pre hs w fs bia (PWordQ95.esq i) x.1 x.2.2.2.1 x.2.2.2.2.val := by
  have hsp := split95 hi hXi
  intro x hx
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G95.elem hx
  refine ⟨by omega, bcnt64 S1G95.cover hj ⟨hb1, hb2⟩ h3 h17 S1G95.hodd S1G95.hq3 S1G95.hqL S1G95.hcap
    (S1G95.okP hx), ?_⟩
  rw [← hpre]
  exact S1G95.part hx hsp
theorem c64_95 {i hs w fs mode bia pre : ℕ} (hi : i < 8)
    (hXi : PWordQ95.Xq i = (hs, w, fs, mode, bia, PWordQ95.esq i)) (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) :
    ∀ J, 252752 ≤ J → J < 1392604 → ∀ a < 95, fcntQ 95 67200 1000000001 a J < 64 := by
  intro J h1 h2
  exact PWordW5.win64 (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val)
    S1G95.segs 252752 PWordQ95.contig95 (segOK95 hi hXi hpre) J h1 (by rw [PWordQ95.end95]; exact h2)
theorem sgn95 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {i j : ℕ} (hj : j < 8)
    (hpm : CMap95.pm.getD j [] = [i]) {r : ℕ} (hr : r < 3) (b L : ℕ) (hL : 1 ≤ 3 * L + r) :
    ((sumF (fcntQ 95 67200 1000000001) b (3 * L + r) false (PWordQ95.esq i) : ℕ) : ℤ) -
      ((sumF (fcntQ 95 67200 1000000001) b (3 * L + r) true (PWordQ95.esq i) : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq CMap95.t j) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b := by
  have h := PWordW5.sgn_glob S hS CMap95.res CMap95.tab CMap95.cfgok (by rw [CMap95.hJ]; exact hj) hpm
    LinQG95.dvd (by decide) (R := 22400) (B := Node.cap) (L := L) (by norm_num) (by decide) hr hL b
  rw [show (3:ℕ) * 22400 = 67200 by norm_num, show Node.cap + 1 = 1000000001 by decide, ← esq_ent] at h
  exact h
theorem zero95 (S : LinkG.Slot (ZMod 95)ˣ 9) (c : (ZMod 95)ˣ → ℤ) {r : ℕ} (hr : r < 3) (b L : ℕ)
    (hL : 3 * L + r < 252752 ∨ 1392604 ≤ 3 * L + r) :
    LinkG.prjc S c (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b = 0 :=
  prjc_zero (F := PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) (L := L) S c
    (fun x => PArr.pa_zero_win (by norm_num) PWordT95.e_lo PWordT95.e_hi hr hL x) b
theorem part95 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {i j pre : ℕ}
    (hi : i < 8) (hj : j < 8) (hpm : CMap95.pm.getD j [] = [i])
    (hXi : PWordQ95.Xq i = (9, 27, 9, 0, 1, PWordQ95.esq i)) (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) :
    (∀ b J, 252752 ≤ J → J < 1392604 → digF 9 1 (fcntQ 95 67200 1000000001) (PWordQ95.esq i) b J < 2 ^ 9) ∧
    PWordW5.PhiOK S (ClassQ.chq CMap95.t j) (ClassQ.kq 95) 22400 Node.cap 9 9 379952 2 0 84250 252752 1392604
      (digF 9 1 (fcntQ 95 67200 1000000001) (PWordQ95.esq i)) := by
  have hX := partOk95 hi hXi
  have h64 := c64_95 hi hXi hpre
  refine ⟨fun b J h1 h2 => (PWordW5.digF_lt hX (h64 J h1 h2) b).1, ?_⟩
  have hN : ∀ b J, 252752 ≤ J → J < 1392604 →
      sumF (fcntQ 95 67200 1000000001) b J true (PWordQ95.esq i) ≤ 2 ^ (9 - 1) :=
    fun b J h1 h2 => (PWordW5.digF_lt hX (h64 J h1 h2) b).2
  intro r hr l b _
  rw [show 3 * 84250 + 2 = 252752 by norm_num, show 3 * 84250 + 3 * (379952 - 1) + 0 + 1 = 1392604 by norm_num]
  exact PWordW5.phi_eq
    (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t j) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
    (hN b) (fun L h1 _ => sgn95 S hS hj hpm hr b L (by omega)) (fun L hL => zero95 S _ hr b L hL) l
theorem coord95 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {i j pre : ℕ}
    (hi : i < 8) (hj : j < 8) (hpm : CMap95.pm.getD j [] = [i])
    (hXi : PWordQ95.Xq i = (9, 27, 9, 0, 1, PWordQ95.esq i)) (hpre : cfgWQ (Pilot.Q95.cfg.take i) = pre) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 pre 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t j) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) := by
  have hfine : fw 27 9 9 379952
      (pW (digF 9 1 (fcntQ 95 67200 1000000001) (PWordQ95.esq i)) 252752 1392604 84250) = F :=
    (hF.trans ((PWordQ95.fine95 hi hXi hpre).trans (fw_win _ _ _ _ _ _ _ _))).symm
  subst hfine
  obtain ⟨hD, hΦ⟩ := part95 S hS hi hj hpm hXi hpre
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq CMap95.t j) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap 2) (84250 - 1) b = 0 :=
    fun b => zero95 S _ (by norm_num) b _ (Or.inl (by norm_num))
  have hloM : Edge.ideal (3 * 22400) (3 * (84250 + 232754)) ≤ 1400016 :=
    le_trans (PArr.ideal_mono (by norm_num)) (le_of_eq PWordT95.e_mx.symm)
  have hhiM : 1400016 ≤ Edge.ideal (3 * 22400) (3 * (84250 + 232754) + 2) := le_of_eq PWordT95.e_mx
  exact ⟨PWordW5.rep0 S _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD
      (by norm_num) hΦ,
    PWordW5.rep1 S _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hD (by norm_num) hΦ hZ1,
    PWordW5.rep2 S _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD
      (by norm_num) hΦ,
    PWordW5.rep3 S _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD
      (by norm_num) hΦ,
    PWordW5.rep4 S _ _ (by norm_num) hloM hhiM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hD (by norm_num) hΦ⟩
theorem xq_of {i hs w fs mode bia : ℕ}
    (h : (PWordQ95.Xq i).1 = hs ∧ (PWordQ95.Xq i).2.1 = w ∧ (PWordQ95.Xq i).2.2.1 = fs ∧
      (PWordQ95.Xq i).2.2.2.1 = mode ∧ (PWordQ95.Xq i).2.2.2.2.1 = bia) :
    PWordQ95.Xq i = (hs, w, fs, mode, bia, PWordQ95.esq i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4 h5
  rfl
theorem xq0 : PWordQ95.Xq 0 = (9, 30, 10, 1, 0, PWordQ95.esq 0) := xq_of (by decide +kernel)
theorem xq1 : PWordQ95.Xq 1 = (9, 27, 9, 0, 1, PWordQ95.esq 1) := xq_of (by decide +kernel)
theorem xq2 : PWordQ95.Xq 2 = (9, 27, 9, 0, 1, PWordQ95.esq 2) := xq_of (by decide +kernel)
theorem xq3 : PWordQ95.Xq 3 = (9, 27, 9, 0, 1, PWordQ95.esq 3) := xq_of (by decide +kernel)
theorem xq4 : PWordQ95.Xq 4 = (9, 27, 9, 0, 1, PWordQ95.esq 4) := xq_of (by decide +kernel)
theorem xq5 : PWordQ95.Xq 5 = (9, 27, 9, 0, 1, PWordQ95.esq 5) := xq_of (by decide +kernel)
theorem xq6 : PWordQ95.Xq 6 = (9, 27, 9, 0, 1, PWordQ95.esq 6) := xq_of (by decide +kernel)
theorem xq7 : PWordQ95.Xq 7 = (9, 27, 9, 0, 1, PWordQ95.esq 7) := xq_of (by decide +kernel)
theorem g0pos : ∀ e ∈ PWordQ95.esq 0, e.2.2 = false := by decide +kernel
theorem coord1 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 1485 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 1) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 6) (by norm_num) (by norm_num) (by decide) xq6 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord2 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 1728 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 2) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 7) (by norm_num) (by norm_num) (by decide) xq7 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord3 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 756 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 3) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 3) (by norm_num) (by norm_num) (by decide) xq3 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord4 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 999 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 4) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 4) (by norm_num) (by norm_num) (by decide) xq4 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord5 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 1242 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 5) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 5) (by norm_num) (by norm_num) (by decide) xq5 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord6 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 270 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 6) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 1) (by norm_num) (by norm_num) (by decide) xq1 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem coord7 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 27) 20 (Pilot.WordsP.leavesH 84250 513 9 27 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s0 s1 s2 s3 s4 : Bool) :
    CoordRep S 27 (ClassQ.chq CMap95.t 7) 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      s0 s1 s2 s3 s4 (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 0 1 s0 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 1 1 s1 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 2 1 s2 [F])
      (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 3 1 s3 [F]) (Pilot.WordsP.wordB 9 27 9 379952 232754 2 0 4 1 s4 [F]) :=
  coord95 S hS (i := 2) (by norm_num) (by norm_num) (by decide) xq2 (by decide +kernel) hF s0 s1 s2 s3 s4
theorem g95 (S : LinkG.Slot (ZMod 95)ˣ 9) (hS : ∀ u, S.sl u = ClassQ.slq CMap95.t u) {F : ℕ}
    (hF : F = Pilot.WordsP.catS (2 * 9 * 30) 20 (Pilot.WordsP.leavesH 84250 0 9 30 252752
      (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32))) (s : Bool) :
    GRep S 30 84250 379952 (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap)
      (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap)
      (Pilot.WordsP.wordB 9 30 10 379952 232754 2 0 0 0 s [F]) (Pilot.WordsP.wordB 9 30 10 379952 232754 2 0 1 0 s [F])
      (Pilot.WordsP.wordB 9 30 10 379952 232754 2 0 2 0 s [F]) (Pilot.WordsP.wordB 9 30 10 379952 232754 2 0 3 0 s [F])
      (Pilot.WordsP.wordB 9 30 10 379952 232754 2 0 4 0 s [F]) := by
  have hpre : cfgWQ (Pilot.Q95.cfg.take 0) = 0 := by decide +kernel
  have hfine : fw 30 9 10 379952
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) = F :=
    (hF.trans ((PWordQ95.fine95 (by norm_num) xq0 hpre).trans (fw_win _ _ _ _ _ _ _ _))).symm
  subst hfine
  have hX := partOk95 (by norm_num) xq0
  have h64 := c64_95 (by norm_num) xq0 hpre
  have hφ : ∀ r l b,
      pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250 r l b < 2 ^ 10 :=
    fun r l b => PWordW5.winD_lt' (D := digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) (lo := 252752)
      (hi := 1392604) (fun b J h1 h2 => digF0_lt hX (h64 J h1 h2) b) _ _
  have hz : ∀ r l b, 379952 ≤ l →
      pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250 r l b = 0 :=
    fun r l b hl => winD_hi (by omega)
  have hc1 : ∀ x, ClassQ.chq CMap95.t 0 x = 1 := DomQ.ch0_one CMap95.res CMap95.chk
  have hΦ : ∀ r < 3, ∀ l b, b < 9 →
      ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250 r l b : ℕ) : ℤ) - 0 =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) (84250 + l) b := by
    intro r hr l b _
    rw [sub_zero]
    exact phi0_eq
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (fun J => sumF_neg0 _ b J _ g0pos)
      (fun L h1 _ => sgn95 S hS (i := 0) (j := 0) (by norm_num) (by decide) hr b L (by omega))
      (fun L hL => zero95 S _ hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap 2) (84250 - 1) b = 0 :=
    fun b => zero95 S _ (by norm_num) b _ (Or.inl (by norm_num))
  have hloM : Edge.ideal (3 * 22400) (3 * (84250 + 232754)) ≤ 1400016 :=
    le_trans (PArr.ideal_mono (by norm_num)) (le_of_eq PWordT95.e_mx.symm)
  have hhiM : 1400016 ≤ Edge.ideal (3 * 22400) (3 * (84250 + 232754) + 2) := le_of_eq PWordT95.e_mx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := kind0_enc (w := 30) (hs := 9) (fs := 10) (S := 379952) (lm := 232754)
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) (by norm_num) (by norm_num)
      (by norm_num) hφ
    rw [← wordB_m0 9 30 10 379952 232754 2 0 0 s] at e
    refine g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA0
      (Ψp := fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (a0 := 84250) (hs := 9) hΦ l b hb
    have z : kA0 (fun _ _ _ => (0:ℤ)) l b = 0 := rfl
    rw [z, sub_zero] at e1
    have e2 : kA0 (fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (ChainLinkG.P0c (ClassQ.kq 95) 22400 Node.cap) (84250 + l) b := e1
    exact e2.trans (prjc_one S hc1 _ _ _)
  · have e := kind1_enc (w := 30) (hs := 9) (fs := 10) (S := 379952) (lm := 232754)
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) (by norm_num) (by norm_num)
      (by norm_num) hφ hz
    rw [← wordB_m0 9 30 10 379952 232754 2 0 1 s] at e
    refine g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA1
      (Ψp := fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (a0 := 84250) (hs := 9) (by norm_num) hΦ hZ1 l b hb
    have z : kA1 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA1, mul_zero, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA1 (fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (ChainLinkG.Wc (ClassQ.kq 95) 22400 Node.cap) (84250 + l) b := by
      rw [PWordW5.prjc_wc]
      exact e1
    exact e2.trans (prjc_one S hc1 _ _ _)
  · have e := kind2_enc (w := 30) (hs := 9) (fs := 10) (S := 379952) (lm := 232754)
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) (by norm_num) (by norm_num)
      (by norm_num) hφ
    rw [← wordB_m0 9 30 10 379952 232754 2 0 2 s] at e
    refine g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA2
      (Ψp := fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (a0 := 84250) (hs := 9) hΦ l b hb
    have z : kA2 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA2, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA2 (fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (ChainLinkG.R1c (ClassQ.kq 95) 22400 Node.cap) (84250 + l) b := by
      rw [PWordW5.prjc_r1]
      exact e1
    exact e2.trans (prjc_one S hc1 _ _ _)
  · have e := kind3_enc (w := 30) (hs := 9) (fs := 10) (S := 379952) (lm := 232754)
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) (by norm_num) (by norm_num)
      (by norm_num) hφ
    rw [← wordB_m0 9 30 10 379952 232754 2 0 3 s] at e
    refine g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA3
      (Ψp := fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (a0 := 84250) (hs := 9) hΦ l b hb
    have z : kA3 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA3, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA3 (fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (ChainLinkG.Fk (ClassQ.kq 95) 22400 1400016 Node.cap 1) (84250 + l) b := by
      rw [PWordW5.prjc_fk1]
      exact e1
    exact e2.trans (prjc_one S hc1 _ _ _)
  · have e := kind4_enc (w := 30) (hs := 9) (fs := 10) (S := 379952) (lm := 232754)
      (pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250) (by norm_num) (by norm_num)
      (by norm_num) hφ hz (by norm_num)
    rw [← wordB_m0 9 30 10 379952 232754 2 0 4 s] at e
    refine g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA4 (lm := 232754)
      (Ψp := fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604 84250
        r l b : ℕ) : ℤ)) (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq CMap95.t 0) (PairTree.Pa (ClassQ.kq 95) 22400 Node.cap r) L b)
      (a0 := 84250) (hs := 9) hΦ l b hb
    have z : kA4 232754 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA4, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA4 232754 (fun r l b => ((pW (digF 10 0 (fcntQ 95 67200 1000000001) (PWordQ95.esq 0)) 252752 1392604
        84250 r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq CMap95.t 0) (ChainLinkG.Amc (ClassQ.kq 95) 22400 1400016 Node.cap) (84250 + l) b := by
      rw [PWordW5.prjc_amc S (ClassQ.chq CMap95.t 0) (ClassQ.kq 95) (by norm_num) hloM hhiM]
      exact e1
    exact e2.trans (prjc_one S hc1 _ _ _)
end CutSound.PWord95
end
end
section
noncomputable section
namespace CutSound.PWordG
open CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PWordKind
theorem split_getD {β : Type*} (d : β) : ∀ (l : List β) (i : ℕ), i < l.length →
    l = l.take i ++ l.getD i d :: l.drop (i + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: r, i + 1, h => by
    have ih := split_getD d r i (Nat.lt_of_succ_lt_succ h)
    show a :: r = a :: (r.take i ++ r.getD i d :: r.drop (i + 1))
    rw [← ih]
theorem part_of {cfg : S1DigQ.CfgT} {i hs w fs bia : ℕ} (hi : i < cfg.length)
    (h : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = hs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = bia) :
    cfg = cfg.take i ++ (hs, w, fs, (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.1, bia, S1DigQ.ent cfg i) ::
      cfg.drop (i + 1) := by
  obtain ⟨h1, h2, h3, h5⟩ := h
  subst h1 h2 h3 h5
  exact split_getD (β := ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool)) (0, 0, 0, 0, 0, []) cfg i hi
section Fine
variable {α : Type*}
structure FineCtx (hh jj vv : α → ℕ) (q R3 cap a0 lo hi n K : ℕ) (cfg : S1DigQ.CfgT) (segs : List α)
    (hl ls : List ℕ) : Prop where
  cfgOk : ∀ X ∈ cfg, SegPSem.partOk q X = true
  h2 : ∀ x ∈ segs, 2 ≤ hh x
  c64 : ∀ x ∈ segs, ∀ a < q, ∀ i < 2 ^ hh x, bcnt q R3 cap (hh x) (jj x) a i < 64
  part : ∀ x ∈ segs, ∀ (pfx sfx : S1DigQ.CfgT) (hs w fs mode bia : ℕ) (es : List (ℕ × ℕ × Bool)),
    cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx →
    (vv x >>> (Pilot.SegP.nl (hh x) * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl (hh x) * (hs * w)) =
      partW (hh x) hs w fs bia (Nat.mod (jj x - 3 * a0) 3) (bcnt q R3 cap (hh x) (jj x)) es
  hc : contig hh jj lo segs = true
  hend : endJ hh lo segs = hi
  len : segs.length ≤ 2 ^ K
  ha : 3 * a0 ≤ lo
  hS : hi ≤ 3 * a0 + 3 * n
  ehl : hl = segs.map hh
  els : ls = segs.map vv
structure FineT (hh jj vv : α → ℕ) (q R3 cap ft : ℕ) (cfg : S1DigQ.CfgT) (us : List ℕ) (segs : List α) :
    Prop where
  tsl : ∀ x ∈ segs, (vv x >>> (Pilot.SegP.nl (hh x) * cfgWQ cfg)) &&& Pilot.lowMask ((1 <<< hh x) * ft) =
    tslW (hh x) ft us (bcnt q R3 cap (hh x) (jj x))
  tOk : SegPSem.tOkQ q ft us = true
variable {hh jj vv : α → ℕ} {q R3 cap a0 lo hi n K : ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
theorem partOk_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    SegPSem.partOk q (hs, w, fs, mode, bia, es) = true :=
  C.cfgOk _ (by rw [hsp]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
theorem segOK_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx)
    {pre : ℕ} (hpre : cfgWQ pfx = pre) :
    ∀ x ∈ segs, SegOK q R3 cap a0 pre hs w fs bia es (hh x) (jj x) (vv x) := by
  intro x hx
  refine ⟨C.h2 x hx, C.c64 x hx, ?_⟩
  rw [← hpre]
  exact C.part x hx pfx sfx hs w fs mode bia es hsp
theorem c64_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64 := by
  intro J h1 h2
  exact PWordW5.win64 hh jj vv segs lo C.hc (segOK_of C hsp rfl) J h1 (by rw [C.hend]; exact h2)
theorem fine_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {pfx sfx : S1DigQ.CfgT}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)} (hsp : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx)
    {pre L : ℕ} (hpre : cfgWQ pfx = pre) (hL : 2 * hs * w = L) :
    Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre hs w lo hl ls) =
      fw w hs fs n (pW (digF fs bia (fcntQ q R3 cap) es) lo hi a0) := by
  subst hL
  rw [C.ehl, C.els]
  have H := fine_word hh jj vv (S := n) (K := K) (partOk_of C hsp) segs lo C.hc (segOK_of C hsp hpre) C.ha
    (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H.trans (fw_win _ _ _ _ _ _ _ _)
theorem segT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) :
    ∀ x ∈ segs, PWordT.SegTOK q R3 cap (cfgWQ cfg) ft us (hh x) (jj x) (vv x) :=
  fun x hx => ⟨C.c64 x hx, T.tsl x hx⟩
theorem fineT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) {lw : ℕ} (hlw : cfgWQ cfg = lw) :
    Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls) =
      packed ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  subst hlw
  rw [C.ehl, C.els]
  have H := PWordT.fineT_word hh jj vv (a0 := a0) (N := 3 * n) (K := K) segs lo C.hc (segT_of C T) C.ha
    (by rw [C.hend]; exact C.hS) C.len
  rw [C.hend] at H
  exact H
theorem fitT_of (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) {ft : ℕ} {us : List ℕ}
    (T : FineT hh jj vv q R3 cap ft cfg us segs) :
    Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0) := by
  have hT := SegPSem.tOk_dec T.tOk
  intro p _
  unfold PArr.winF
  split_ifs with hw
  · exact PWordT.winT_fit hh jj vv hT.2.1 hT.2.2 segs lo C.hc (segT_of C T) _ hw.1 (by rw [C.hend]; exact hw.2)
  · exact Nat.two_pow_pos _
end Fine
structure TabCtx (q : ℕ) (t : Pilot.NodesL.Tab) (pm : List (List ℕ)) (ck : List (List (ℕ × ℕ × ℤ)))
    (cfg : S1DigQ.CfgT) : Prop where
  res : ClassQ.resB t q = true
  tabk : S1DigQ.tabB t q ck = true
  cfgk : S1DigQ.cfgB t pm ck cfg = true
  dvd : q ∣ LogShort.wheel
  odd : Nat.mod q 2 = 1
structure WinCtx (R M B a0 n lm p0 rt lo hi : ℕ) : Prop where
  R0 : 0 < R
  B1 : 1 ≤ B
  n2 : 2 ≤ n
  lmn : lm ≤ n
  p02 : p0 ≤ 2
  rt2 : rt ≤ 2
  a01 : 1 ≤ a0
  hlo : 3 * a0 + p0 = lo
  hhi : 3 * a0 + 3 * (n - 1) + rt + 1 = hi
  elo : Edge.ideal (3 * R) lo ≤ 43
  ehi : B + 1 ≤ Edge.ideal (3 * R) hi
  emx : M = Edge.ideal (3 * R) (3 * (a0 + lm) + 2)
section Win
variable {R M B a0 n lm p0 rt lo hi : ℕ}
theorem WinCtx.clo (W : WinCtx R M B a0 n lm p0 rt lo hi) : Edge.ideal (3 * R) (3 * a0) ≤ 43 := by
  have e := W.hlo
  exact le_trans (PArr.ideal_mono (by omega)) W.elo
theorem WinCtx.chi (W : WinCtx R M B a0 n lm p0 rt lo hi) : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)) := by
  have e := W.hhi
  have e2 := W.rt2
  have e3 := W.n2
  exact le_trans W.ehi (PArr.ideal_mono (by omega))
theorem WinCtx.mlo (W : WinCtx R M B a0 n lm p0 rt lo hi) : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
  le_trans (PArr.ideal_mono (by omega)) (le_of_eq W.emx.symm)
theorem WinCtx.mhi (W : WinCtx R M B a0 n lm p0 rt lo hi) : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) :=
  le_of_eq W.emx
theorem WinCtx.cov (W : WinCtx R M B a0 n lm p0 rt lo hi) : OrdQD.Cov R B a0 n :=
  S1CntQ.cov_of_edges W.R0 W.clo W.chi
end Win
theorem edges_of {R R3 B M a0 lm lo hi vhi seed : ℕ} (cov : Edge.Covers R3 1 (Edge.unit seed)) (hR3 : 3 * R = R3)
    (lo40 : lo < 2 ^ 40) (hi40 : hi < 2 ^ 40) (mx40 : 3 * (a0 + lm) + 2 < 2 ^ 40)
    (elo : Edge.edgeOk seed lo 43 = true) (ehi : Edge.edgeOk seed hi vhi = true) (hv : B + 1 ≤ vhi)
    (emx : Edge.edgeOk seed (3 * (a0 + lm) + 2) M = true) :
    Edge.ideal (3 * R) lo ≤ 43 ∧ B + 1 ≤ Edge.ideal (3 * R) hi ∧ M = Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := by
  subst hR3
  exact ⟨le_of_eq (Edge.edgeOk_sound cov lo40 elo).symm,
    le_trans hv (le_of_eq (Edge.edgeOk_sound cov hi40 ehi)), Edge.edgeOk_sound cov mx40 emx⟩
section Parts
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem zeroG (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) {R B lo hi : ℕ} (hR0 : 0 < R)
    (elo : Edge.ideal (3 * R) lo ≤ 43) (ehi : B + 1 ≤ Edge.ideal (3 * R) hi) {r : ℕ} (hr : r < 3) (b L : ℕ)
    (hL : 3 * L + r < lo ∨ hi ≤ 3 * L + r) : LinkG.prjc S c (PairTree.Pa (ClassQ.kq q) R B r) L b = 0 :=
  PWord95.prjc_zero (F := PairTree.Pa (ClassQ.kq q) R B r) (L := L) S c
    (fun x => PArr.pa_zero_win hR0 elo ehi hr hL x) b
theorem coordG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i j w fs mode : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i])
    (hX : SegPSem.partOk q (h, w, fs, mode, 1, S1DigQ.ent cfg i) = true)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F : ℕ}
    (hF : fw w h fs n (pW (digF fs 1 (fcntQ q R3 cap) (S1DigQ.ent cfg i)) lo hi a0) = F)
    (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (ChainLinkG.P0c (ClassQ.kq q) R B)
      (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
      (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 1 s0 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 1 s1 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 1 s2 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 1 s3 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 1 s4 [F]) := by
  subst hF hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := SegPSem.partOk_iff hX
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hD : ∀ b J, lo ≤ J → J < hi → digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i) b J < 2 ^ fs :=
    fun b J h1 h2 => (PWordW5.digF_lt hX (h64 J h1 h2) b).1
  have hN : ∀ b J, lo ≤ J → J < hi →
      sumF (fcntQ q (3 * R) (B + 1)) b J true (S1DigQ.ent cfg i) ≤ 2 ^ (fs - 1) :=
    fun b J h1 h2 => (PWordW5.digF_lt hX (h64 J h1 h2) b).2
  have hΦ : PWordW5.PhiOK S (ClassQ.chq t j) (ClassQ.kq q) R B h fs n p0 rt a0 lo hi
      (digF fs 1 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) := by
    intro r hr l b _
    rw [hlo, hhi]
    exact PWordW5.phi_eq
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (hN b) (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr
        (by omega) b)
      (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq q) R B 2) (a0 - 1) b = 0 :=
    fun b => zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  have hhi3 : hi ≤ 3 * a0 + 3 * n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PWordW5.rep0 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s0) hhs hw3 hfs n2 p02 rt2 hD hhi3 hΦ
  · exact PWordW5.rep1 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s1) hhs hw3 hfs n2 p02 rt2 a01 hD hhi3
      hΦ hZ1
  · exact PWordW5.rep2 S (ClassQ.chq t j) (ClassQ.kq q) (lm := lm) (s := s2) hhs hw3 hfs n2 p02 rt2 hD hhi3 hΦ
  · exact PWordW5.rep3 S (ClassQ.chq t j) (ClassQ.kq q) (M := M) (lm := lm) (s := s3) hhs hw3 hfs n2 p02 rt2 hD
      hhi3 hΦ
  · exact PWordW5.rep4 S (ClassQ.chq t j) (ClassQ.kq q) (s := s4) R0 hloM hhiM hhs hw3 hfs n2 lmn p02 rt2 hD
      hhi3 hΦ
theorem gG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i w fs mode : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX : SegPSem.partOk q (h, w, fs, mode, 0, S1DigQ.ent cfg i) = true)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {F : ℕ}
    (hF : fw w h fs n (pW (digF fs 0 (fcntQ q R3 cap) (S1DigQ.ent cfg i)) lo hi a0) = F) (s : Bool) :
    PWord95.GRep S w a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F]) := by
  subst hF hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  obtain ⟨hfs8, -, hw3, hhw, -, -⟩ := SegPSem.partOk_iff hX
  have hhs : 0 < h := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hhw; omega)
  have hfs : 0 < fs := by omega
  have hφ : ∀ r l b, pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b < 2 ^ fs :=
    fun r l b => PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) (lo := lo)
      (hi := hi) (fun b J h1 h2 => PWord95.digF0_lt hX (h64 J h1 h2) b) _ _
  have hz : ∀ r l b, n ≤ l → pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b = 0 :=
    fun r l b hl => winD_hi (by omega)
  have hΦ : ∀ r < 3, ∀ l b, b < h →
      ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ) - 0 =
        LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) (a0 + l) b := by
    intro r hr l b _
    rw [sub_zero]
    exact PWord95.phi0_eq
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (fun J => PWord95.sumF_neg0 _ b J _ hneg)
      (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr (by omega) b)
      (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have hZ1 : ∀ b, LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B 2) (a0 - 1) b = 0 :=
    fun b => zeroG S _ R0 elo ehi (by norm_num) b _ (Or.inl (by omega))
  have hloM : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M :=
    le_trans (PArr.ideal_mono (by omega)) (le_of_eq emx.symm)
  have hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2) := le_of_eq emx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := kind0_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 0 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA0
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA0 (fun _ _ _ => (0:ℤ)) l b = 0 := rfl
    rw [z, sub_zero] at e1
    have e2 : kA0 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (ChainLinkG.P0c (ClassQ.kq q) R B) (a0 + l) b := e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind1_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ hz
    rw [← wordB_m0 h w fs n lm p0 rt 1 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA1
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (a0 := a0) (hs := h) a01 hΦ hZ1 l b hb
    have z : kA1 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA1, mul_zero, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA1 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (ChainLinkG.Wc (ClassQ.kq q) R B) (a0 + l) b := by
      rw [PWordW5.prjc_wc]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind2_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 2 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA2
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA2 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA2, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA2 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (ChainLinkG.R1c (ClassQ.kq q) R B) (a0 + l) b := by
      rw [PWordW5.prjc_r1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind3_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ
    rw [← wordB_m0 h w fs n lm p0 rt 3 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA3
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA3 (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA3, add_zero]
    rw [z, sub_zero] at e1
    have e2 : kA3 (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (a0 + l) b := by
      rw [PWordW5.prjc_fk1]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
  · have e := kind4_enc (w := w) (hs := h) (fs := fs) (S := n) (lm := lm)
      (pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0) hhs hw3 hfs hφ hz lmn
    rw [← wordB_m0 h w fs n lm p0 rt 4 s] at e
    refine PWord95.g_of e (fun l b hb => ?_)
    have e1 := PWordW5.lane_kA4 (lm := lm)
      (Ψp := fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ))
      (Ψb := fun _ _ _ => (0:ℤ))
      (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b)
      (a0 := a0) (hs := h) hΦ l b hb
    have z : kA4 lm (fun _ _ _ => (0:ℤ)) l b = 0 := by simp only [kA4, add_zero, ite_self]
    rw [z, sub_zero] at e1
    have e2 : kA4 lm (fun r l b => ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0
        r l b : ℕ) : ℤ)) l b =
        LinkG.prjc S (ClassQ.chq t 0) (ChainLinkG.Amc (ClassQ.kq q) R M B) (a0 + l) b := by
      rw [PWordW5.prjc_amc S (ClassQ.chq t 0) (ClassQ.kq q) R0 hloM hhiM]
      exact e1
    exact e2.trans (PWord95.prjc_one S hc1 _ _ _)
theorem tinsG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {ft TW : ℕ}
    (hTW : 3 * ft = TW) (hft : 0 < ft) (fit : Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0))
    {FT : ℕ} (hFT : FT = packed ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0)) :
    S1I.TIns h TW (DomQ.gQ S a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B))
      (Pilot.Words9.kind ft n lm 0 FT) (Pilot.Words9.kind ft n lm 1 FT) (Pilot.Words9.kind ft n lm 2 FT)
      (Pilot.Words9.kind ft n lm 3 FT) (Pilot.Words9.kind ft n lm 4 FT) := by
  have cov := WC.cov
  have hloM := WC.mlo
  have hhiM := WC.mhi
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  refine PWordT.tins_gQ S (PArr.TPa (ClassQ.kq q) R B) hTW hft hFT fit lmn a01 ?_
    (fun r i hi => PArr.tpa_out cov r hi) (PArr.tot_p0 (ClassQ.kq q) R B) (PArr.tot_wc (ClassQ.kq q) R B)
    (PArr.tot_r1 (ClassQ.kq q) R B) (PArr.tot_fk1 (ClassQ.kq q) R M B) (PArr.tot_amc (ClassQ.kq q) R0 hloM hhiM)
  intro r hr l _
  exact (PArr.tpa_win (R := R) (B := B) (lo := lo) (hi := hi) (a0 := a0) hR hp hq hq2 R0 B1 hR3 hcap
    (by omega) elo ehi hr l).symm
theorem tpaG {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {ft : ℕ}
    (fit : Fits ft (3 * n) (PArr.winF (PArr.dT q R3 cap us) lo hi a0)) {r : ℕ} (hr : r < 3) (i : ℕ) :
    PArr.TPa (ClassQ.kq q) R B r i < 2 ^ ft := by
  have cov := WC.cov
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  by_cases hout : i < a0 ∨ a0 + n ≤ i
  · rw [PArr.tpa_out (κ := ClassQ.kq q) cov r hout]
    exact Nat.two_pow_pos _
  · obtain ⟨l, rfl⟩ : ∃ l, i = a0 + l := ⟨i - a0, by omega⟩
    rw [PArr.tpa_win (R := R) (B := B) (lo := lo) (hi := hi) (a0 := a0) hR hp hq hq2 R0 B1 hR3 hcap
      (by omega) elo ehi hr l]
    exact fit (3 * l + r) (by omega)
theorem gslG (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} {cfg : S1DigQ.CfgT} (TC : TabCtx q t pm ck cfg)
    (hS : ∀ u, S.sl u = ClassQ.slq t u) {R M B a0 n lm p0 rt lo hi R3 cap : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i hs w fs mode : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hX : SegPSem.partOk q (hs, w, fs, mode, 0, S1DigQ.ent cfg i) = true)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (h64 : ∀ J, lo ≤ J → J < hi → ∀ a < q, fcntQ q R3 cap a J < 64) {r : ℕ} (hr : r < 3) (l b : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b),
      PairTree.Pa (ClassQ.kq q) R B r x (a0 + l) < 2 ^ fs := by
  subst hR3 hcap
  obtain ⟨R0, B1, n2, lmn, p02, rt2, a01, hlo, hhi, elo, ehi, emx⟩ := WC
  have hφ : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b < 2 ^ fs :=
    PWordW5.winD_lt' (D := digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) (lo := lo) (hi := hi)
      (fun b J h1 h2 => PWord95.digF0_lt hX (h64 J h1 h2) b) _ _
  have e := PWord95.phi0_eq (fs := fs) (lo := lo) (hi := hi) (a0 := a0) (F := fcntQ q (3 * R) (B + 1))
    (es := S1DigQ.ent cfg i)
    (Ψ := fun r L b => LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) L b) (r := r) (b := b)
    (fun J => PWord95.sumF_neg0 _ b J _ hneg)
    (fun L h1 _ => PWordW5.sgn_glob S hS TC.res TC.tabk TC.cfgk hj hpm TC.dvd TC.odd R0 B1 hr (by omega) b)
    (fun L hL => zeroG S _ R0 elo ehi hr b L hL) l
  have e2 : ((pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq t 0) (PairTree.Pa (ClassQ.kq q) R B r) (a0 + l) b := e
  rw [PWord95.prjc_one S hc1] at e2
  have e3 : pW (digF fs 0 (fcntQ q (3 * R) (B + 1)) (S1DigQ.ent cfg i)) lo hi a0 r l b =
      ∑ x ∈ Finset.univ.filter (fun x : (ZMod q)ˣ => S.sl x = b), PairTree.Pa (ClassQ.kq q) R B r x (a0 + l) := by
    exact_mod_cast e2
  rw [← e3]
  exact hφ
end Parts
section Words
variable {α : Type*} {hh jj vv : α → ℕ} {cfg : S1DigQ.CfgT} {segs : List α} {hl ls : List ℕ}
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem coordW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : WinCtx R M B a0 n lm p0 rt lo hi)
    (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i j w fs pre L : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 1)
    (hpre : cfgWQ (cfg.take i) = pre) (hL : 2 * h * w = L) {F : ℕ}
    (hF : F = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre h w lo hl ls)) (s0 s1 s2 s3 s4 : Bool) :
    PWord95.CoordRep S w (ClassQ.chq t j) a0 n (ChainLinkG.P0c (ClassQ.kq q) R B)
      (ChainLinkG.Wc (ClassQ.kq q) R B) (ChainLinkG.R1c (ClassQ.kq q) R B)
      (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B) s0 s1 s2 s3 s4
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 1 s0 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 1 s1 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 1 s2 [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 1 s3 [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 1 s4 [F]) :=
  coordG S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm (partOk_of C (part_of hic hpt))
    (c64_of C (part_of hic hpt)) ((hF.trans (fine_of C (part_of hic hpt) hpre hL)).symm) s0 s1 s2 s3 s4
theorem gW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} {pm : List (List ℕ)}
    {ck : List (List (ℕ × ℕ × ℤ))} (TC : TabCtx q t pm ck cfg) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ} (WC : WinCtx R M B a0 n lm p0 rt lo hi)
    (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls) (hR3 : 3 * R = R3) (hcap : B + 1 = cap)
    {i w fs pre L : ℕ} (hj : 0 < t.J) (hpm : pm.getD 0 [] = [i])
    (hc1 : ∀ x : (ZMod q)ˣ, ClassQ.chq (q := q) t 0 x = 1)
    (hic : i < cfg.length)
    (hpt : (cfg.getD i (0, 0, 0, 0, 0, [])).1 = h ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.1 = w ∧
      (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.1 = fs ∧ (cfg.getD i (0, 0, 0, 0, 0, [])).2.2.2.2.1 = 0)
    (hneg : ∀ e ∈ S1DigQ.ent cfg i, e.2.2 = false)
    (hpre : cfgWQ (cfg.take i) = pre) (hL : 2 * h * w = L) {F : ℕ}
    (hF : F = Pilot.WordsP.catS L K (Pilot.WordsP.leavesH a0 pre h w lo hl ls)) (s : Bool) :
    PWord95.GRep S w a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B)
      (Pilot.WordsP.wordB h w fs n lm p0 rt 0 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 1 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 2 0 s [F]) (Pilot.WordsP.wordB h w fs n lm p0 rt 3 0 s [F])
      (Pilot.WordsP.wordB h w fs n lm p0 rt 4 0 s [F]) :=
  gG S TC hS WC hR3 hcap (M := M) (lm := lm) hj hpm hc1 (partOk_of C (part_of hic hpt)) hneg
    (c64_of C (part_of hic hpt)) ((hF.trans (fine_of C (part_of hic hpt) hpre hL)).symm) s
theorem tinsW (S : LinkG.Slot (ZMod q)ˣ h) {t : Pilot.NodesL.Tab} (hR : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq : q ∣ LogShort.wheel) (hq2 : Nat.mod q 2 = 1) {R M B a0 n lm p0 rt lo hi R3 cap K : ℕ}
    (WC : WinCtx R M B a0 n lm p0 rt lo hi) (C : FineCtx hh jj vv q R3 cap a0 lo hi n K cfg segs hl ls)
    {ft : ℕ} (T : FineT hh jj vv q R3 cap ft cfg us segs) (hR3 : 3 * R = R3) (hcap : B + 1 = cap) {TW lw : ℕ}
    (hTW : 3 * ft = TW) (hft : 0 < ft) (hlw : cfgWQ cfg = lw) {FT : ℕ}
    (hFT : FT = Pilot.WordsP.catS ft K (Pilot.WordsP.leavesT a0 lw ft lo hl ls)) :
    S1I.TIns h TW (DomQ.gQ S a0 n (ChainLinkG.P0c (ClassQ.kq q) R B) (ChainLinkG.Wc (ClassQ.kq q) R B)
      (ChainLinkG.R1c (ClassQ.kq q) R B) (ChainLinkG.Fk (ClassQ.kq q) R M B 1) (ChainLinkG.Amc (ClassQ.kq q) R M B))
      (Pilot.Words9.kind ft n lm 0 FT) (Pilot.Words9.kind ft n lm 1 FT) (Pilot.Words9.kind ft n lm 2 FT)
      (Pilot.Words9.kind ft n lm 3 FT) (Pilot.Words9.kind ft n lm 4 FT) :=
  tinsG S hR hp hq hq2 WC hR3 hcap hTW hft (fitT_of C T) (hFT.trans (fineT_of C T hlw))
end Words
end CutSound.PWordG
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS CutSound.SokG
def sgIR (s0 sw sr sa sm : Bool) (I : ChainR.SIn) : ChainR.SIn :=
  ⟨I.n0, I.nw, I.nr, I.na, I.nm, GaussG.zsv s0 I.p0, GaussG.zsv sw I.wv, GaussG.zsv sr I.r1, GaussG.zsv sa I.av,
    GaussG.zsv sm I.am⟩
theorem fdt_sv (t : ℤ) (h : ℕ) (s : Bool) (u : ℕ → ℕ → ℤ) : fdt t h (GaussG.zsv s u) = GaussG.zsv s (fdt t h u) := by
  funext L x
  cases s <;> simp only [fdt, fdat2, zsc, GaussG.zsv, sgv, Bool.cond_true, Bool.cond_false] <;> split_ifs <;> ring
theorem ua_sg (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    ChainR.ua h (sgIR s0 sw sr sa sm I) = GaussG.zsv s0 (GaussG.zsv sw (ChainR.ua h I)) := by
  show ucv h I.n0 I.nw (GaussG.zsv s0 I.p0) (GaussG.zsv sw I.wv) =
    GaussG.zsv s0 (GaussG.zsv sw (ucv h I.n0 I.nw I.p0 I.wv))
  rw [GaussG.ucv_sv_l, GaussG.ucv_sv_r]
theorem ub_sg (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    ChainR.ub h (sgIR s0 sw sr sa sm I) = ChainR.ub h I := by
  show ucv h I.nr (1 + I.nr) (GaussG.zsv sr I.r1) (lsh (GaussG.zsv sr I.r1)) = ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)
  rw [SokC.lsh_sv, GaussG.ucv_sv_l, GaussG.ucv_sv_r, zsv_inv]
theorem r2c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) :
    r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) = r2c t h false I := by
  funext l x
  show ChainR.sg (!(Pilot.ChainH.sx s0 sw)) (fdt t h (ChainR.ua h (sgIR s0 sw sr sa sm I)) l x)
      (fdt t h (ChainR.ub h (sgIR s0 sw sr sa sm I)) l x) =
    ChainR.sg false (fdt t h (ChainR.ua h I) l x) (fdt t h (ChainR.ub h I) l x)
  rw [ua_sg, ub_sg, fdt_sv, fdt_sv]
  cases s0 <;> cases sw <;> simp [ChainR.sg, GaussG.zsv, sgv, Pilot.ChainH.sx] <;> ring
theorem r3c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sm (r3c t h false I m) := by
  show fdt t h (ucv h m.m2 I.nm (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I)) (GaussG.zsv sm I.am)) =
    GaussG.zsv sm (fdt t h (ucv h m.m2 I.nm (r2c t h false I) I.am))
  rw [r2c_sg, GaussG.ucv_sv_r, fdt_sv]
theorem r4c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = r4c t h false I m := by
  show fdt t h (ucv h m.m4 m.m4 (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    fdt t h (ucv h m.m4 m.m4 (r2c t h false I) (r2c t h false I))
  rw [r2c_sg]
theorem r5c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sa (r5c t h false I m) := by
  show fdt t h (ucv h m.m4 (1 + I.na) (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (lsh (GaussG.zsv sa I.av))) =
    GaussG.zsv sa (fdt t h (ucv h m.m4 (1 + I.na) (r4c t h false I m) (lsh I.av)))
  rw [r4c_sg, SokC.lsh_sv, GaussG.ucv_sv_r, fdt_sv]
theorem r6c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r6c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = r6c t h false I m := by
  show fdt t h (ucv h m.m6 m.m6 (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    fdt t h (ucv h m.m6 m.m6 (r4c t h false I m) (r2c t h false I))
  rw [r4c_sg, r2c_sg]
theorem r7c_sg (t : ℤ) (h : ℕ) (s0 sw sr sa sm : Bool) (I : ChainR.SIn) (m : ChainG.Len) :
    r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m = GaussG.zsv sa (r7c t h false I m) := by
  show fdt t h (ucv h m.m7 m.m7 (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)
      (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))) =
    GaussG.zsv sa (fdt t h (ucv h m.m7 m.m7 (r5c t h false I m) (r2c t h false I)))
  rw [r5c_sg, r2c_sg, GaussG.ucv_sv_l, fdt_sv]
theorem r2c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) : r2c 1 h neg I = ChainR.r2 h neg I := by
  funext l x
  show ChainR.sg neg (fdt 1 h (ChainR.ua h I) l x) (fdt 1 h (ChainR.ub h I) l x) =
    ChainR.sg neg (fdat h (ChainR.ua h I) l x) (fdat h (ChainR.ub h I) l x)
  rw [fdt_one, fdt_one]
theorem r3c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r3c 1 h neg I m = ChainR.r3 h neg I m := by
  show fdt 1 h (ucv h m.m2 I.nm (r2c 1 h neg I) I.am) = fdat h (ucv h m.m2 I.nm (ChainR.r2 h neg I) I.am)
  rw [r2c_one, fdt_one]
theorem r4c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r4c 1 h neg I m = ChainR.r4 h neg I m := by
  show fdt 1 h (ucv h m.m4 m.m4 (r2c 1 h neg I) (r2c 1 h neg I)) =
    fdat h (ucv h m.m4 m.m4 (ChainR.r2 h neg I) (ChainR.r2 h neg I))
  rw [r2c_one, fdt_one]
theorem r5c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r5c 1 h neg I m = ChainR.r5 h neg I m := by
  show fdt 1 h (ucv h m.m4 (1 + I.na) (r4c 1 h neg I m) (lsh I.av)) =
    fdat h (ucv h m.m4 (1 + I.na) (ChainR.r4 h neg I m) (lsh I.av))
  rw [r4c_one, fdt_one]
theorem r6c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r6c 1 h neg I m = ChainR.r6 h neg I m := by
  show fdt 1 h (ucv h m.m6 m.m6 (r4c 1 h neg I m) (r2c 1 h neg I)) =
    fdat h (ucv h m.m6 m.m6 (ChainR.r4 h neg I m) (ChainR.r2 h neg I))
  rw [r4c_one, r2c_one, fdt_one]
theorem r7c_one (h : ℕ) (neg : Bool) (I : ChainR.SIn) (m : ChainG.Len) : r7c 1 h neg I m = ChainR.r7 h neg I m := by
  show fdt 1 h (ucv h m.m7 m.m7 (r5c 1 h neg I m) (r2c 1 h neg I)) =
    fdat h (ucv h m.m7 m.m7 (ChainR.r5 h neg I m) (ChainR.r2 h neg I))
  rw [r5c_one, r2c_one, fdt_one]
theorem flip_bz {h w m : ℕ} (hw : 0 < w) {E : ℕ → ℕ → ℤ} (h1 : ∀ l < m, ∀ s < h, -(2:ℤ)^(w-1) ≤ E l s)
    (h2 : ∀ l < m, ∀ s < h, E l s ≤ 2^(w-1)) :
    (cdW h w m <<< 1) - enc (2^w) h m (bz w E) = enc (2^w) h m (bz w (GaussG.zsv false E)) := by
  have e1 := bz_sub hw h1
  have e2 := bz_sub (D := GaussG.zsv false E) hw (fun l hl s hs => by
    show -(2:ℤ)^(w-1) ≤ -(E l s)
    linarith [h2 l hl s hs])
  rw [enc_sv] at e2
  have e3 : ((enc (2^w) h m (bz w E) : ℕ) : ℤ) + ((enc (2^w) h m (bz w (GaussG.zsv false E)) : ℕ) : ℤ) =
      ((cdW h w m : ℕ) : ℤ) * 2 := by
    simp only [sgv, Bool.cond_false] at e2
    linarith
  rw [Nat.shiftLeft_eq, pow_one]
  omega
theorem fixR_true {h w : ℕ} (hw : 0 < w) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hx : CSX h w m cs)
    (sAm sA : Bool) {E2 E3 E4 E5 E6 E7 : ℕ → ℕ → ℤ} (d3 : DR h w m.m3 (GaussG.zsv sAm E3))
    (d5 : DR h w m.m5 (GaussG.zsv sA E5)) (d7 : DR h w m.m7 (GaussG.zsv sA E7)) :
    Pilot.CheckP.fixR cs sAm sA [enc (2^w) h m.m2 (bz w E2), enc (2^w) h m.m3 (bz w (GaussG.zsv sAm E3)),
      enc (2^w) h m.m4 (bz w E4), enc (2^w) h m.m5 (bz w (GaussG.zsv sA E5)), enc (2^w) h m.m6 (bz w E6),
      enc (2^w) h m.m7 (bz w (GaussG.zsv sA E7))] =
    [enc (2^w) h m.m2 (bz w E2), enc (2^w) h m.m3 (bz w E3), enc (2^w) h m.m4 (bz w E4),
      enc (2^w) h m.m5 (bz w E5), enc (2^w) h m.m6 (bz w E6), enc (2^w) h m.m7 (bz w E7)] := by
  have f3 := flip_bz hw (fun l hl s hs => (d3 l hl s hs).1) (fun l hl s hs => le_of_lt (d3 l hl s hs).2)
  have f5 := flip_bz hw (fun l hl s hs => (d5 l hl s hs).1) (fun l hl s hs => le_of_lt (d5 l hl s hs).2)
  have f7 := flip_bz hw (fun l hl s hs => (d7 l hl s hs).1) (fun l hl s hs => le_of_lt (d7 l hl s hs).2)
  cases sAm <;> cases sA <;>
    simp only [Pilot.CheckP.fixR, Bool.cond_true, Bool.cond_false, hx.cd3, hx.cd5, hx.cd7, SokC.zsv_true, f3, f5, f7, zsv_inv]
theorem rc_sg_out {h w : ℕ} (hw : 0 < w) (cs : Pilot.ChainH.CS) (m : ChainG.Len) (hx : CSX h w m cs) (t : ℤ)
    (s0 sw sr sa sm : Bool) (I : ChainR.SIn)
    (S : SOKc t h w (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :
    Pilot.CheckP.fixR cs sm sa
      [enc (2^w) h m.m2 (bz w (r2c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I))),
        enc (2^w) h m.m3 (bz w (r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m4 (bz w (r4c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m5 (bz w (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m6 (bz w (r6c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m)),
        enc (2^w) h m.m7 (bz w (r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m))] =
      [enc (2^w) h m.m2 (bz w (r2c t h false I)), enc (2^w) h m.m3 (bz w (r3c t h false I m)),
        enc (2^w) h m.m4 (bz w (r4c t h false I m)), enc (2^w) h m.m5 (bz w (r5c t h false I m)),
        enc (2^w) h m.m6 (bz w (r6c t h false I m)), enc (2^w) h m.m7 (bz w (r7c t h false I m))] := by
  have d3 : DR h w m.m3 (r3c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s3 l hl s hs).2
  have d5 : DR h w m.m5 (r5c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s5 l hl s hs).2
  have d7 : DR h w m.m7 (r7c t h (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :=
    fun l hl s hs => (S.s7 l hl s hs).2
  rw [r3c_sg] at d3
  rw [r5c_sg] at d5
  rw [r7c_sg] at d7
  rw [r2c_sg, r3c_sg, r4c_sg, r5c_sg, r6c_sg, r7c_sg]
  exact fixR_true hw cs m hx sm sa d3 d5 d7
def rcLev (t : ℤ) (h : ℕ) (I : ChainR.SIn) (m : ChainG.Len) : ChainLinkCG.PLev :=
  ⟨r2c t h false I, r3c t h false I m, r4c t h false I m, r5c t h false I m, r6c t h false I m, r7c t h false I m,
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
theorem rmulT_re (h La Lb : ℕ) (t : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkT.rmulT h La Lb 1 0 0 t 0 0 ar ai br bi l s = fdt t h (ucv h La Lb ar br) l s := by
  simp only [ChainLinkT.rmulT, fdt, fdat2, zsc]
  split_ifs <;> ring
theorem rmulT_z (h La Lb : ℕ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainLinkT.rmulT h La Lb 0 0 0 0 0 0 ar ai br bi l s = 0 := by
  simp only [ChainLinkT.rmulT]
  split_ifs <;> ring
theorem rc_atchain (t : ℤ) (h : ℕ) (I : ChainR.SIn) (m : ChainG.Len) (T : SokC.CT) (e0 : T.P0re = I.p0)
    (ew : T.Wre = I.wv) (er : T.R1re = I.r1) (ea : T.Are = I.av) (em : T.Amre = I.am) :
    ChainLinkTA.ATChain h ⟨1, 0, 0, t, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ I.n0 I.nw I.nr I.na I.nm m T (rcLev t h I m) := by
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · show r2c t h false I l s = ChainLinkT.rmulT h I.n0 I.nw 1 0 0 t 0 0 T.P0re T.P0im T.Wre T.Wim l s +
      ChainLinkT.rmulT h I.nr (1 + I.nr) 1 0 0 t 0 0 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
    rw [rmulT_re, rmulT_re, e0, ew, er]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h I.n0 I.nw 0 0 0 0 0 0 T.P0re T.P0im T.Wre T.Wim l s +
      ChainLinkT.rmulT h I.nr (1 + I.nr) 0 0 0 0 0 0 T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
    rw [rmulT_z, rmulT_z, add_zero]
  · show r3c t h false I m l s =
      ChainLinkT.rmulT h m.m2 I.nm 1 0 0 t 0 0 (r2c t h false I) (fun _ _ => 0) T.Amre T.Amim l s
    rw [rmulT_re, em]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m2 I.nm 0 0 0 0 0 0 (r2c t h false I) (fun _ _ => 0) T.Amre T.Amim l s
    rw [rmulT_z]
  · show r4c t h false I m l s = ChainLinkT.rmulT h m.m4 m.m4 1 0 0 t 0 0 (r2c t h false I) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m4 m.m4 0 0 0 0 0 0 (r2c t h false I) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
  · show r5c t h false I m l s = ChainLinkT.rmulT h m.m4 (1 + I.na) 1 0 0 t 0 0 (r4c t h false I m) (fun _ _ => 0)
      (lsh T.Are) (lsh T.Aim) l s
    rw [rmulT_re, ea]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m4 (1 + I.na) 0 0 0 0 0 0 (r4c t h false I m) (fun _ _ => 0)
      (lsh T.Are) (lsh T.Aim) l s
    rw [rmulT_z]
  · show r6c t h false I m l s = ChainLinkT.rmulT h m.m6 m.m6 1 0 0 t 0 0 (r4c t h false I m) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m6 m.m6 0 0 0 0 0 0 (r4c t h false I m) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
  · show r7c t h false I m l s = ChainLinkT.rmulT h m.m7 m.m7 1 0 0 t 0 0 (r5c t h false I m) (fun _ _ => 0)
      (r2c t h false I) (fun _ _ => 0) l s
    rw [rmulT_re]
    rfl
  · show (0:ℤ) = ChainLinkT.rmulT h m.m7 m.m7 0 0 0 0 0 0 (r5c t h false I m) (fun _ _ => 0) (r2c t h false I)
      (fun _ _ => 0) l s
    rw [rmulT_z]
theorem zsc_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {u U : ℕ → ℕ → ℤ} (hu : Dom u U) : Dom (zsc t u) U := by
  intro l s
  show |t * u l s| ≤ U l s
  rw [abs_mul]
  rcases ht with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul] <;> exact hu l s
theorem levc_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h La Lb : ℕ} {a b : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (ha : Dom a (castA A)) (hb : Dom b (castA B)) :
    Dom (fdt t h (ucv h La Lb a b)) (castA (fdat h (ucv h La Lb A B))) ∧
      Dom (fgt t h (ucv h La Lb a b)) (castA (fgar h (ucv h La Lb A B))) := by
  have hu := ucv_dom (h := h) (La := La) (Lb := Lb) ha hb
  rw [← castA_ucv] at hu
  rw [castA_fdat, castA_fgar]
  exact fd2_dom hu (zsc_dom ht hu)
theorem r2c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (D : DomIn I J) :
    Dom (r2c t h neg I) (castA (ChainG.g2 h J)) ∧
      Dom (q2c t h neg I) (fun l s => castA (fgar h (ChainG.u2a h J)) l s + castA (fgar h (ChainG.u2b h J)) l s) := by
  have a := fd2_dom (h := h) (ua_dom (h := h) D) (zsc_dom ht (ua_dom (h := h) D))
  have b := fd2_dom (h := h) (ub_dom (h := h) D) (zsc_dom ht (ub_dom (h := h) D))
  rw [← castA_fdat, ← castA_fgar] at a b
  refine ⟨fun l s => ?_, fun l s => sg_dom neg (a.2 l s) (b.2 l s)⟩
  have e : castA (ChainG.g2 h J) l s =
      castA (fdat h (ChainG.u2a h J)) l s + castA (fdat h (ChainG.u2b h J)) l s := by
    simp only [castA, ChainG.g2, Nat.cast_add]
  rw [e]
  exact sg_dom neg (a.1 l s) (b.1 l s)
theorem r3c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r3c t h neg I m) (castA (ChainG.g3 h J m)) ∧
      Dom (fgt t h (u3c t h neg I m)) (castA (fgar h (ChainG.u3 h J m))) := by
  show Dom (fdt t h (ucv h m.m2 I.nm (r2c t h neg I) I.am))
      (castA (fdat h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am))) ∧
    Dom (fgt t h (ucv h m.m2 I.nm (r2c t h neg I) I.am)) (castA (fgar h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am)))
  rw [D.nm]
  exact levc_dom ht (r2c_dom ht neg D).1 D.am
theorem r4c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r4c t h neg I m) (castA (ChainG.g4 h J m)) ∧
      Dom (fgt t h (u4c t h neg I m)) (castA (fgar h (ChainG.u4 h J m))) :=
  levc_dom ht (r2c_dom ht neg D).1 (r2c_dom ht neg D).1
theorem r5c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r5c t h neg I m) (castA (ChainG.g5 h J m)) ∧
      Dom (fgt t h (u5c t h neg I m)) (castA (fgar h (ChainG.u5 h J m))) := by
  show Dom (fdt t h (ucv h m.m4 (1 + I.na) (r4c t h neg I m) (lsh I.av)))
      (castA (fdat h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av)))) ∧
    Dom (fgt t h (ucv h m.m4 (1 + I.na) (r4c t h neg I m) (lsh I.av)))
      (castA (fgar h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av))))
  rw [D.na]
  exact levc_dom ht (r4c_dom ht neg m D).1 (lshA_dom D.av)
theorem r6c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r6c t h neg I m) (castA (ChainG.g6 h J m)) ∧
      Dom (fgt t h (u6c t h neg I m)) (castA (fgar h (ChainG.u6 h J m))) :=
  levc_dom ht (r4c_dom ht neg m D).1 (r2c_dom ht neg D).1
theorem r7c_dom {t : ℤ} (ht : t = 1 ∨ t = -1) {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool)
    (m : ChainG.Len) (D : DomIn I J) :
    Dom (r7c t h neg I m) (castA (ChainG.g7 h J m)) ∧
      Dom (fgt t h (u7c t h neg I m)) (castA (fgar h (ChainG.u7 h J m))) :=
  levc_dom ht (r5c_dom ht neg m D).1 (r2c_dom ht neg D).1
theorem sokc_of_dom {h w b : ℕ} (hbw : b + 2 ≤ w) {t : ℤ} (ht : t = 1 ∨ t = -1) (neg : Bool) {I : ChainR.SIn}
    {J : ChainG.GIn} (m : ChainG.Len) (D : DomIn I J)
    (B2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2^b) (B3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2^b)
    (B4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2^b) (B5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2^b)
    (B6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2^b) (B7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2^b) :
    SOKc t h w neg I m :=
  ⟨sb_of_dom (r2c_dom ht neg D).2 (r2c_dom ht neg D).1
      (garb2_bound (U := ChainG.u2a h J) (V := ChainG.u2b h J) hbw B2) (data_bound hbw B2),
   sb_of_dom (r3c_dom ht neg m D).2 (r3c_dom ht neg m D).1 (garb_bound (U := ChainG.u3 h J m) hbw B3)
     (data_bound hbw B3),
   sb_of_dom (r4c_dom ht neg m D).2 (r4c_dom ht neg m D).1 (garb_bound (U := ChainG.u4 h J m) hbw B4)
     (data_bound hbw B4),
   sb_of_dom (r5c_dom ht neg m D).2 (r5c_dom ht neg m D).1 (garb_bound (U := ChainG.u5 h J m) hbw B5)
     (data_bound hbw B5),
   sb_of_dom (r6c_dom ht neg m D).2 (r6c_dom ht neg m D).1 (garb_bound (U := ChainG.u6 h J m) hbw B6)
     (data_bound hbw B6),
   sb_of_dom (r7c_dom ht neg m D).2 (r7c_dom ht neg m D).1 (garb_bound (U := ChainG.u7 h J m) hbw B7)
     (data_bound hbw B7)⟩
theorem dom_sv {s : Bool} {a A : ℕ → ℕ → ℤ} (h : Dom a A) : Dom (GaussG.zsv s a) A := by
  intro l t
  cases s
  · show |-(a l t)| ≤ A l t
    rw [abs_neg]
    exact h l t
  · exact h l t
theorem domIn_sg (s0 sw sr sa sm : Bool) {I : ChainR.SIn} {J : ChainG.GIn} (D : DomIn I J) :
    DomIn (sgIR s0 sw sr sa sm I) J :=
  ⟨D.n0, D.nw, D.nr, D.na, D.nm, dom_sv D.p0, dom_sv D.wv, dom_sv D.r1, dom_sv D.av, dom_sv D.am⟩
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.ChainCXS
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
  CutSound.ChainC CutSound.ChainX CutSound.ChainPXS CutSound.SokG
theorem bodyCX_eq {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → List ℕ → α) :
    Pilot.CheckP.bodyCX eis tau h w cs g re im k =
      Pilot.ChainPX.chainCX eis tau h cs w (oxOf eis tau h w g re im) (Pilot.CheckP.xsgOf eis tau g)
        (fun r => k (okOf23 eis tau h w g re im && okOfA eis tau h w g re im) r) := by
  simp only [Pilot.CheckP.bodyCX, bodyCX23_eq ht, bodyCX47_eq ht]
  try rfl
def cxWords (h w : ℕ) (m : ChainG.Len) (X : ChainLinkCG.PLev) : List ℕ :=
  [enc (2^w) h m.m2 (bz w X.r2), enc (2^w) h m.m2 (bz w X.i2), enc (2^w) h m.m3 (bz w X.r3),
   enc (2^w) h m.m3 (bz w X.i3), enc (2^w) h m.m4 (bz w X.r4), enc (2^w) h m.m4 (bz w X.i4),
   enc (2^w) h m.m5 (bz w X.r5), enc (2^w) h m.m5 (bz w X.i5), enc (2^w) h m.m6 (bz w X.r6),
   enc (2^w) h m.m6 (bz w X.i6), enc (2^w) h m.m7 (bz w X.r7), enc (2^w) h m.m7 (bz w X.i7)]
def cxWordsR (h w : ℕ) (m : ChainG.Len) (X : ChainLinkCG.PLev) : List ℕ :=
  [enc (2^w) h m.m2 (bz w X.r2), enc (2^w) h m.m3 (bz w X.r3), enc (2^w) h m.m4 (bz w X.r4),
   enc (2^w) h m.m5 (bz w X.r5), enc (2^w) h m.m6 (bz w X.r6), enc (2^w) h m.m7 (bz w X.r7)]
def cxWordsI (h w : ℕ) (m : ChainG.Len) (X : ChainLinkCG.PLev) : List ℕ :=
  [enc (2^w) h m.m2 (bz w X.i2), enc (2^w) h m.m3 (bz w X.i3), enc (2^w) h m.m4 (bz w X.i4),
   enc (2^w) h m.m5 (bz w X.i5), enc (2^w) h m.m6 (bz w X.i6), enc (2^w) h m.m7 (bz w X.i7)]
theorem bias2_cons (cs : Pilot.ChainH.CS) (a b : ℕ) (r : List ℕ) :
    Pilot.CheckP.bias2 cs (a :: b :: r) = ((a + cs.ms2) &&& cs.mh2) :: ((b + cs.ms2) &&& cs.mh2) :: r := rfl
theorem bodyCX_bias {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ) (hw : 0 < w)
    (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (I : XIn)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m (oxOf eis tau h w g re im) I)
    (S : SOKCX eis t0 t1 h w (Pilot.CheckP.xsgOf eis tau g) I m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F)) =
      cxWords h w m (cxLevT eis t0 t1 h (Pilot.CheckP.xsgOf eis tau g) I m) := by
  have hc := csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega)
  rw [cstS_spec, bodyCX_eq ht]
  obtain ⟨vr2, vi2, e1, e2, E⟩ := chainCX_spec eis tau t0 t1 ht h w hw hh
    (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) m hc
    (csRaw_okX h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) (csRaw_okY h w hw hlb m o4)
    (oxOf eis tau h w g re im) (Pilot.CheckP.xsgOf eis tau g) I
    (Pilot.CheckP.bias2 (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7)) o3 o4 o5 o6 o7 o75 W S
  refine E.trans ?_
  rw [bias2_cons, hc.mh2, hc.ms2,
    Lev2Q.cx_lev2_re hw hh S e1 (msW_mod (h := h) (w := w) hw (le_refl m.m2)),
    Lev2Q.cx_lev2_im hw hh S e2 (msW_mod (h := h) (w := w) hw (le_refl m.m2))]
  rfl
def rcWords (h w : ℕ) (m : ChainG.Len) (t : ℤ) (I : ChainR.SIn) : List ℕ :=
  [enc (2^w) h m.m2 (bz w (r2c t h false I)), enc (2^w) h m.m3 (bz w (r3c t h false I m)),
   enc (2^w) h m.m4 (bz w (r4c t h false I m)), enc (2^w) h m.m5 (bz w (r5c t h false I m)),
   enc (2^w) h m.m6 (bz w (r6c t h false I m)), enc (2^w) h m.m7 (bz w (r7c t h false I m))]
theorem bodyR_fix (tau h w : ℕ) (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (t : ℤ) (hcc : ((Pilot.CheckP.foldC tau h w : ℕ) : ℤ) = ((2:ℤ)^w)^h + t)
    (negPW s0 sw sr sa sm : Bool) (hneg : negPW = !(Pilot.ChainH.sx s0 sw)) (I : ChainR.SIn)
    (x : Pilot.Check95.WR)
    (hP0 : TR h w m.m2 x.P0 (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).n0 (sgIR s0 sw sr sa sm I).p0))
    (hWc : TR h w m.m2 (x.W * Pilot.CheckP.foldC tau h w)
      (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nw (sgIR s0 sw sr sa sm I).wv * (((2:ℤ)^w)^h + t)))
    (hR1 : TR h w m.m2 x.R1 (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nr (sgIR s0 sw sr sa sm I).r1))
    (hR1cT : TR h w m.m2 (x.R1 * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (enc ((2:ℤ)^w) h (1 + (sgIR s0 sw sr sa sm I).nr) (lsh (sgIR s0 sw sr sa sm I).r1) * (((2:ℤ)^w)^h + t)))
    (hAcT : TR h w m.m4 (x.A * (Pilot.CheckP.foldC tau h w <<< (2 * h * w)))
      (enc ((2:ℤ)^w) h (1 + (sgIR s0 sw sr sa sm I).na) (lsh (sgIR s0 sw sr sa sm I).av) * (((2:ℤ)^w)^h + t)))
    (hAmc : TR h w m.m2 (x.Am * Pilot.CheckP.foldC tau h w)
      (enc ((2:ℤ)^w) h (sgIR s0 sw sr sa sm I).nm (sgIR s0 sw sr sa sm I).am * (((2:ℤ)^w)^h + t)))
    (S : SOKc t h w (!(Pilot.ChainH.sx s0 sw)) (sgIR s0 sw sr sa sm I) m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyR tau h w cs negPW x (fun _ F => Pilot.CheckP.fixR cs sm sa F)) =
      rcWords h w m t I := by
  subst hneg
  have hc := csRaw_ok h w hw hlb m o3 o4 (by omega) (by omega) (by omega)
  rw [cstS_spec, bodyR_eq]
  refine (chainRc_spec (k := Pilot.CheckP.fixR (csRaw h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7) sm sa) h w hw hh _ m hc
    _ t hcc _ _ _ _ _ _ _ _ o3 o4 o5 o6 o7 o75 hP0 hWc hR1 hR1cT hAcT hAmc S).trans ?_
  exact rc_sg_out hw _ m (csRaw_okX h w hw hlb m o3 o4 (by omega) (by omega) (by omega)) t s0 sw sr sa sm I S
theorem achain_unique {h : ℕ} {p q : ℤ} {n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT}
    {X Y : ChainLinkCG.PLev} (C1 : ChainLinkCG.AChain h p q n0 nw nr na nm m T X)
    (C2 : ChainLinkCG.AChain h p q n0 nw nr na nm m T Y) : X = Y := by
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
theorem tw00 : TwOK false 0 1 0 := by
  unfold TwOK
  exact Or.inl ⟨rfl, rfl, rfl⟩
def cxLevG (h : ℕ) (g : Pilot.CheckP.CXSg) (n0 nw nr na nm : ℕ) (T : SokC.CT) (m : ChainG.Len) :
    ChainLinkCG.PLev :=
  cxLevT false 1 0 h (Pilot.CheckP.xsgOf false 0 g) (xinOf false 1 0 0 n0 nw nr na nm g T) m
theorem gauss_cx {h w : ℕ} (hw : 0 < w) (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (n0 nw nr na nm : ℕ) (T : SokC.CT)
    (W : XW h w m (oxOf false 0 h w g re im) (xinOf false 1 0 0 n0 nw nr na nm g T))
    (S : SOKCX false 1 0 h w (Pilot.CheckP.xsgOf false 0 g) (xinOf false 1 0 0 n0 nw nr na nm g T) m) :
    Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyCX false 0 h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F)) =
      cxWords h w m (cxLevG h g n0 nw nr na nm T m) ∧
    ChainLinkCG.AChain h (-1) 0 n0 nw nr na nm m T (cxLevG h g n0 nw nr na nm T m) :=
  ⟨bodyCX_bias tw00 h w hw hh hlb m g re im _ o3 o4 o5 o6 o7 o75 W S,
   gauss_achain_cx h (xsgt_of false 1 0 0 n0 nw nr na nm g T) m na rfl rfl⟩
theorem evenL_cx (h w : ℕ) (m : ChainG.Len) (X : ChainLinkCG.PLev) :
    Pilot.NodesPK.evenL (cxWords h w m X) = cxWordsR h w m X := rfl
theorem oddL_cx (h w : ℕ) (m : ChainG.Len) (X : ChainLinkCG.PLev) :
    Pilot.NodesPK.oddL (cxWords h w m X) = cxWordsI h w m X := rfl
theorem bodyCX_re {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ) (hw : 0 < w)
    (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (I : XIn)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m (oxOf eis tau h w g re im) I)
    (S : SOKCX eis t0 t1 h w (Pilot.CheckP.xsgOf eis tau g) I m) :
    Pilot.NodesPK.evenL (Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F))) =
      cxWordsR h w m (cxLevT eis t0 t1 h (Pilot.CheckP.xsgOf eis tau g) I m) :=
  (congrArg Pilot.NodesPK.evenL (bodyCX_bias ht h w hw hh hlb m g re im I o3 o4 o5 o6 o7 o75 W S)).trans
    (evenL_cx h w m _)
theorem bodyCX_im {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : TwOK eis tau t0 t1) (h w : ℕ) (hw : 0 < w)
    (hh : 0 < h) (hlb : 2 ≤ 2*h*w) (m : ChainG.Len) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (I : XIn)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o7 : m.m7 ≤ m.m6)
    (o75 : m.m7 ≤ m.m5) (W : XW h w m (oxOf eis tau h w g re im) I)
    (S : SOKCX eis t0 t1 h w (Pilot.CheckP.xsgOf eis tau g) I m) :
    Pilot.NodesPK.oddL (Pilot.ChainH.cstS h w m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
        (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F))) =
      cxWordsI h w m (cxLevT eis t0 t1 h (Pilot.CheckP.xsgOf eis tau g) I m) :=
  (congrArg Pilot.NodesPK.oddL (bodyCX_bias ht h w hw hh hlb m g re im I o3 o4 o5 o6 o7 o75 W S)).trans
    (oddL_cx h w m _)
end CutSound.ChainCXS
end
end
section
noncomputable section
namespace CutSound.One95
open Finset
theorem enc_sum (w h n : ℕ) (X : ℕ → ℕ → ℤ) :
    Layout.enc ((2:ℤ) ^ w) h n X =
      ∑ l ∈ range n, ∑ b ∈ range h, X l b * 2 ^ (2 * h * w * l + (h + b) * w) := by
  simp only [Layout.enc, Signed.gword, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))
  have e : ((2:ℤ) ^ w) ^ h * ((2:ℤ) ^ w) ^ b * (((2:ℤ) ^ w) ^ (2 * h)) ^ l =
      (2:ℤ) ^ (2 * h * w * l + (h + b) * w) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← e]
  ring
theorem one_of {p : Pilot.NodesPK.ParamsP} {j n h w V : ℕ} {s : Bool} {X f : ℕ → ℕ → ℤ}
    (hn1 : p.n1 = n) (hhs : p.hs = h) (hw : p.w.getD j 0 = w) (hlb : p.lb.getD j 0 = 2 * h * w)
    (hV : (V : ℤ) = ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) h n X)) (hX : ∀ l b, b < h → X l b = f l b) :
    (V : ℤ) = if s then BridgeP.vOne p j f else - BridgeP.vOne p j f := by
  have e : Layout.enc ((2:ℤ) ^ w) h n X = BridgeP.vOne p j f := by
    unfold BridgeP.vOne
    rw [hn1, hhs, hw, hlb, enc_sum]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b hb => by
      rw [hX l b (Finset.mem_range.mp hb)]))
  rw [hV, e]
  cases s
  · rw [ChainC.sgv_false, if_neg (show ¬ (false = true) by decide)]
  · rw [ChainC.sgv_true, if_pos (show true = true from rfl)]
section Plan
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
theorem compX_one (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (m : ChainG.Len) {j : ℕ} (hk : kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ (kd.getD j 0 = 2 ∧ 1 ≤ j)) (l b : ℕ) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (LanePlan.pPlan h kd n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am))
      m j 1 l b = LinkG.prjc S (ch j) A (a0 + l) b := by
  unfold LaneQ.compX
  rcases hk with h0 | h1 | ⟨h2, hj⟩
  · rw [if_pos h0]
    rfl
  · rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_neg (show ¬ (kd.getD j 0 = 2) by omega)]
    rfl
  · rw [if_neg (show ¬ (kd.getD j 0 = 0) by omega), if_pos h2]
    show LinkG.prjc S (ch (j - 1 + 1)) A (a0 + l) b = _
    rw [Nat.sub_add_cancel hj]
end Plan
section Low
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
theorem low_k {a0 : ℕ} {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ}
    (T : ChainLinkG.Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7) {n0 nw nr na nm : ℕ}
    (Wn : ChainLinkG.OWin a0 P0 W R1 A Am n0 nw nr na nm) :
    LinkG.Low F2 (a0 + a0) ∧ LinkG.Low F3 (a0 + a0 + a0) ∧ LinkG.Low F4 (a0 + a0 + (a0 + a0)) ∧
      LinkG.Low F5 (a0 + a0 + (a0 + a0) + a0) ∧ LinkG.Low F6 (a0 + a0 + (a0 + a0) + (a0 + a0)) ∧
      LinkG.Low F7 (a0 + a0 + (a0 + a0) + a0 + (a0 + a0)) := by
  obtain ⟨l2, l4, l5⟩ := ChainLinkG.tree_lows T Wn
  refine ⟨l2, fun j hj x => ?_, l4, l5, fun j hj x => ?_, fun j hj x => ?_⟩
  · rw [T.t3]
    exact LinkG.cconv_low l2 Wn.lm j hj x
  · rw [T.t6]
    exact LinkG.cconv_low l4 l2 j hj x
  · rw [T.t7]
    exact LinkG.cconv_low l5 l2 j hj x
end Low
section Cnt
variable {q : ℕ} [NeZero q]
theorem low_of {t : Pilot.NodesL.Tab} (hq : q ∣ LogShort.wheel) (hR : ClassQ.resB t q = true)
    {R M B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) {x : ℕ} (hx : x < t.nc)
    {b : ℕ} (hb : b < LaneQ.bsk a0 k) :
    Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) b = 0 := by
  have hco := ((ClassQ.resB_spec hR).2 x hx).2.1
  rw [ClassQ.cnt_kq hq _ hco]
  have Wn := OrdQD.owin_cov (κ := ClassQ.kq q) (M := M) hC
  obtain ⟨l2, l3, l4, l5, l6, l7⟩ := low_k (ChainLinkG.treeQ (ClassQ.kq q) (ClassQ.kq_mul hq) R M B) Wn
  interval_cases k
  · exact Wn.la b hb _
  · change b < 2 * a0 - 1 at hb
    exact l2 b (by omega) _
  · change b < 3 * a0 - 2 at hb
    exact l3 b (by omega) _
  · change b < 4 * a0 - 3 at hb
    exact l4 b (by omega) _
  · change b < 5 * a0 - 5 at hb
    exact l5 b (by omega) _
  · change b < 6 * a0 - 5 at hb
    exact l6 b (by omega) _
  · change b < 7 * a0 - 7 at hb
    exact l7 b (by omega) _
theorem high1_of {t : Pilot.NodesL.Tab} (hq : q ∣ LogShort.wheel) (hR : ClassQ.resB t q = true)
    {R M B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) {x : ℕ} (hx : x < t.nc) {b : ℕ} (hb : a0 + n ≤ b) :
    Refined.cnt q (Refined.idx (B := B) R M 1) (t.res.getD x 0) b = 0 := by
  have hco := ((ClassQ.resB_spec hR).2 x hx).2.1
  rw [ClassQ.cnt_kq hq _ hco]
  exact OrdQD.fa_out (κ := ClassQ.kq q) (M := M) hC (Or.inr hb) _
end Cnt
end CutSound.One95
end
end
section
noncomputable section
namespace CutSound.Bridge9
open CutSound.ChainU CutSound.ChainUW CutSound.BridgeQ9
def body9 (nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool) (p : Pilot.Check9.Params)
    (o : Pilot.Check9.O1) : Bool :=
  Nat.ble (p.B + 1) p.w &&
  (Pilot.ChainH.chainT p.TW p.B p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm fun T D =>
   Pilot.ChainU.chainZ p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm fun Z =>
   Pilot.ChainU.chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r o.aR1i o.aAr o.aAi
     o.aAmr o.aAmi fun E1 =>
   Pilot.ChainU.chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r o.bR1i o.bAr o.bAi
     o.bAmr o.bAmi fun E2 =>
   D.all (fun d => d == 0) &&
     nodes p (o.TA :: T) (o.ZA :: Z) (o.aAr :: o.aAi :: E1) (o.bAr :: o.bAi :: E2))
set_option maxHeartbeats 1000000 in
theorem sound_peeled (nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (p : Pilot.Check9.Params) (K D : ℕ) (o : Pilot.Check9.O1) (hF : S1Facts p K o) (hN : NodeSound nodes p D)
    (lit : Lit9 p K) (lc : LongCert 9 D) (hw : p.B + 1 ≤ p.w)
    (hT : S1I.tBool p.TW p.B ⟨p.t2, p.t3, p.t4, p.t5, p.t6, p.t7⟩ o.TP0 o.TW o.TR1 o.TA o.TAm = true)
    {T Z E1 E2 : List ℕ} (eT : T = o.TA :: tList p.TW p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm)
    (eZ : Z = o.ZA :: zList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm)
    (eE1 : E1 = o.aAr :: o.aAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r
      o.aR1i o.aAr o.aAi o.aAmr o.aAmi)
    (eE2 : E2 = o.bAr :: o.bAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r
      o.bR1i o.bAr o.bAi o.bAmr o.bAmi)
    (hnd : nodes p T Z E1 E2 = true) : LowCert 9 := by
  subst eT eZ eE1 eE2
  have hc := hF.cover
  have hTI := hF.tins
  have hZ := hF.uz
  have h1r := hF.u1r
  have h1i := hF.u1i
  have h2r := hF.u2r
  have h2i := hF.u2i
  rw [lit.hcap] at hc hTI hZ h1r h1i h2r h2i
  have lanes := lanes_core (M := p.M) hc lit.ha0 hTI hZ h1r h1i h2r h2i lit.tlit lit.hlt lit.o54 lit.k2 lit.kn
    lit.n2 hw hT
  exact lowCert9 lit.hR lc (hN _ _ _ _ hc lanes hnd)
set_option maxHeartbeats 1000000 in
theorem sound_body (nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (p : Pilot.Check9.Params) (K D : ℕ) (o : Pilot.Check9.O1) (hF : S1Facts p K o) (hN : NodeSound nodes p D)
    (lit : Lit9 p K) (lc : LongCert 9 D) (h : body9 nodes p o = true) : LowCert 9 := by
  unfold body9 at h
  simp only [Bool.and_eq_true, EngineLink.chainT_eq, ChainT.chainT_eval, chainZ_eval, chainE_eval] at h
  obtain ⟨hble, hD, hnd⟩ := h
  have hT : S1I.tBool p.TW p.B ⟨p.t2, p.t3, p.t4, p.t5, p.t6, p.t7⟩ o.TP0 o.TW o.TR1 o.TA o.TAm = true := by
    unfold S1I.tBool
    rw [ChainT.chainT_eval]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hD ⊢
    exact hD
  exact sound_peeled nodes p K D o hF hN lit lc (Nat.le_of_ble_eq_true hble) hT rfl rfl rfl rfl hnd
structure S1Words (p : Pilot.Check9.Params) (K : ℕ) (o : Pilot.Check9.O1) : Prop where
  tins : S1I.TIns 6 p.TW (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.TP0 o.TW o.TR1 o.TA o.TAm
  uz : S1I.UWords 6 (uenc p.w K) t3 (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm
  u1r : S1I.UWords 6 (uenc p.w K) t1r (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.aP0r o.aWr o.aR1r o.aAr o.aAmr
  u1i : S1I.UWords 6 (uenc p.w K) t1i (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.aP0i o.aWi o.aR1i o.aAi o.aAmi
  u2r : S1I.UWords 6 (uenc p.w K) t2r (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.bP0r o.bWr o.bR1r o.bAr o.bAmr
  u2i : S1I.UWords 6 (uenc p.w K) t2i (BridgeU9b.A9 p.R p.M p.cap p.a0 p.n) o.bP0i o.bWi o.bR1i o.bAi o.bAmi
structure S1Box {Rec Seg : Type} (p : Pilot.Check9.Params) (K : ℕ) (o : Pilot.Check9.O1) (nb : ℕ)
    (segs : List Rec) (run : ℕ → Rec) (ok : Rec → Bool) (sel : Rec → Seg) (spec : ℕ → Seg)
    (asm : List Seg → Pilot.Check9.O1) : Prop where
  cover : S1I.Cover p.R p.cap p.a0 p.n
  sbox : segs = (List.range nb).map run
  flags : ∀ r ∈ segs, ok r = true
  batch : ∀ i < nb, ok (run i) = true → sel (run i) = spec i
  wbox : o = asm (segs.map sel)
  concat : S1Words p K (asm ((List.range nb).map spec))
theorem S1Box.facts {Rec Seg : Type} {p : Pilot.Check9.Params} {K : ℕ} {o : Pilot.Check9.O1} {nb : ℕ}
    {segs : List Rec} {run : ℕ → Rec} {ok : Rec → Bool} {sel : Rec → Seg} {spec : ℕ → Seg}
    {asm : List Seg → Pilot.Check9.O1} (h : S1Box p K o nb segs run ok sel spec asm) : S1Facts p K o := by
  have e : segs.map sel = (List.range nb).map spec := by
    rw [h.sbox, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    have hm : run i ∈ segs := by
      rw [h.sbox]
      exact List.mem_map.mpr ⟨i, hi, rfl⟩
    exact h.batch i hi' (h.flags _ hm)
  have hw := h.concat
  rw [← e, ← h.wbox] at hw
  exact ⟨h.cover, hw.tins, hw.uz, hw.u1r, hw.u1i, hw.u2r, hw.u2i⟩
theorem o1_ext {o o' : Pilot.Check9.O1} (h1 : o.TP0 = o'.TP0) (h2 : o.TW = o'.TW) (h3 : o.TR1 = o'.TR1)
    (h4 : o.TA = o'.TA) (h5 : o.TAm = o'.TAm) (h6 : o.ZP0 = o'.ZP0) (h7 : o.ZW = o'.ZW) (h8 : o.ZR1 = o'.ZR1)
    (h9 : o.ZA = o'.ZA) (h10 : o.ZAm = o'.ZAm) (h11 : o.aP0r = o'.aP0r) (h12 : o.aP0i = o'.aP0i)
    (h13 : o.aWr = o'.aWr) (h14 : o.aWi = o'.aWi) (h15 : o.aR1r = o'.aR1r) (h16 : o.aR1i = o'.aR1i)
    (h17 : o.aAr = o'.aAr) (h18 : o.aAi = o'.aAi) (h19 : o.aAmr = o'.aAmr) (h20 : o.aAmi = o'.aAmi)
    (h21 : o.bP0r = o'.bP0r) (h22 : o.bP0i = o'.bP0i) (h23 : o.bWr = o'.bWr) (h24 : o.bWi = o'.bWi)
    (h25 : o.bR1r = o'.bR1r) (h26 : o.bR1i = o'.bR1i) (h27 : o.bAr = o'.bAr) (h28 : o.bAi = o'.bAi)
    (h29 : o.bAmr = o'.bAmr) (h30 : o.bAmi = o'.bAmi) : o = o' := by
  cases o
  cases o'
  congr
  all_goals assumption
theorem sound_box {Rec Seg : Type} (nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (p : Pilot.Check9.Params) (K D : ℕ) (o : Pilot.Check9.O1) (nb : ℕ) (segs : List Rec) (run : ℕ → Rec)
    (ok : Rec → Bool) (sel : Rec → Seg) (spec : ℕ → Seg) (asm : List Seg → Pilot.Check9.O1)
    (hB : S1Box p K o nb segs run ok sel spec asm) (hN : NodeSound nodes p D) (lit : Lit9 p K)
    (lc : LongCert 9 D) (h : body9 nodes p o = true) : LowCert 9 :=
  sound_body nodes p K D o hB.facts hN lit lc h
end CutSound.Bridge9
end
end
section
noncomputable section
namespace CutSound.Bridge9
open CutSound.ChainU CutSound.ChainUW CutSound.BridgeQ9
theorem chainT_list (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun T _ => T) =
      tList TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am := by
  rw [EngineLink.chainT_eq, ChainT.chainT_eval]
  rfl
theorem chainZ_list (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) :
    Pilot.ChainU.chainZ w m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun Z => Z) = zList w m2 m3 m4 m5 m6 m7 P0 W R1 A Am := by
  rw [chainZ_eval]
  rfl
theorem chainE_list (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) :
    Pilot.ChainU.chainE w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami (fun E => E) =
      eList w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami := by
  rw [chainE_eval]
  rfl
theorem tBool_of_cont {TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ} (f : List ℕ → List ℕ → Bool)
    (h : Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am f = true)
    (hf : ∀ T D, f T D = true → D.all (fun d => d == 0) = true) :
    S1I.tBool TW B ⟨m2, m3, m4, m5, m6, m7⟩ P0 W R1 A Am = true := by
  rw [EngineLink.chainT_eq, ChainT.chainT_eval] at h
  have hD := hf _ _ h
  unfold S1I.tBool
  rw [ChainT.chainT_eval]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hD ⊢
  exact hD
theorem pwa_cont (w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm : ℕ) (T D : List ℕ)
    (h : Pilot.ChainU.chainZ w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm
      (fun Z => D.all (fun d => d == 0) && Z.all (fun x => Nat.ble 1 x)) = true) :
    D.all (fun d => d == 0) = true := by
  rw [chainZ_eval] at h
  simp only [Bool.and_eq_true] at h
  exact h.1
def NodeSoundW (p : Pilot.Check9.Params) (o : Pilot.Check9.O1) (D : ℕ) : Prop :=
  S1I.Cover p.R Node.cap p.a0 p.n →
  LanesOK p.TW p.B p.w p.n p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 p.R p.M Node.cap p.a0
    (o.TA :: tList p.TW p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm)
    (o.ZA :: zList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm)
    (o.aAr :: o.aAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r o.aR1i o.aAr
      o.aAi o.aAmr o.aAmi)
    (o.bAr :: o.bAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r o.bR1i o.bAr
      o.bAi o.bAmr o.bAmi) →
  CellsOK p.R p.M D
theorem nodeSoundW_of {nodes : Pilot.Check9.Params → List ℕ → List ℕ → List ℕ → List ℕ → Bool}
    {p : Pilot.Check9.Params} {o : Pilot.Check9.O1} {D : ℕ} (hN : NodeSound nodes p D)
    (h : nodes p (o.TA :: tList p.TW p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm)
      (o.ZA :: zList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm)
      (o.aAr :: o.aAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r o.aR1i o.aAr
        o.aAi o.aAmr o.aAmi)
      (o.bAr :: o.bAi :: eList p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r o.bR1i o.bAr
        o.bAi o.bAmr o.bAmi) = true) :
    NodeSoundW p o D :=
  fun hc hl => hN _ _ _ _ hc hl h
structure S1BoxI {Rec Seg : Type} (p : Pilot.Check9.Params) (K : ℕ) (o : Pilot.Check9.O1) (nb : ℕ)
    (run : ℕ → Rec) (ok : ℕ → Rec → Bool) (sel : ℕ → Rec → Seg) (spec : ℕ → Seg)
    (asm : List Seg → Pilot.Check9.O1) : Prop where
  cover : S1I.Cover p.R p.cap p.a0 p.n
  flags : ∀ i < nb, ok i (run i) = true
  batch : ∀ i < nb, ok i (run i) = true → sel i (run i) = spec i
  wbox : o = asm ((List.range nb).map (fun i => sel i (run i)))
  concat : S1Words p K (asm ((List.range nb).map spec))
theorem S1BoxI.facts {Rec Seg : Type} {p : Pilot.Check9.Params} {K : ℕ} {o : Pilot.Check9.O1} {nb : ℕ}
    {run : ℕ → Rec} {ok : ℕ → Rec → Bool} {sel : ℕ → Rec → Seg} {spec : ℕ → Seg}
    {asm : List Seg → Pilot.Check9.O1} (h : S1BoxI p K o nb run ok sel spec asm) : S1Facts p K o := by
  have e : (List.range nb).map (fun i => sel i (run i)) = (List.range nb).map spec := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    exact h.batch i hi' (h.flags i hi')
  have hw := h.concat
  rw [← e, ← h.wbox] at hw
  exact ⟨h.cover, hw.tins, hw.uz, hw.u1r, hw.u1i, hw.u2r, hw.u2i⟩
set_option maxHeartbeats 1000000 in
theorem sound_split {Rec Seg : Type} (p : Pilot.Check9.Params) (K D : ℕ) (o : Pilot.Check9.O1) (nb : ℕ)
    (run : ℕ → Rec) (ok : ℕ → Rec → Bool) (sel : ℕ → Rec → Seg) (spec : ℕ → Seg)
    (asm : List Seg → Pilot.Check9.O1) (hB : S1BoxI p K o nb run ok sel spec asm) (hN : NodeSoundW p o D)
    (lit : Lit9 p K) (hw : p.B + 1 ≤ p.w) (lc : LongCert 9 D)
    (hT : S1I.tBool p.TW p.B ⟨p.t2, p.t3, p.t4, p.t5, p.t6, p.t7⟩ o.TP0 o.TW o.TR1 o.TA o.TAm = true) :
    LowCert 9 := by
  have hF := hB.facts
  have hc := hF.cover
  have hTI := hF.tins
  have hZ := hF.uz
  have h1r := hF.u1r
  have h1i := hF.u1i
  have h2r := hF.u2r
  have h2i := hF.u2i
  rw [lit.hcap] at hc hTI hZ h1r h1i h2r h2i
  have lanes := lanes_core (M := p.M) hc lit.ha0 hTI hZ h1r h1i h2r h2i lit.tlit lit.hlt lit.o54 lit.k2 lit.kn
    lit.n2 hw hT
  exact lowCert9 lit.hR lc (hN hc lanes)
end CutSound.Bridge9
end
end
section
noncomputable section
namespace CutSound.BridgeSplit
open CutSound.Node CutSound.LogShort CutSound.Refined
def LaneSplit (q R M Ng wq : ℕ) (G P Mm : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ k, 1 ≤ k → k ≤ 7 → ∀ i,
    (Ng:ℤ) * (cnt q (idx (B := Node.cap) R M k) a i : ℤ) = G a k i + (wq:ℤ) * (P a k i + Mm a k i)
def ModBudget (q R N : ℕ) (Th : ℤ) (node J : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℤ) (thL thU : ℕ → ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ n ≤ N,
    Th*((J n : ℤ)+1)*(Split.shortF (F a) (J n)).hi ≤ thU a n*3*(R:ℤ)*(R:ℤ)*(node n : ℤ) ∧
    -(thL a n*3*(R:ℤ)*(R:ℤ)*(node n : ℤ)) ≤ Th*((J n : ℤ)+1)*(Split.shortF (F a) (J n)).lo
def ModGR (q R D N fg : ℕ) (Th : ℤ) (node J : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℤ)
    (thPl thMl thPu thMu : ℕ → ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ i < N,
    Split.upSplit (q.totient : ℤ) (den q R : ℤ) (R : ℤ) Th (J (i+1) : ℤ) (node i : ℤ) (node (i+1) : ℤ)
      (Split.boxGR q R D a (node (i+1)) (J (i+1)) fg (G a)).hi (thPu a (i+1) + thMu a (i+1)) = true ∧
    Split.loSplit (q.totient : ℤ) (den q R : ℤ) (R : ℤ) Th (J (i+1) : ℤ) (J i : ℤ) (node i : ℤ)
      (node (i+1) : ℤ) (Split.boxGR q R D a (node i) (J i) fg (G a)).lo (thPl a i + thMl a i) = true
theorem lowCert_of_split {q R M D N Ng wq fg : ℕ} {Th : ℤ} (node J : ℕ → ℕ) (G P Mm : ℕ → ℕ → ℕ → ℤ)
    (thPl thMl thPu thMu : ℕ → ℕ → ℤ) (hq : q ∈ L25) (hR : 0 < R) (lc : LongCert q D)
    (nd : BridgeCells.Nodes R N node J) (hw : Ng = 4 * wq) (hfg : fac q = Ng * fg) (hTh : 0 < Th)
    (hs : LaneSplit q R M Ng wq G P Mm) (mP : ModBudget q R N Th node J P thPl thPu)
    (mM : ModBudget q R N Th node J Mm thMl thMu) (m1 : ModGR q R D N fg Th node J G thPl thMl thPu thMu) :
    LowCert q := by
  refine ⟨node, N, nd.x0, nd.xN, fun a ha hc i hi => ?_⟩
  have wl := Cells.node_window hR (nd.edge i (by omega)) (nd.big i (by omega))
  have wu := Cells.node_window hR (nd.edge (i + 1) (by omega)) (nd.big (i + 1) (by omega))
  exact Split.cell_split (M := M) hq hR ha hc lc (nd.four i hi) (nd.mono i hi) (nd.top i hi)
    wl.1 wl.2 wu.1 wu.2 hw hfg hTh (hs a ha hc) (mP a ha hc (i + 1) (by omega)).1
    (mM a ha hc (i + 1) (by omega)).1 (mP a ha hc i (by omega)).2 (mM a ha hc i (by omega)).2
    (m1 a ha hc i hi).1 (m1 a ha hc i hi).2
structure LitSplit (q R Ng wq fg : ℕ) (Th : ℤ) : Prop where
  hq : q ∈ L25
  hR : 0 < R
  hw : Ng = 4 * wq
  hfg : fac q = Ng * fg
  hTh : 0 < Th
theorem sound3 {q R M D N Ng wq fg : ℕ} {Th : ℤ} (node J : ℕ → ℕ) (G P Mm : ℕ → ℕ → ℕ → ℤ)
    (thPl thMl thPu thMu : ℕ → ℕ → ℤ) (b1 b2 b3 : Bool)
    (nd : BridgeCells.Nodes R N node J) (lc : LongCert q D) (lit : LitSplit q R Ng wq fg Th)
    (hs : LaneSplit q R M Ng wq G P Mm)
    (s1 : b1 = true → ModGR q R D N fg Th node J G thPl thMl thPu thMu)
    (s2 : b2 = true → ModBudget q R N Th node J P thPl thPu)
    (s3 : b3 = true → ModBudget q R N Th node J Mm thMl thMu)
    (c1 : b1 = true) (c2 : b2 = true) (c3 : b3 = true) : LowCert q :=
  lowCert_of_split (M := M) node J G P Mm thPl thMl thPu thMu lit.hq lit.hR lc nd lit.hw lit.hfg lit.hTh hs
    (s2 c2) (s3 c3) (s1 c1)
theorem sound3x {q R M D N Ng wq fg : ℕ} {Th : ℤ} (node J : ℕ → ℕ) (G P Mm : ℕ → ℕ → ℕ → ℤ)
    (thPl thMl thPu thMu : ℕ → ℕ → ℤ) (b1 b2 b3 : Bool)
    (nd : BridgeCells.Nodes R N node J) (lc : LongCert q D) (lit : LitSplit q R Ng wq fg Th)
    (hs : b1 = true → LaneSplit q R M Ng wq G P Mm)
    (s1 : b1 = true → ModGR q R D N fg Th node J G thPl thMl thPu thMu)
    (s2 : b1 = true → b2 = true → ModBudget q R N Th node J P thPl thPu)
    (s3 : b1 = true → b3 = true → ModBudget q R N Th node J Mm thMl thMu)
    (c1 : b1 = true) (c2 : b2 = true) (c3 : b3 = true) : LowCert q :=
  sound3 (M := M) node J G P Mm thPl thMl thPu thMu b1 b2 b3 nd lc lit (hs c1) s1 (s2 c1) (s3 c1) c1 c2 c3
end CutSound.BridgeSplit
end
end
section
noncomputable section
namespace CutSound.Bridge95
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard CutSound.ChainR
theorem chainG_cps {α : Type} (h : ℕ) (cu : Pilot.ChainH.CU) (w P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α) :
    Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc k =
      k (Pilot.ChainH.chainG h cu w P0 Wc R1 R1cT AcT Amc (fun F => F)) := by
  simp only [Pilot.ChainH.chainG, ChainUW.natStrict_eq]
theorem chainR_cps {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w : ℕ) (neg : Bool) (P0 Wc R1 R1cT AcT Amc : ℕ)
    (k : List ℕ → α) :
    Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc k =
      k (Pilot.ChainH.chainR h cs w neg P0 Wc R1 R1cT AcT Amc (fun F => F)) := by
  simp only [Pilot.ChainH.chainR, ChainUW.natStrict_eq]
theorem chainC_cps {α : Type} (h : ℕ) (cs : Pilot.ChainH.CS) (w : ℕ) (o : Pilot.ChainH.GOps)
    (g : Pilot.ChainH.GSg) (k : List ℕ → α) :
    Pilot.ChainH.chainC h cs w o g k = k (Pilot.ChainH.chainC h cs w o g (fun F => F)) := by
  simp only [Pilot.ChainH.chainC, Pilot.ChainH.kara, ChainUW.natStrict_eq]
theorem chainT_cps {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) :
    Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      k (Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun T _ => T))
        (Pilot.ChainH.chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am (fun _ D => D)) := by
  simp only [Pilot.ChainH.chainT, ChainUW.natStrict_eq]
theorem cstU_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CU → α) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => cu)) := by
  simp only [Pilot.ChainH.cstU, ChainUW.natStrict_eq]
theorem cstS_cps {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : Pilot.ChainH.CS → α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 k = k (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) := by
  rw [cstS_spec, cstS_spec]
theorem lane0_eq (h w : ℕ) (f : ℕ → ℕ) :
    lane2 (2^w) h (fun _ => (0:ℕ)) f = (2^w)^h * word (2^w) h f := by
  unfold lane2
  rw [gword_zero, zero_add]
  rfl
theorem patChk_lane (h w b : ℕ) (hb : b ≤ w) (hw : 0 < w) :
    patChk h w b = (2^w)^h * word (2^w) h (fun _ => 2^w - 2^b) := by
  have h1 : 2^b ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 0 < 2^b := Nat.two_pow_pos b
  have hP : ((2:ℕ)^w)^h = 2^(h*w) := by rw [← pow_mul, Nat.mul_comm w h]
  unfold patChk
  rw [Nat.shiftLeft_eq, lowMask_eq, lowMask_eq, show 2^w - 1 - (2^b - 1) = 2^w - 2^b by omega,
    constant_eq w h _ hw, hP]
  ring
theorem patChk_lt (h w b : ℕ) (hb : b ≤ w) (hw : 0 < w) : patChk h w b < 2^(2*h*w) := by
  have h2 : 0 < 2^b := Nat.two_pow_pos b
  rw [patChk_lane h w b hb hw, ← lane0_eq]
  exact lane2_lt h w _ _ (fun _ _ => Nat.two_pow_pos w) (fun _ _ => by have := Nat.two_pow_pos w; show 2^w - 2^b < 2^w; omega)
theorem gchk_digits (w h n m b : ℕ) (hw : 0 < w) (hh : 0 < h) (hb : b ≤ w) (hnm : n ≤ m) (D : ℕ → ℕ → ℕ)
    (hD : ∀ l < n, ∀ s < h, D l s < 2^w)
    (hchk : enc (2^w) h n D &&& packed (2*h*w) m (fun _ => patChk h w b) = 0) :
    ∀ l < n, ∀ s < h, D l s < 2^b := by
  have hlb : 0 < 2*h*w := Nat.mul_pos (Nat.mul_pos (by norm_num) hh) hw
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  have hP : ((2:ℕ)^w)^h = 2^(h*w) := by rw [← pow_mul, Nat.mul_comm w h]
  have hcl := patChk_lt h w b hb hw
  have hF : Fits (2*h*w) n (fun l => (2^w)^h * word (2^w) h (D l)) := by
    intro l hl
    show (2^w)^h * word (2^w) h (D l) < 2^(2*h*w)
    rw [← lane0_eq]
    exact lane2_lt h w _ _ (fun _ _ => Nat.two_pow_pos w) (fun s hs => hD l hl s hs)
  have he : enc (2^w) h n D = packed (2*h*w) n (fun l => (2^w)^h * word (2^w) h (D l)) := by
    unfold enc
    rw [hQ]
    try rfl
  have hel : enc (2^w) h n D < 2^(2*h*w*n) := by
    rw [enc_eq_lword]
    exact lword_lt h w n _ D (fun _ _ _ _ => Nat.two_pow_pos w) hD
  have hm : Nat.mod (packed (2*h*w) m (fun _ => patChk h w b)) (2^(2*h*w*n)) =
      packed (2*h*w) n (fun _ => patChk h w b) := by
    have e := (split_word (2*h*w) n (m - n) (fun _ => patChk h w b) (fun _ _ => hcl)).1
    rw [show n + (m - n) = m by omega] at e
    exact e
  rw [Nat.land_comm, and_mod_of_lt hel, hm, he, word_and hlb _ _ (fun _ _ => hcl) hF] at hchk
  have hfit : Fits (2*h*w) n (fun i => patChk h w b &&& (2^w)^h * word (2^w) h (D i)) :=
    fun i _ => lt_of_le_of_lt Nat.and_le_left hcl
  have hz := (packed_eq_zero_iff (2*h*w) n _ hfit).mp hchk
  intro l hl
  have hl0 : patChk h w b &&& (2^w)^h * word (2^w) h (D l) = 0 := hz l hl
  rw [patChk_lane h w b hb hw, hP] at hl0
  have e1 : ∀ x : ℕ, 2^(h*w) * x = x <<< (h*w) := fun x => by rw [Nat.shiftLeft_eq, Nat.mul_comm x]
  rw [e1, e1, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq, Nat.mul_eq_zero] at hl0
  have hz2 : word (2^w) h (fun _ => 2^w - 2^b) &&& word (2^w) h (D l) = 0 := by
    rcases hl0 with h0 | h0
    · exact h0
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  rw [Nat.land_comm] at hz2
  exact (chk_const_zero_iff hw hb (D l) (fun s hs => hD l hl s hs)).mp hz2
end CutSound.Bridge95
end
end
section
namespace CutSound.CMap69
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t69
def res : ClassQ.resB t 69 = true := LinQG69.res
def mul : ClassQ.mulB t 69 11 LinQG69.kd = true := LinQG69.mul
def pm : List (List ℕ) := [[0], [3], [1], [2]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3]]
def wix : List ℕ := [1, 4, 2, 3]
def jx : List ℕ := [4, 0, 2, 3, 1]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (35, 6, 1), (36, 1, 1), (2, 3, 1), (3, 2, 1), (38, 7, 1), (39, 9, 1), (5, 5, 1), (6, 9, 1), (41, 8, 1), (42, 2, 1), (8, 10, 1), (9, 1, 1), (44, 4, 1), (45, 0, 1), (12, 6, 1), (47, 4, 1), (48, 3, 1), (14, 10, 1), (15, 7, 1), (50, 8, 1), (51, 5, 1), (17, 5, 1), (18, 8, 1), (53, 7, 1), (54, 10, 1), (20, 3, 1), (21, 4, 1), (56, 6, 1), (23, 0, 1), (24, 4, 1), (59, 1, 1), (60, 10, 1), (26, 2, 1), (27, 8, 1), (62, 9, 1), (63, 5, 1), (29, 9, 1), (30, 7, 1), (65, 2, 1), (66, 3, 1), (32, 1, 1), (33, 6, 1), (68, 0, 1)],
   [(0, 0, 1), (35, 6, -1), (36, 1, 1), (2, 3, 1), (3, 2, -1), (38, 7, -1), (39, 9, -1), (5, 5, 1), (6, 9, 1), (41, 8, 1), (42, 2, 1), (8, 10, 1), (9, 1, -1), (44, 4, 1), (45, 0, -1), (12, 6, 1), (47, 4, -1), (48, 3, -1), (14, 10, -1), (15, 7, 1), (50, 8, -1), (51, 5, -1), (17, 5, -1), (18, 8, -1), (53, 7, 1), (54, 10, -1), (20, 3, -1), (21, 4, -1), (56, 6, 1), (23, 0, -1), (24, 4, 1), (59, 1, -1), (60, 10, 1), (26, 2, 1), (27, 8, 1), (62, 9, 1), (63, 5, 1), (29, 9, -1), (30, 7, -1), (65, 2, -1), (66, 3, 1), (32, 1, 1), (33, 6, -1), (68, 0, 1)],
   [(0, 0, 1), (35, 6, -1), (36, 1, 1), (2, 3, -1), (3, 2, 1), (38, 7, -1), (39, 9, 1), (5, 5, -1), (6, 9, 1), (41, 8, -1), (42, 2, 1), (8, 10, -1), (9, 1, 1), (44, 4, -1), (45, 0, 1), (12, 6, 1), (47, 4, -1), (48, 3, 1), (14, 10, -1), (15, 7, 1), (50, 8, -1), (51, 5, 1), (17, 5, -1), (18, 8, 1), (53, 7, -1), (54, 10, 1), (20, 3, -1), (21, 4, 1), (56, 6, -1), (23, 0, -1), (24, 4, 1), (59, 1, -1), (60, 10, 1), (26, 2, -1), (27, 8, 1), (62, 9, -1), (63, 5, 1), (29, 9, -1), (30, 7, 1), (65, 2, -1), (66, 3, 1), (32, 1, -1), (33, 6, 1), (68, 0, -1)],
   [(0, 0, 1), (35, 6, 1), (36, 1, 1), (2, 3, -1), (3, 2, -1), (38, 7, 1), (39, 9, -1), (5, 5, -1), (6, 9, 1), (41, 8, -1), (42, 2, 1), (8, 10, -1), (9, 1, -1), (44, 4, -1), (45, 0, -1), (12, 6, 1), (47, 4, 1), (48, 3, -1), (14, 10, 1), (15, 7, 1), (50, 8, 1), (51, 5, -1), (17, 5, 1), (18, 8, -1), (53, 7, -1), (54, 10, -1), (20, 3, 1), (21, 4, -1), (56, 6, -1), (23, 0, 1), (24, 4, 1), (59, 1, 1), (60, 10, 1), (26, 2, -1), (27, 8, 1), (62, 9, -1), (63, 5, 1), (29, 9, 1), (30, 7, -1), (65, 2, 1), (66, 3, 1), (32, 1, -1), (33, 6, -1), (68, 0, -1)]]
theorem hJ : t.J = 4 := by decide +kernel
def tab : S1DigQ.tabB t 69 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q69.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 4, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 4, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 5, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 4) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q69.cfg hb (SegQ.bcnt 69 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 69 11 LinQG69.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 69) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 69 11 LinQG69.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG69.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap69
end
