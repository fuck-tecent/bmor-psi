import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K32
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K34
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K33
section
namespace CutSound.CMap87
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t87
def res : ClassQ.resB t 87 = true := LinQG87.res
def mul : ClassQ.mulB t 87 7 LinQG87.kd = true := LinQG87.mul
def pm : List (List ℕ) := [[0], [6], [7], [2], [4], [5], [1], [3]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5], [6], [7]]
def wix : List ℕ := [1, 7, 8, 3, 5, 6, 2, 4]
def jx : List ℕ := [8, 0, 6, 3, 7, 4, 5, 1, 2]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (44, 3, 1), (45, 6, 1), (2, 3, 1), (3, 1, 1), (47, 2, 1), (48, 6, 1), (5, 5, 1), (6, 5, 1), (50, 4, 1), (51, 5, 1), (8, 0, 1), (9, 6, 1), (53, 2, 1), (54, 1, 1), (11, 4, 1), (12, 6, 1), (56, 1, 1), (57, 0, 1), (15, 3, 1), (59, 1, 1), (60, 3, 1), (17, 4, 1), (18, 2, 1), (62, 2, 1), (63, 5, 1), (20, 0, 1), (21, 4, 1), (65, 4, 1), (66, 0, 1), (23, 5, 1), (24, 2, 1), (68, 2, 1), (69, 4, 1), (26, 3, 1), (27, 1, 1), (71, 3, 1), (29, 0, 1), (30, 1, 1), (74, 6, 1), (75, 4, 1), (32, 1, 1), (33, 2, 1), (77, 6, 1), (78, 0, 1), (35, 5, 1), (36, 4, 1), (80, 5, 1), (81, 5, 1), (38, 6, 1), (39, 2, 1), (83, 1, 1), (84, 3, 1), (41, 6, 1), (42, 3, 1), (86, 0, 1)],
   [(0, 0, 1), (44, 3, 0), (45, 6, -1), (2, 3, 1), (3, 1, 1), (47, 2, 0), (48, 6, 0), (5, 5, 0), (6, 5, -1), (50, 4, 0), (51, 5, 1), (8, 0, 0), (9, 6, 0), (53, 2, -1), (54, 1, -1), (11, 4, -1), (12, 6, 1), (56, 1, 0), (57, 0, -1), (15, 3, 0), (59, 1, 0), (60, 3, -1), (17, 4, 1), (18, 2, 0), (62, 2, 1), (63, 5, 0), (20, 0, 0), (21, 4, 0), (65, 4, 0), (66, 0, 0), (23, 5, 0), (24, 2, 1), (68, 2, 0), (69, 4, 1), (26, 3, -1), (27, 1, 0), (71, 3, 0), (29, 0, -1), (30, 1, 0), (74, 6, 1), (75, 4, -1), (32, 1, -1), (33, 2, -1), (77, 6, 0), (78, 0, 0), (35, 5, 1), (36, 4, 0), (80, 5, -1), (81, 5, 0), (38, 6, 0), (39, 2, 0), (83, 1, 1), (84, 3, 1), (41, 6, -1), (42, 3, 0), (86, 0, 1)],
   [(0, 0, 0), (44, 3, 1), (45, 6, 0), (2, 3, 0), (3, 1, 0), (47, 2, -1), (48, 6, 1), (5, 5, 1), (6, 5, 0), (50, 4, 1), (51, 5, 0), (8, 0, 1), (9, 6, -1), (53, 2, 0), (54, 1, 0), (11, 4, 0), (12, 6, 0), (56, 1, -1), (57, 0, 0), (15, 3, -1), (59, 1, 1), (60, 3, 0), (17, 4, 0), (18, 2, 1), (62, 2, 0), (63, 5, -1), (20, 0, -1), (21, 4, -1), (65, 4, -1), (66, 0, -1), (23, 5, -1), (24, 2, 0), (68, 2, 1), (69, 4, 0), (26, 3, 0), (27, 1, 1), (71, 3, -1), (29, 0, 0), (30, 1, -1), (74, 6, 0), (75, 4, 0), (32, 1, 0), (33, 2, 0), (77, 6, -1), (78, 0, 1), (35, 5, 0), (36, 4, 1), (80, 5, 0), (81, 5, 1), (38, 6, 1), (39, 2, -1), (83, 1, 0), (84, 3, 0), (41, 6, 0), (42, 3, 1), (86, 0, 0)],
   [(0, 0, 1), (44, 3, 1), (45, 6, 1), (2, 3, -1), (3, 1, 1), (47, 2, 1), (48, 6, -1), (5, 5, 1), (6, 5, 1), (50, 4, 1), (51, 5, 1), (8, 0, 1), (9, 6, -1), (53, 2, -1), (54, 1, 1), (11, 4, -1), (12, 6, 1), (56, 1, 1), (57, 0, 1), (15, 3, -1), (59, 1, 1), (60, 3, 1), (17, 4, -1), (18, 2, -1), (62, 2, -1), (63, 5, -1), (20, 0, 1), (21, 4, -1), (65, 4, 1), (66, 0, -1), (23, 5, 1), (24, 2, 1), (68, 2, 1), (69, 4, 1), (26, 3, -1), (27, 1, -1), (71, 3, 1), (29, 0, -1), (30, 1, -1), (74, 6, -1), (75, 4, 1), (32, 1, -1), (33, 2, 1), (77, 6, 1), (78, 0, -1), (35, 5, -1), (36, 4, -1), (80, 5, -1), (81, 5, -1), (38, 6, 1), (39, 2, -1), (83, 1, -1), (84, 3, 1), (41, 6, -1), (42, 3, -1), (86, 0, -1)],
   [(0, 0, 1), (44, 3, 0), (45, 6, -1), (2, 3, -1), (3, 1, 1), (47, 2, 0), (48, 6, 0), (5, 5, 0), (6, 5, -1), (50, 4, 0), (51, 5, 1), (8, 0, 0), (9, 6, 0), (53, 2, 1), (54, 1, -1), (11, 4, 1), (12, 6, 1), (56, 1, 0), (57, 0, -1), (15, 3, 0), (59, 1, 0), (60, 3, -1), (17, 4, -1), (18, 2, 0), (62, 2, -1), (63, 5, 0), (20, 0, 0), (21, 4, 0), (65, 4, 0), (66, 0, 0), (23, 5, 0), (24, 2, 1), (68, 2, 0), (69, 4, 1), (26, 3, 1), (27, 1, 0), (71, 3, 0), (29, 0, 1), (30, 1, 0), (74, 6, -1), (75, 4, -1), (32, 1, 1), (33, 2, -1), (77, 6, 0), (78, 0, 0), (35, 5, -1), (36, 4, 0), (80, 5, 1), (81, 5, 0), (38, 6, 0), (39, 2, 0), (83, 1, -1), (84, 3, 1), (41, 6, 1), (42, 3, 0), (86, 0, -1)],
   [(0, 0, 0), (44, 3, 1), (45, 6, 0), (2, 3, 0), (3, 1, 0), (47, 2, -1), (48, 6, -1), (5, 5, 1), (6, 5, 0), (50, 4, 1), (51, 5, 0), (8, 0, 1), (9, 6, 1), (53, 2, 0), (54, 1, 0), (11, 4, 0), (12, 6, 0), (56, 1, -1), (57, 0, 0), (15, 3, 1), (59, 1, 1), (60, 3, 0), (17, 4, 0), (18, 2, -1), (62, 2, 0), (63, 5, 1), (20, 0, -1), (21, 4, 1), (65, 4, -1), (66, 0, 1), (23, 5, -1), (24, 2, 0), (68, 2, 1), (69, 4, 0), (26, 3, 0), (27, 1, -1), (71, 3, -1), (29, 0, 0), (30, 1, 1), (74, 6, 0), (75, 4, 0), (32, 1, 0), (33, 2, 0), (77, 6, -1), (78, 0, -1), (35, 5, 0), (36, 4, -1), (80, 5, 0), (81, 5, -1), (38, 6, 1), (39, 2, 1), (83, 1, 0), (84, 3, 0), (41, 6, 0), (42, 3, -1), (86, 0, 0)],
   [(0, 0, 1), (44, 3, -1), (45, 6, 1), (2, 3, 1), (3, 1, 1), (47, 2, -1), (48, 6, -1), (5, 5, -1), (6, 5, 1), (50, 4, -1), (51, 5, 1), (8, 0, -1), (9, 6, -1), (53, 2, 1), (54, 1, 1), (11, 4, 1), (12, 6, 1), (56, 1, -1), (57, 0, 1), (15, 3, -1), (59, 1, -1), (60, 3, 1), (17, 4, 1), (18, 2, -1), (62, 2, 1), (63, 5, -1), (20, 0, -1), (21, 4, -1), (65, 4, -1), (66, 0, -1), (23, 5, -1), (24, 2, 1), (68, 2, -1), (69, 4, 1), (26, 3, 1), (27, 1, -1), (71, 3, -1), (29, 0, 1), (30, 1, -1), (74, 6, 1), (75, 4, 1), (32, 1, 1), (33, 2, 1), (77, 6, -1), (78, 0, -1), (35, 5, 1), (36, 4, -1), (80, 5, 1), (81, 5, -1), (38, 6, -1), (39, 2, -1), (83, 1, 1), (84, 3, 1), (41, 6, 1), (42, 3, -1), (86, 0, 1)],
   [(0, 0, 1), (44, 3, -1), (45, 6, 1), (2, 3, -1), (3, 1, 1), (47, 2, -1), (48, 6, 1), (5, 5, -1), (6, 5, 1), (50, 4, -1), (51, 5, 1), (8, 0, -1), (9, 6, 1), (53, 2, -1), (54, 1, 1), (11, 4, -1), (12, 6, 1), (56, 1, -1), (57, 0, 1), (15, 3, 1), (59, 1, -1), (60, 3, 1), (17, 4, -1), (18, 2, 1), (62, 2, -1), (63, 5, 1), (20, 0, -1), (21, 4, 1), (65, 4, -1), (66, 0, 1), (23, 5, -1), (24, 2, 1), (68, 2, -1), (69, 4, 1), (26, 3, -1), (27, 1, 1), (71, 3, -1), (29, 0, -1), (30, 1, 1), (74, 6, -1), (75, 4, 1), (32, 1, -1), (33, 2, 1), (77, 6, -1), (78, 0, 1), (35, 5, -1), (36, 4, 1), (80, 5, -1), (81, 5, 1), (38, 6, -1), (39, 2, 1), (83, 1, -1), (84, 3, 1), (41, 6, -1), (42, 3, 1), (86, 0, -1)]]
theorem hJ : t.J = 8 := by decide +kernel
def tab : S1DigQ.tabB t 87 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q87.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 8, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 8, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 9, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 8) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q87.cfg hb (SegQ.bcnt 87 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 87 7 LinQG87.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 87) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 87 7 LinQG87.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG87.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap87
end
section
noncomputable section
namespace CutSound.Glue87
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig87 : contig (fun x : Pilot.SegBox Pilot.Q87.sg => x.1) (fun x => x.2.2.2.1) 327224 S1G87.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end87 : endJ (fun x : Pilot.SegBox Pilot.Q87.sg => x.1) 327224 S1G87.segs = 1802925 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len87 : S1G87.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo87w : Edge.edgeOk Pilot.Q87.seed 327224 43 = true := by
  decide +kernel
theorem hi87w : Edge.edgeOk Pilot.Q87.seed 1802925 1000010026 = true := by
  decide +kernel
theorem mx87w : Edge.edgeOk Pilot.Q87.seed 1231223 1400008 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 29000) 327224 ≤ 43 := by
  rw [show (3:ℕ) * 29000 = 87000 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G87.cover (by norm_num) lo87w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 29000) 1802925 := by
  rw [show (3:ℕ) * 29000 = 87000 by norm_num, ← Edge.edgeOk_sound S1G87.cover (by norm_num) hi87w]
  decide
theorem e_mx : 1400008 = Edge.ideal (3 * 29000) (3 * (109074 + 301333) + 2) := by
  rw [show (3:ℕ) * 29000 = 87000 by norm_num, show 3 * (109074 + 301333) + 2 = 1231223 by norm_num]
  exact Edge.edgeOk_sound S1G87.cover (by norm_num) mx87w
theorem WC87 : PWordG.WinCtx 29000 1400008 Node.cap 109074 491901 301333 2 2 327224 1802925 where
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
theorem perm87 : ((List.range CMap87.t.nc).map
    (fun x => S1DigQ.rowI 87 (CMap87.t.res.getD x 0))).Perm Pilot.Q87.us := by
  decide +kernel
theorem FC87 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q87.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 87 87000 1000000001 109074 327224 1802925 491901 20 Pilot.Q87.cfg S1G87.segs
    (Pilot.WordsP.hsOf Pilot.Q87.rs) (Pilot.S87.l28 ++ Pilot.S87.l29) where
  cfgOk := List.all_eq_true.mp S1G87.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G87.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G87.elem hx
    exact PWordSeg.bcnt64 S1G87.cover hj ⟨hb1, hb2⟩ h3 h17 S1G87.hodd S1G87.hq3 S1G87.hqL S1G87.hcap
      (S1G87.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G87.part hx hsp
  hc := contig87
  hend := end87
  len := len87
  ha := by decide
  hS := by decide
  ehl := S1G87.hl
  els := S1G87.lval
theorem T87 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q87.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 87 87000 1000000001 27 Pilot.Q87.cfg Pilot.Q87.us S1G87.segs where
  tsl := fun x hx => S1G87.tslice hx
  tOk := S1G87.tOk
end CutSound.Glue87
end
end
section
namespace CutSound.LongQ45
open Density Rank Period
def ps : List ℕ := [2, 7, 11, 17, 29, 37]
set_option maxHeartbeats 0 in
theorem profile : Bounds 2809114 967680 16523080 17490760 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 37 1 (step 2 29 1 (step 2 17 1 (step 2 11 1 (step 2 7 1 (rank0 2))))))
theorem rbase : RankCorrect 2 2809114 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=37) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 45 LogShort.wheel (rho 45) ((46399712 : ℝ) / 200651) := by
  have t := base_of_bounds (q:=45) (by decide) (by decide) (by decide) profile
    (origins (e:=913494330) (z:=2559415) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=13) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 45 = 24 by decide] at z ⊢
  exact z
def rankq := (step 45 41 11 (step 45 37 28 (step 45 31 16 (step 45 29 14 (step 45 23 2 (step 45 19 19 (step 45 17 8 (step 45 13 7 (step 45 11 41 (step 45 7 13 (step 45 2 23 (rank0 45))))))))))))
theorem correct : RankCorrect 45 912750790581630 rankq := by
  have h0 := initial (q:=45) (by decide)
  have h1 := extend (p:=2) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=7) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 45 LogShort.wheel (rho 45) 1000000000 (endpointError 45 165026012787987120) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 45 331 := by
  refine ⟨(46399712 : ℝ) / 200651, endpointError 45 165026012787987120, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 45 = 24 by decide]
end CutSound.LongQ45
namespace CutSound.LongQ87
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3233230 829440 23848670 24678110 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3233230 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 87 LogShort.wheel (rho 87) ((1579610416 : ℝ) / 9376367) := by
  have t := base_of_bounds (q:=87) (by decide) (by decide) (by decide) profile
    (origins (e:=2961769530) (z:=2638613) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 87 = 56 by decide] at z ⊢
  exact z
def rankq := (step 87 41 17 (step 87 37 40 (step 87 31 73 (step 87 23 53 (step 87 19 55 (step 87 17 41 (step 87 13 67 (step 87 11 8 (step 87 7 25 (step 87 5 35 (step 87 2 44 (rank0 87))))))))))))
theorem correct : RankCorrect 87 304250263527210 rankq := by
  have h0 := initial (q:=87) (by decide)
  have h1 := extend (p:=2) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 87 LogShort.wheel (rho 87) 1000000000 (endpointError 87 282830375124066000) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 87 242 := by
  refine ⟨(1579610416 : ℝ) / 9376367, endpointError 87 282830375124066000, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 87 = 56 by decide]
end CutSound.LongQ87
namespace CutSound.LongQ99
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 13, 17, 41]
set_option maxHeartbeats 0 in
theorem profile : Bounds 634270 184320 3045190 3229510 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 41 1 (step 2 17 1 (step 2 13 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
theorem rbase : RankCorrect 2 634270 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 99 LogShort.wheel (rho 99) ((152242368 : ℝ) / 697697) := by
  have t := base_of_bounds (q:=99) (by decide) (by decide) (by decide) profile
    (origins (e:=428181660) (z:=358779) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 99 = 60 by decide] at z ⊢
  exact z
def rankq := (step 99 41 29 (step 99 37 91 (step 99 31 16 (step 99 29 41 (step 99 23 56 (step 99 19 73 (step 99 17 35 (step 99 13 61 (step 99 7 85 (step 99 5 20 (step 99 2 50 (rank0 99))))))))))))
theorem correct : RankCorrect 99 912750790581630 rankq := by
  have h0 := initial (q:=99) (by decide)
  have h1 := extend (p:=2) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 99 LogShort.wheel (rho 99) 1000000000 (endpointError 99 368020448911684800) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 99 312 := by
  refine ⟨(152242368 : ℝ) / 697697, endpointError 99 368020448911684800, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 99 = 60 by decide]
end CutSound.LongQ99
end
section
noncomputable section
namespace CutSound.Inst87G
def D87 : PDesc.PDesc := ⟨29000, 1400008, 109074, 491901, 301333, 2, 2, 327224, 1802925, 7, 29, 9, 27, 9, 27, 81, 25,
  1526, 649930, 540857, 431784, 322712, 213638, 104566, 649929, 540855, 431781, 322708, 213633, 104560, 378, 406⟩
theorem N87 : PDesc.NumOK D87 where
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
theorem X87 : PDesc.PCtx 87 D87 Pilot.Check95.p87 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF87 : CompG.TabFacts 87 D87.hs CMap87.t LinQG87.kd where
  res := CMap87.res
  mul := CMap87.mul
  kds := LinQG87.kds
  chk := LinQG87.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestD.orth87
  dvd := LinQG87.dvd
theorem TC87 : PWordG.TabCtx 87 CMap87.t CMap87.pm CMap87.ck Pilot.Q87.cfg where
  res := CMap87.res
  tabk := CMap87.tab
  cfgk := CMap87.cfgok
  dvd := LinQG87.dvd
  odd := by decide
theorem W87 : CompG.WordCtx 87 D87 CMap87.t LinQG87.kd CMap87.pm CMap87.ck Pilot.Q87.cfg
    (fun x : Pilot.SegBox Pilot.Q87.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 87000 1000000001 20
    S1G87.segs (Pilot.WordsP.hsOf Pilot.Q87.rs) (Pilot.S87.l28 ++ Pilot.S87.l29) where
  TF := TF87
  TC := TC87
  WC := Glue87.WC87
  C := Glue87.FC87
  hR3 := by decide
  hcap := by decide +kernel
  N := N87
theorem JF87 : CompG.JFacts D87 Pilot.Check95.p87 CMap87.t LinQG87.kd where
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
theorem htc87 : CompG.tabC Pilot.Check95.p87 = CMap87.t := by
  have h : Pilot.Check95.p87.slot = Pilot.Check95.p87.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot87 : ∀ x < Pilot.Check95.p87.t.nc, Pilot.Check95.p87.slot.getD x 0 < Pilot.Check95.p87.hs := by
  decide +kernel
theorem hJ8 : Pilot.Check95.p87.t.J = 8 := by
  decide +kernel
theorem len87 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).length = Pilot.Check95.p87.t.J := by
  have h1 : (Pilot.Check95.p87.outs o).length = 8 := rfl
  rw [h1, hJ8]
def g78 : Pilot.CheckP.CXSg := ⟨true, true, false, true, false, false, true, false, false, true, true, false, false,
  false, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true,
  true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, false, false, true, false, true, true, false, false, true, true, false, true,
  false, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true,
  true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D87.hs D87.wG D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7
      (fun cu => Pilot.CheckP.bodyGT D87.hs D87.wG D87.bG D87.TW D87.wG D87.t2 D87.t3 D87.t4 D87.t5 D87.t6 D87.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 1 [] =
    (o.getD 7 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5
      D87.m6 D87.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D87.hs D87.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD (1 + 1) [] =
    (o.getD 8 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5
      D87.m6 D87.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D87.hs D87.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 3 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7
      (fun cs => Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs true true F)) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5
      D87.m6 D87.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D87.hs D87.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5
      D87.m6 D87.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D87.hs D87.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs6 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 6 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7
      (fun cs => Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs false false F)) := rfl
theorem outs7 (o : List Pilot.Check95.WR) : (Pilot.Check95.p87.outs o).getD 7 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7
      (fun cs => Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (o.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs true true F)) := rfl
theorem eG : (Pilot.Q87.o87.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.wG D87.fsG D87.n D87.lm D87.p0 D87.rt 0 0 true [Pilot.Fw87.f0.val],
     Pilot.WordsP.wordB D87.hs D87.wG D87.fsG D87.n D87.lm D87.p0 D87.rt 1 0 true [Pilot.Fw87.f0.val],
     Pilot.WordsP.wordB D87.hs D87.wG D87.fsG D87.n D87.lm D87.p0 D87.rt 2 0 true [Pilot.Fw87.f0.val],
     Pilot.WordsP.wordB D87.hs D87.wG D87.fsG D87.n D87.lm D87.p0 D87.rt 3 0 true [Pilot.Fw87.f0.val],
     Pilot.WordsP.wordB D87.hs D87.wG D87.fsG D87.n D87.lm D87.p0 D87.rt 4 0 true [Pilot.Fw87.f0.val]⟩ := rfl
theorem eT : (Pilot.Q87.o87.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D87.ft D87.n D87.lm 0 Pilot.Fw87.fT.val,
     Pilot.Words9.kind D87.ft D87.n D87.lm 1 Pilot.Fw87.fT.val,
     Pilot.Words9.kind D87.ft D87.n D87.lm 2 Pilot.Fw87.fT.val,
     Pilot.Words9.kind D87.ft D87.n D87.lm 3 Pilot.Fw87.fT.val,
     Pilot.Words9.kind D87.ft D87.n D87.lm 4 Pilot.Fw87.fT.val⟩ := rfl
theorem e7 : (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 g78.P0r [Pilot.Fw87.f6.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 g78.Wr [Pilot.Fw87.f6.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 g78.Rr [Pilot.Fw87.f6.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 g78.Ar [Pilot.Fw87.f6.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 g78.Mr [Pilot.Fw87.f6.val]⟩ := rfl
theorem e8 : (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 g78.P0i [Pilot.Fw87.f7.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 g78.Wi [Pilot.Fw87.f7.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 g78.Ri [Pilot.Fw87.f7.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 g78.Ai [Pilot.Fw87.f7.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 g78.Mi [Pilot.Fw87.f7.val]⟩ := rfl
theorem e3 : (Pilot.Q87.o87.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 true [Pilot.Fw87.f2.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 true [Pilot.Fw87.f2.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 false [Pilot.Fw87.f2.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 true [Pilot.Fw87.f2.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 true [Pilot.Fw87.f2.val]⟩ := rfl
theorem e5 : (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 g56.P0r [Pilot.Fw87.f4.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 g56.Wr [Pilot.Fw87.f4.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 g56.Rr [Pilot.Fw87.f4.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 g56.Ar [Pilot.Fw87.f4.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 g56.Mr [Pilot.Fw87.f4.val]⟩ := rfl
theorem e6 : (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 g56.P0i [Pilot.Fw87.f5.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 g56.Wi [Pilot.Fw87.f5.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 g56.Ri [Pilot.Fw87.f5.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 g56.Ai [Pilot.Fw87.f5.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 g56.Mi [Pilot.Fw87.f5.val]⟩ := rfl
theorem e2 : (Pilot.Q87.o87.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 false [Pilot.Fw87.f1.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 false [Pilot.Fw87.f1.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 true [Pilot.Fw87.f1.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 false [Pilot.Fw87.f1.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 false [Pilot.Fw87.f1.val]⟩ := rfl
theorem e4 : (Pilot.Q87.o87.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 0 1 true [Pilot.Fw87.f3.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 1 1 true [Pilot.Fw87.f3.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 2 1 true [Pilot.Fw87.f3.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 3 1 true [Pilot.Fw87.f3.val],
     Pilot.WordsP.wordB D87.hs D87.w D87.fs D87.n D87.lm D87.p0 D87.rt 4 1 true [Pilot.Fw87.f3.val]⟩ := rfl
structure Box87 : Prop where
  hG : Pilot.ChainH.cstU 7 29 649930 540857 431784 322712 213638 104566 (fun cu =>
    Pilot.CheckP.bodyGT 7 29 25 81 29 649929 540855 431781 322708 213633 104560 cu
      (Pilot.Q87.o87.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q87.o87.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  ok78 : ChainCXS.okOf23 false 0 7 27 g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  okA78 : ChainCXS.okOfA false 0 7 27 g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  pos3 : (Pilot.Q87.o87.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok56 : ChainCXS.okOf23 false 0 7 27 g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA false 0 7 27 g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  pos2 : (Pilot.Q87.o87.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos4 : (Pilot.Q87.o87.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
theorem lit87 : S1I.TLit 81 29 ⟨649929, 540855, 431781, 322708, 213633, 104560⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link87 : ChainLink.LinkLen ⟨649930, 540857, 431784, 322712, 213638, 104566⟩ ⟨649929, 540855, 431781, 322708,
    213633, 104560⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box87) : Pilot.ChainH.cstU D87.hs D87.wG D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cu =>
    Pilot.CheckP.bodyGT D87.hs D87.wG D87.bG D87.TW D87.wG D87.t2 D87.t3 D87.t4 D87.t5 D87.t6 D87.t7 cu
      (Pilot.Q87.o87.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q87.o87.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem k78 (B : Box87) : ChainCXS.okOf23 false 0 D87.hs D87.w g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok78
theorem kA78 (B : Box87) : ChainCXS.okOfA false 0 D87.hs D87.w g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA78
theorem b78 (B : Box87) : Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D87.hs D87.w cs g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 g78
    (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩)).trans (k78 B)
theorem bA78 (B : Box87) : Pilot.CheckP.bodyCX47 false 0 D87.hs D87.w cs0 g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D87.hs D87.w cs0 g78 (Pilot.Q87.o87.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA78 B)
theorem x3 (B : Box87) : Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (Pilot.Q87.o87.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 false
    (Pilot.Q87.o87.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans B.pos3
theorem k56 (B : Box87) : ChainCXS.okOf23 false 0 D87.hs D87.w g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box87) : ChainCXS.okOfA false 0 D87.hs D87.w g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
theorem b56 (B : Box87) : Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D87.hs D87.w cs g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 g56
    (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩)).trans (k56 B)
theorem bA56 (B : Box87) : Pilot.CheckP.bodyCX47 false 0 D87.hs D87.w cs0 g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D87.hs D87.w cs0 g56 (Pilot.Q87.o87.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q87.o87.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA56 B)
theorem x2 (B : Box87) : Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (Pilot.Q87.o87.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 false
    (Pilot.Q87.o87.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem x4 (B : Box87) : Pilot.ChainH.cstS D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D87.hs D87.w cs false (Pilot.Q87.o87.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D87.hs D87.w D87.m2 D87.m3 D87.m4 D87.m5 D87.m6 D87.m7 false
    (Pilot.Q87.o87.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans B.pos4
set_option maxHeartbeats 1000000 in
theorem g87 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    0 ∧
    CompG.GInfo 87 D87 CMap87.t LinQG87.kd W87.TF :=
  CompG.g_ok (o := Pilot.Q87.o87) (us := Pilot.Q87.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw87.f0.val)
    (FT := Pilot.Fw87.fT.val) W87 X87 JF87 Glue87.T87 Glue87.perm87 (outs0 Pilot.Q87.o87) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw87.f0.property
    (by decide +kernel) Pilot.Fw87.fT.property lit87 link87 (hG B)
set_option maxHeartbeats 1000000 in
theorem p12 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    1 ∧
    CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF) (1 + 1) :=
  CompG.pair_ok (o := Pilot.Q87.o87) (j := 1) (e := 7) (e' := 8) (i := 6) (i' := 7) (pre := 1148)
    (pre' := 1337) (F := Pilot.Fw87.f6.val) (F' := Pilot.Fw87.f7.val) (g := g78) W87 X87 JF87 (g87 B).2
    (outs1 Pilot.Q87.o87) (outs2 Pilot.Q87.o87) e7 e8 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw87.f6.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw87.f7.property (b78 B) (bA78 B)
    rfl rfl
set_option maxHeartbeats 1000000 in
theorem r3 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    3 :=
  CompG.real_ok (o := Pilot.Q87.o87) (j := 3) (e := 3) (i := 2) (pre := 392) (F := Pilot.Fw87.f2.val)
    (s0 := true) (sw := true) (sr := false) (sa := true) (sm := true) W87 X87 JF87 (g87 B).2
    (outs3 Pilot.Q87.o87) e3 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw87.f2.property (x3 B) rfl
set_option maxHeartbeats 1000000 in
theorem p45 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    4 ∧
    CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF) (4 + 1) :=
  CompG.pair_ok (o := Pilot.Q87.o87) (j := 4) (e := 5) (e' := 6) (i := 4) (i' := 5) (pre := 770)
    (pre' := 959) (F := Pilot.Fw87.f4.val) (F' := Pilot.Fw87.f5.val) (g := g56) W87 X87 JF87 (g87 B).2
    (outs4 Pilot.Q87.o87) (outs5 Pilot.Q87.o87) e5 e6 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw87.f4.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw87.f5.property (b56 B) (bA56 B)
    rfl rfl
set_option maxHeartbeats 1000000 in
theorem r6 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    6 :=
  CompG.real_ok (o := Pilot.Q87.o87) (j := 6) (e := 2) (i := 1) (pre := 203) (F := Pilot.Fw87.f1.val)
    (s0 := false) (sw := false) (sr := true) (sa := false) (sm := false) W87 X87 JF87 (g87 B).2
    (outs6 Pilot.Q87.o87) e2 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw87.f1.property (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem r7 (B : Box87) : CompG.CompOK Pilot.Check95.p87 Pilot.Q87.o87 (CompG.dT 87 D87 CMap87.t LinQG87.kd W87.TF)
    7 :=
  CompG.real_ok (o := Pilot.Q87.o87) (j := 7) (e := 4) (i := 3) (pre := 581) (F := Pilot.Fw87.f3.val)
    (s0 := true) (sw := true) (sr := true) (sa := true) (sm := true) W87 X87 JF87 (g87 B).2
    (outs7 Pilot.Q87.o87) e4 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw87.f3.property (x4 B) rfl
theorem lowCert87_of (hN : BridgeP.NodeSoundP Pilot.Check95.p87 Pilot.Q87.o87 242) (B : Box87) : LowCert 87 := by
  refine CompG.lowCert_of X87 N87 W87.TF htc87 W87.WC (by decide) LongQ87.longCert hN hslot87
    (len87 Pilot.Q87.o87) ?_
  intro j hj
  rw [hJ8] at hj
  interval_cases j
  · exact (g87 B).1
  · exact (p12 B).1
  · exact (p12 B).2
  · exact (r3 B)
  · exact (p45 B).1
  · exact (p45 B).2
  · exact (r6 B)
  · exact (r7 B)
theorem lowCert87 {Kc KA : ℕ} (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t87.J,
        NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k j)
    (B : Box87) : LowCert 87 :=
  lowCert87_of (Inst87R1.nodeSound87_r C hrec) B
end CutSound.Inst87G
end
end
section
namespace CutSound.LowQ87F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P Kc KA) : LowCert 87 :=
  Inst87G.lowCert87 C (SplitRec87.hrec87 C)
    ⟨SplitB87.hG87, SplitB87.ok78, SplitB87.okA78, SplitB87.pos3, SplitB87.ok56, SplitB87.okA56, SplitB87.pos2,
     SplitB87.pos4⟩
theorem lowCert : LowCert 87 := lowCert_of Inst87N.C87
end CutSound.LowQ87F
end
section
noncomputable section
namespace CutSound.UW91
open CutSound.Word Pilot.Fw91
theorem wr1 : Pilot.Q91.wr 1 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f17.val, f18.val, f22.val, f23.val, f31.val, f40.val, f48.val, f49.val, f53.val, f54.val, f71.val]
    [f7.val, f10.val, f12.val, f21.val, f28.val, f33.val, f38.val, f43.val, f50.val, f59.val, f61.val, f64.val] := rfl
theorem sg1 : UWordF.sgnB Pilot.LinT.t91 1 [0, 17, 18, 22, 23, 31, 40, 48, 49, 53, 54, 71]
    [7, 10, 12, 21, 28, 33, 38, 43, 50, 59, 61, 64] = true := by decide +kernel
theorem rc1 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 1) 1 :=
  UWordF.repW (rcG sg1 (by decide)) wr1
    ⟨hf0, hf17, hf18, hf22, hf23, hf31, hf40, hf48, hf49, hf53, hf54, hf71, trivial⟩
    ⟨hf7, hf10, hf12, hf21, hf28, hf33, hf38, hf43, hf50, hf59, hf61, hf64, trivial⟩
theorem wr2 : Pilot.Q91.wr 2 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f9.val, f24.val, f26.val, f34.val, f35.val, f36.val, f37.val, f45.val, f47.val, f62.val, f70.val]
    [f4.val, f14.val, f15.val, f19.val, f25.val, f29.val, f42.val, f46.val, f52.val, f56.val, f57.val, f67.val] := rfl
theorem sg2 : UWordF.sgnB Pilot.LinT.t91 2 [1, 9, 24, 26, 34, 35, 36, 37, 45, 47, 62, 70]
    [4, 14, 15, 19, 25, 29, 42, 46, 52, 56, 57, 67] = true := by decide +kernel
theorem rc2 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 2) 2 :=
  UWordF.repW (rcG sg2 (by decide)) wr2
    ⟨hf1, hf9, hf24, hf26, hf34, hf35, hf36, hf37, hf45, hf47, hf62, hf70, trivial⟩
    ⟨hf4, hf14, hf15, hf19, hf25, hf29, hf42, hf46, hf52, hf56, hf57, hf67, trivial⟩
theorem wr3 : Pilot.Q91.wr 3 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f3.val, f7.val, f10.val, f12.val, f20.val, f51.val, f59.val, f61.val, f64.val, f68.val, f69.val]
    [f8.val, f13.val, f18.val, f23.val, f30.val, f31.val, f40.val, f41.val, f48.val, f53.val, f58.val, f63.val] := rfl
theorem sg3 : UWordF.sgnB Pilot.LinT.t91 3 [2, 3, 7, 10, 12, 20, 51, 59, 61, 64, 68, 69]
    [8, 13, 18, 23, 30, 31, 40, 41, 48, 53, 58, 63] = true := by decide +kernel
theorem rc3 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 3) 3 :=
  UWordF.repW (rcG sg3 (by decide)) wr3
    ⟨hf2, hf3, hf7, hf10, hf12, hf20, hf51, hf59, hf61, hf64, hf68, hf69, trivial⟩
    ⟨hf8, hf13, hf18, hf23, hf30, hf31, hf40, hf41, hf48, hf53, hf58, hf63, trivial⟩
theorem wr4 : Pilot.Q91.wr 4 = UWordF.cwr 489688 30 10 370622 227038
    [f5.val, f6.val, f14.val, f19.val, f25.val, f32.val, f39.val, f46.val, f52.val, f57.val, f65.val, f66.val]
    [f9.val, f11.val, f16.val, f24.val, f27.val, f35.val, f36.val, f44.val, f47.val, f55.val, f60.val, f62.val] := rfl
theorem sg4 : UWordF.sgnB Pilot.LinT.t91 4 [5, 6, 14, 19, 25, 32, 39, 46, 52, 57, 65, 66]
    [9, 11, 16, 24, 27, 35, 36, 44, 47, 55, 60, 62] = true := by decide +kernel
theorem rc4 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 4) 4 :=
  UWordF.repW (rcG sg4 (by decide)) wr4
    ⟨hf5, hf6, hf14, hf19, hf25, hf32, hf39, hf46, hf52, hf57, hf65, hf66, trivial⟩
    ⟨hf9, hf11, hf16, hf24, hf27, hf35, hf36, hf44, hf47, hf55, hf60, hf62, trivial⟩
theorem wr5 : Pilot.Q91.wr 5 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f12.val, f20.val, f21.val, f23.val, f28.val, f30.val, f49.val, f53.val, f58.val, f64.val, f68.val]
    [f3.val, f7.val, f13.val, f18.val, f22.val, f41.val, f43.val, f48.val, f50.val, f51.val, f59.val, f71.val] := rfl
theorem sg5 : UWordF.sgnB Pilot.LinT.t91 5 [0, 12, 20, 21, 23, 28, 30, 49, 53, 58, 64, 68]
    [3, 7, 13, 18, 22, 41, 43, 48, 50, 51, 59, 71] = true := by decide +kernel
theorem rc5 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 5) 5 :=
  UWordF.repW (rcG sg5 (by decide)) wr5
    ⟨hf0, hf12, hf20, hf21, hf23, hf28, hf30, hf49, hf53, hf58, hf64, hf68, trivial⟩
    ⟨hf3, hf7, hf13, hf18, hf22, hf41, hf43, hf48, hf50, hf51, hf59, hf71, trivial⟩
theorem wr6 : Pilot.Q91.wr 6 = UWordF.cwr 489688 30 10 370622 227038
    [f9.val, f11.val, f14.val, f15.val, f16.val, f19.val, f24.val, f32.val, f37.val, f45.val, f66.val, f67.val]
    [f4.val, f5.val, f26.val, f34.val, f39.val, f47.val, f52.val, f55.val, f56.val, f57.val, f60.val, f62.val] := rfl
theorem sg6 : UWordF.sgnB Pilot.LinT.t91 6 [9, 11, 14, 15, 16, 19, 24, 32, 37, 45, 66, 67]
    [4, 5, 26, 34, 39, 47, 52, 55, 56, 57, 60, 62] = true := by decide +kernel
theorem rc6 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 6) 6 :=
  UWordF.repW (rcG sg6 (by decide)) wr6
    ⟨hf9, hf11, hf14, hf15, hf16, hf19, hf24, hf32, hf37, hf45, hf66, hf67, trivial⟩
    ⟨hf4, hf5, hf26, hf34, hf39, hf47, hf52, hf55, hf56, hf57, hf60, hf62, trivial⟩
theorem wr7 : Pilot.Q91.wr 7 = UWordF.cwr 489688 30 10 370622 227038
    [f7.val, f8.val, f10.val, f22.val, f33.val, f40.val, f41.val, f43.val, f48.val, f51.val, f54.val, f69.val]
    [f2.val, f17.val, f20.val, f23.val, f28.val, f30.val, f31.val, f38.val, f49.val, f61.val, f63.val, f64.val] := rfl
theorem sg7 : UWordF.sgnB Pilot.LinT.t91 7 [7, 8, 10, 22, 33, 40, 41, 43, 48, 51, 54, 69]
    [2, 17, 20, 23, 28, 30, 31, 38, 49, 61, 63, 64] = true := by decide +kernel
theorem rc7 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 7) 7 :=
  UWordF.repW (rcG sg7 (by decide)) wr7
    ⟨hf7, hf8, hf10, hf22, hf33, hf40, hf41, hf43, hf48, hf51, hf54, hf69, trivial⟩
    ⟨hf2, hf17, hf20, hf23, hf28, hf30, hf31, hf38, hf49, hf61, hf63, hf64, trivial⟩
theorem wr8 : Pilot.Q91.wr 8 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f5.val, f6.val, f27.val, f29.val, f34.val, f36.val, f46.val, f52.val, f55.val, f62.val, f70.val]
    [f1.val, f9.val, f16.val, f19.val, f25.val, f35.val, f37.val, f42.val, f44.val, f65.val, f66.val, f67.val] := rfl
theorem sg8 : UWordF.sgnB Pilot.LinT.t91 8 [4, 5, 6, 27, 29, 34, 36, 46, 52, 55, 62, 70]
    [1, 9, 16, 19, 25, 35, 37, 42, 44, 65, 66, 67] = true := by decide +kernel
theorem rc8 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 8) 8 :=
  UWordF.repW (rcG sg8 (by decide)) wr8
    ⟨hf4, hf5, hf6, hf27, hf29, hf34, hf36, hf46, hf52, hf55, hf62, hf70, trivial⟩
    ⟨hf1, hf9, hf16, hf19, hf25, hf35, hf37, hf42, hf44, hf65, hf66, hf67, trivial⟩
theorem wr9 : Pilot.Q91.wr 9 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f6.val, f7.val, f8.val, f9.val, f15.val, f19.val, f21.val, f23.val, f26.val, f27.val,
     f44.val, f45.val, f48.val, f50.val, f52.val, f56.val, f62.val, f63.val, f64.val, f65.val, f69.val, f71.val]
    [f3.val, f4.val, f10.val, f11.val, f13.val, f22.val, f25.val, f28.val, f31.val, f32.val, f34.val, f35.val,
     f36.val, f37.val, f39.val, f40.val, f43.val, f46.val, f49.val, f58.val, f60.val, f61.val, f67.val, f68.val] := rfl
theorem sg9 : UWordF.sgnB Pilot.LinT.t91 9
    [0, 2, 6, 7, 8, 9, 15, 19, 21, 23, 26, 27, 44, 45, 48, 50, 52, 56, 62, 63, 64, 65, 69, 71]
    [3, 4, 10, 11, 13, 22, 25, 28, 31, 32, 34, 35, 36, 37, 39, 40, 43, 46, 49, 58, 60, 61, 67, 68] = true := by
  decide +kernel
theorem rc9 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 9) 9 :=
  UWordF.repW (rcG sg9 (by decide)) wr9
    ⟨hf0, hf2, hf6, hf7, hf8, hf9, hf15, hf19, hf21, hf23, hf26, hf27,
     hf44, hf45, hf48, hf50, hf52, hf56, hf62, hf63, hf64, hf65, hf69, hf71, trivial⟩
    ⟨hf3, hf4, hf10, hf11, hf13, hf22, hf25, hf28, hf31, hf32, hf34, hf35,
     hf36, hf37, hf39, hf40, hf43, hf46, hf49, hf58, hf60, hf61, hf67, hf68, trivial⟩
theorem wr10 : Pilot.Q91.wr 10 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f5.val, f12.val, f14.val, f16.val, f17.val, f18.val, f20.val, f24.val, f29.val, f30.val, f33.val,
     f38.val, f41.val, f42.val, f47.val, f51.val, f53.val, f54.val, f55.val, f57.val, f59.val, f66.val, f70.val]
    [f3.val, f4.val, f10.val, f11.val, f13.val, f22.val, f25.val, f28.val, f31.val, f32.val, f34.val, f35.val,
     f36.val, f37.val, f39.val, f40.val, f43.val, f46.val, f49.val, f58.val, f60.val, f61.val, f67.val, f68.val] := rfl
theorem sg10 : UWordF.sgnB Pilot.LinT.t91 10
    [1, 5, 12, 14, 16, 17, 18, 20, 24, 29, 30, 33, 38, 41, 42, 47, 51, 53, 54, 55, 57, 59, 66, 70]
    [3, 4, 10, 11, 13, 22, 25, 28, 31, 32, 34, 35, 36, 37, 39, 40, 43, 46, 49, 58, 60, 61, 67, 68] = true := by
  decide +kernel
theorem rc10 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 10) 10 :=
  UWordF.repW (rcG sg10 (by decide)) wr10
    ⟨hf1, hf5, hf12, hf14, hf16, hf17, hf18, hf20, hf24, hf29, hf30, hf33,
     hf38, hf41, hf42, hf47, hf51, hf53, hf54, hf55, hf57, hf59, hf66, hf70, trivial⟩
    ⟨hf3, hf4, hf10, hf11, hf13, hf22, hf25, hf28, hf31, hf32, hf34, hf35,
     hf36, hf37, hf39, hf40, hf43, hf46, hf49, hf58, hf60, hf61, hf67, hf68, trivial⟩
theorem wr11 : Pilot.Q91.wr 11 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f5.val, f6.val, f11.val, f16.val, f17.val, f21.val, f22.val, f27.val, f28.val, f32.val, f33.val,
     f38.val, f39.val, f43.val, f44.val, f49.val, f50.val, f54.val, f55.val, f60.val, f65.val, f66.val, f71.val]
    [f2.val, f3.val, f8.val, f9.val, f13.val, f14.val, f19.val, f20.val, f24.val, f25.val, f30.val, f35.val,
     f36.val, f41.val, f46.val, f47.val, f51.val, f52.val, f57.val, f58.val, f62.val, f63.val, f68.val, f69.val] := rfl
theorem sg11 : UWordF.sgnB Pilot.LinT.t91 11
    [0, 5, 6, 11, 16, 17, 21, 22, 27, 28, 32, 33, 38, 39, 43, 44, 49, 50, 54, 55, 60, 65, 66, 71]
    [2, 3, 8, 9, 13, 14, 19, 20, 24, 25, 30, 35, 36, 41, 46, 47, 51, 52, 57, 58, 62, 63, 68, 69] = true := by
  decide +kernel
theorem rc11 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 11) 11 :=
  UWordF.repW (rcG sg11 (by decide)) wr11
    ⟨hf0, hf5, hf6, hf11, hf16, hf17, hf21, hf22, hf27, hf28, hf32, hf33,
     hf38, hf39, hf43, hf44, hf49, hf50, hf54, hf55, hf60, hf65, hf66, hf71, trivial⟩
    ⟨hf2, hf3, hf8, hf9, hf13, hf14, hf19, hf20, hf24, hf25, hf30, hf35,
     hf36, hf41, hf46, hf47, hf51, hf52, hf57, hf58, hf62, hf63, hf68, hf69, trivial⟩
theorem wr12 : Pilot.Q91.wr 12 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f4.val, f7.val, f10.val, f12.val, f15.val, f18.val, f23.val, f26.val, f29.val, f31.val, f34.val,
     f37.val, f40.val, f42.val, f45.val, f48.val, f53.val, f56.val, f59.val, f61.val, f64.val, f67.val, f70.val]
    [f2.val, f3.val, f8.val, f9.val, f13.val, f14.val, f19.val, f20.val, f24.val, f25.val, f30.val, f35.val,
     f36.val, f41.val, f46.val, f47.val, f51.val, f52.val, f57.val, f58.val, f62.val, f63.val, f68.val, f69.val] := rfl
theorem sg12 : UWordF.sgnB Pilot.LinT.t91 12
    [1, 4, 7, 10, 12, 15, 18, 23, 26, 29, 31, 34, 37, 40, 42, 45, 48, 53, 56, 59, 61, 64, 67, 70]
    [2, 3, 8, 9, 13, 14, 19, 20, 24, 25, 30, 35, 36, 41, 46, 47, 51, 52, 57, 58, 62, 63, 68, 69] = true := by
  decide +kernel
theorem rc12 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 12) 12 :=
  UWordF.repW (rcG sg12 (by decide)) wr12
    ⟨hf1, hf4, hf7, hf10, hf12, hf15, hf18, hf23, hf26, hf29, hf31, hf34,
     hf37, hf40, hf42, hf45, hf48, hf53, hf56, hf59, hf61, hf64, hf67, hf70, trivial⟩
    ⟨hf2, hf3, hf8, hf9, hf13, hf14, hf19, hf20, hf24, hf25, hf30, hf35,
     hf36, hf41, hf46, hf47, hf51, hf52, hf57, hf58, hf62, hf63, hf68, hf69, trivial⟩
theorem wr13 : Pilot.Q91.wr 13 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f1.val, f3.val, f6.val, f12.val, f13.val, f18.val, f21.val, f25.val, f27.val, f29.val, f35.val,
     f36.val, f42.val, f44.val, f46.val, f50.val, f53.val, f58.val, f59.val, f65.val, f68.val, f70.val, f71.val]
    [f2.val, f4.val, f5.val, f8.val, f9.val, f10.val, f16.val, f17.val, f19.val, f31.val, f33.val, f34.val,
     f37.val, f38.val, f40.val, f52.val, f54.val, f55.val, f61.val, f62.val, f63.val, f66.val, f67.val, f69.val] := rfl
theorem sg13 : UWordF.sgnB Pilot.LinT.t91 13
    [0, 1, 3, 6, 12, 13, 18, 21, 25, 27, 29, 35, 36, 42, 44, 46, 50, 53, 58, 59, 65, 68, 70, 71]
    [2, 4, 5, 8, 9, 10, 16, 17, 19, 31, 33, 34, 37, 38, 40, 52, 54, 55, 61, 62, 63, 66, 67, 69] = true := by
  decide +kernel
theorem rc13 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 13) 13 :=
  UWordF.repW (rcG sg13 (by decide)) wr13
    ⟨hf0, hf1, hf3, hf6, hf12, hf13, hf18, hf21, hf25, hf27, hf29, hf35,
     hf36, hf42, hf44, hf46, hf50, hf53, hf58, hf59, hf65, hf68, hf70, hf71, trivial⟩
    ⟨hf2, hf4, hf5, hf8, hf9, hf10, hf16, hf17, hf19, hf31, hf33, hf34,
     hf37, hf38, hf40, hf52, hf54, hf55, hf61, hf62, hf63, hf66, hf67, hf69, trivial⟩
theorem wr14 : Pilot.Q91.wr 14 = UWordF.cwr 489688 30 10 370622 227038
    [f7.val, f11.val, f14.val, f15.val, f20.val, f22.val, f23.val, f24.val, f26.val, f28.val, f30.val, f32.val,
     f39.val, f41.val, f43.val, f45.val, f47.val, f48.val, f49.val, f51.val, f56.val, f57.val, f60.val, f64.val]
    [f2.val, f4.val, f5.val, f8.val, f9.val, f10.val, f16.val, f17.val, f19.val, f31.val, f33.val, f34.val,
     f37.val, f38.val, f40.val, f52.val, f54.val, f55.val, f61.val, f62.val, f63.val, f66.val, f67.val, f69.val] := rfl
theorem sg14 : UWordF.sgnB Pilot.LinT.t91 14
    [7, 11, 14, 15, 20, 22, 23, 24, 26, 28, 30, 32, 39, 41, 43, 45, 47, 48, 49, 51, 56, 57, 60, 64]
    [2, 4, 5, 8, 9, 10, 16, 17, 19, 31, 33, 34, 37, 38, 40, 52, 54, 55, 61, 62, 63, 66, 67, 69] = true := by
  decide +kernel
theorem rc14 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 14) 14 :=
  UWordF.repW (rcG sg14 (by decide)) wr14
    ⟨hf7, hf11, hf14, hf15, hf20, hf22, hf23, hf24, hf26, hf28, hf30, hf32,
     hf39, hf41, hf43, hf45, hf47, hf48, hf49, hf51, hf56, hf57, hf60, hf64, trivial⟩
    ⟨hf2, hf4, hf5, hf8, hf9, hf10, hf16, hf17, hf19, hf31, hf33, hf34,
     hf37, hf38, hf40, hf52, hf54, hf55, hf61, hf62, hf63, hf66, hf67, hf69, trivial⟩
theorem wr15 : Pilot.Q91.wr 15 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f9.val, f14.val, f17.val, f19.val, f21.val, f22.val, f24.val, f25.val, f28.val, f33.val, f35.val,
     f36.val, f38.val, f43.val, f46.val, f47.val, f49.val, f50.val, f52.val, f54.val, f57.val, f62.val, f71.val]
    [f2.val, f3.val, f5.val, f6.val, f8.val, f11.val, f13.val, f16.val, f20.val, f27.val, f30.val, f32.val,
     f39.val, f41.val, f44.val, f51.val, f55.val, f58.val, f60.val, f63.val, f65.val, f66.val, f68.val, f69.val] := rfl
theorem sg15 : UWordF.sgnB Pilot.LinT.t91 15
    [0, 9, 14, 17, 19, 21, 22, 24, 25, 28, 33, 35, 36, 38, 43, 46, 47, 49, 50, 52, 54, 57, 62, 71]
    [2, 3, 5, 6, 8, 11, 13, 16, 20, 27, 30, 32, 39, 41, 44, 51, 55, 58, 60, 63, 65, 66, 68, 69] = true := by
  decide +kernel
theorem rc15 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 15) 15 :=
  UWordF.repW (rcG sg15 (by decide)) wr15
    ⟨hf0, hf9, hf14, hf17, hf19, hf21, hf22, hf24, hf25, hf28, hf33, hf35,
     hf36, hf38, hf43, hf46, hf47, hf49, hf50, hf52, hf54, hf57, hf62, hf71, trivial⟩
    ⟨hf2, hf3, hf5, hf6, hf8, hf11, hf13, hf16, hf20, hf27, hf30, hf32,
     hf39, hf41, hf44, hf51, hf55, hf58, hf60, hf63, hf65, hf66, hf68, hf69, trivial⟩
theorem wr16 : Pilot.Q91.wr 16 = UWordF.cwr 489688 30 10 370622 227038
    [f7.val, f9.val, f10.val, f12.val, f14.val, f18.val, f19.val, f23.val, f24.val, f25.val, f31.val, f35.val,
     f36.val, f40.val, f46.val, f47.val, f48.val, f52.val, f53.val, f57.val, f59.val, f61.val, f62.val, f64.val]
    [f1.val, f2.val, f3.val, f4.val, f8.val, f13.val, f15.val, f20.val, f26.val, f29.val, f30.val, f34.val,
     f37.val, f41.val, f42.val, f45.val, f51.val, f56.val, f58.val, f63.val, f67.val, f68.val, f69.val, f70.val] := rfl
theorem sg16 : UWordF.sgnB Pilot.LinT.t91 16
    [7, 9, 10, 12, 14, 18, 19, 23, 24, 25, 31, 35, 36, 40, 46, 47, 48, 52, 53, 57, 59, 61, 62, 64]
    [1, 2, 3, 4, 8, 13, 15, 20, 26, 29, 30, 34, 37, 41, 42, 45, 51, 56, 58, 63, 67, 68, 69, 70] = true := by
  decide +kernel
theorem rc16 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 16) 16 :=
  UWordF.repW (rcG sg16 (by decide)) wr16
    ⟨hf7, hf9, hf10, hf12, hf14, hf18, hf19, hf23, hf24, hf25, hf31, hf35,
     hf36, hf40, hf46, hf47, hf48, hf52, hf53, hf57, hf59, hf61, hf62, hf64, trivial⟩
    ⟨hf1, hf2, hf3, hf4, hf8, hf13, hf15, hf20, hf26, hf29, hf30, hf34,
     hf37, hf41, hf42, hf45, hf51, hf56, hf58, hf63, hf67, hf68, hf69, hf70, trivial⟩
theorem wr17 : Pilot.Q91.wr 17 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f1.val, f2.val, f4.val, f8.val, f9.val, f11.val, f20.val, f24.val, f27.val, f29.val, f37.val,
     f39.val, f40.val, f41.val, f43.val, f49.val, f50.val, f52.val, f53.val, f57.val, f59.val, f61.val, f65.val]
    [f6.val, f10.val, f12.val, f14.val, f18.val, f19.val, f21.val, f22.val, f28.val, f30.val, f31.val, f32.val,
     f34.val, f42.val, f44.val, f47.val, f51.val, f60.val, f62.val, f63.val, f67.val, f69.val, f70.val, f71.val] := rfl
theorem sg17 : UWordF.sgnB Pilot.LinT.t91 17
    [0, 1, 2, 4, 8, 9, 11, 20, 24, 27, 29, 37, 39, 40, 41, 43, 49, 50, 52, 53, 57, 59, 61, 65]
    [6, 10, 12, 14, 18, 19, 21, 22, 28, 30, 31, 32, 34, 42, 44, 47, 51, 60, 62, 63, 67, 69, 70, 71] = true := by
  decide +kernel
theorem rc17 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 17) 17 :=
  UWordF.repW (rcG sg17 (by decide)) wr17
    ⟨hf0, hf1, hf2, hf4, hf8, hf9, hf11, hf20, hf24, hf27, hf29, hf37,
     hf39, hf40, hf41, hf43, hf49, hf50, hf52, hf53, hf57, hf59, hf61, hf65, trivial⟩
    ⟨hf6, hf10, hf12, hf14, hf18, hf19, hf21, hf22, hf28, hf30, hf31, hf32,
     hf34, hf42, hf44, hf47, hf51, hf60, hf62, hf63, hf67, hf69, hf70, hf71, trivial⟩
theorem wr18 : Pilot.Q91.wr 18 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f2.val, f3.val, f5.val, f7.val, f8.val, f9.val, f11.val, f15.val, f16.val, f17.val, f23.val,
     f26.val, f29.val, f33.val, f35.val, f39.val, f43.val, f46.val, f49.val, f52.val, f53.val, f58.val, f59.val]
    [f12.val, f13.val, f18.val, f19.val, f22.val, f25.val, f28.val, f32.val, f36.val, f38.val, f42.val, f45.val,
     f48.val, f54.val, f55.val, f56.val, f60.val, f62.val, f63.val, f64.val, f66.val, f68.val, f69.val, f70.val] := rfl
theorem sg18 : UWordF.sgnB Pilot.LinT.t91 18
    [1, 2, 3, 5, 7, 8, 9, 11, 15, 16, 17, 23, 26, 29, 33, 35, 39, 43, 46, 49, 52, 53, 58, 59]
    [12, 13, 18, 19, 22, 25, 28, 32, 36, 38, 42, 45, 48, 54, 55, 56, 60, 62, 63, 64, 66, 68, 69, 70] = true := by
  decide +kernel
theorem rc18 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 18) 18 :=
  UWordF.repW (rcG sg18 (by decide)) wr18
    ⟨hf1, hf2, hf3, hf5, hf7, hf8, hf9, hf11, hf15, hf16, hf17, hf23,
     hf26, hf29, hf33, hf35, hf39, hf43, hf46, hf49, hf52, hf53, hf58, hf59, trivial⟩
    ⟨hf12, hf13, hf18, hf19, hf22, hf25, hf28, hf32, hf36, hf38, hf42, hf45,
     hf48, hf54, hf55, hf56, hf60, hf62, hf63, hf64, hf66, hf68, hf69, hf70, trivial⟩
theorem wr19 : Pilot.Q91.wr 19 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f7.val, f10.val, f11.val, f13.val, f15.val, f19.val, f23.val, f25.val, f26.val, f27.val, f31.val,
     f34.val, f36.val, f39.val, f43.val, f49.val, f50.val, f62.val, f63.val, f65.val, f67.val, f68.val, f69.val]
    [f2.val, f3.val, f4.val, f6.val, f8.val, f9.val, f21.val, f22.val, f28.val, f32.val, f35.val, f37.val,
     f40.val, f44.val, f45.val, f46.val, f48.val, f52.val, f56.val, f58.val, f60.val, f61.val, f64.val, f71.val] := rfl
theorem sg19 : UWordF.sgnB Pilot.LinT.t91 19
    [0, 7, 10, 11, 13, 15, 19, 23, 25, 26, 27, 31, 34, 36, 39, 43, 49, 50, 62, 63, 65, 67, 68, 69]
    [2, 3, 4, 6, 8, 9, 21, 22, 28, 32, 35, 37, 40, 44, 45, 46, 48, 52, 56, 58, 60, 61, 64, 71] = true := by
  decide +kernel
theorem rc19 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 19) 19 :=
  UWordF.repW (rcG sg19 (by decide)) wr19
    ⟨hf0, hf7, hf10, hf11, hf13, hf15, hf19, hf23, hf25, hf26, hf27, hf31,
     hf34, hf36, hf39, hf43, hf49, hf50, hf62, hf63, hf65, hf67, hf68, hf69, trivial⟩
    ⟨hf2, hf3, hf4, hf6, hf8, hf9, hf21, hf22, hf28, hf32, hf35, hf37,
     hf40, hf44, hf45, hf46, hf48, hf52, hf56, hf58, hf60, hf61, hf64, hf71, trivial⟩
theorem wr20 : Pilot.Q91.wr 20 = UWordF.cwr 489688 30 10 370622 227038
    [f5.val, f10.val, f11.val, f12.val, f13.val, f16.val, f17.val, f18.val, f20.val, f24.val, f25.val, f31.val,
     f33.val, f34.val, f36.val, f39.val, f41.val, f42.val, f43.val, f49.val, f57.val, f67.val, f68.val, f70.val]
    [f1.val, f3.val, f4.val, f14.val, f22.val, f28.val, f29.val, f30.val, f32.val, f35.val, f37.val, f38.val,
     f40.val, f46.val, f47.val, f51.val, f53.val, f54.val, f55.val, f58.val, f59.val, f60.val, f61.val, f66.val] := rfl
theorem sg20 : UWordF.sgnB Pilot.LinT.t91 20
    [5, 10, 11, 12, 13, 16, 17, 18, 20, 24, 25, 31, 33, 34, 36, 39, 41, 42, 43, 49, 57, 67, 68, 70]
    [1, 3, 4, 14, 22, 28, 29, 30, 32, 35, 37, 38, 40, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 66] = true := by
  decide +kernel
theorem rc20 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 20) 20 :=
  UWordF.repW (rcG sg20 (by decide)) wr20
    ⟨hf5, hf10, hf11, hf12, hf13, hf16, hf17, hf18, hf20, hf24, hf25, hf31,
     hf33, hf34, hf36, hf39, hf41, hf42, hf43, hf49, hf57, hf67, hf68, hf70, trivial⟩
    ⟨hf1, hf3, hf4, hf14, hf22, hf28, hf29, hf30, hf32, hf35, hf37, hf38,
     hf40, hf46, hf47, hf51, hf53, hf54, hf55, hf58, hf59, hf60, hf61, hf66, trivial⟩
theorem wr21 : Pilot.Q91.wr 21 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f4.val, f7.val, f8.val, f11.val, f21.val, f23.val, f25.val, f32.val, f34.val, f35.val,
     f36.val, f37.val, f39.val, f46.val, f48.val, f50.val, f60.val, f63.val, f64.val, f67.val, f69.val, f71.val]
    [f3.val, f6.val, f9.val, f10.val, f13.val, f15.val, f19.val, f22.val, f26.val, f27.val, f28.val, f31.val,
     f40.val, f43.val, f44.val, f45.val, f49.val, f52.val, f56.val, f58.val, f61.val, f62.val, f65.val, f68.val] := rfl
theorem sg21 : UWordF.sgnB Pilot.LinT.t91 21
    [0, 2, 4, 7, 8, 11, 21, 23, 25, 32, 34, 35, 36, 37, 39, 46, 48, 50, 60, 63, 64, 67, 69, 71]
    [3, 6, 9, 10, 13, 15, 19, 22, 26, 27, 28, 31, 40, 43, 44, 45, 49, 52, 56, 58, 61, 62, 65, 68] = true := by
  decide +kernel
theorem rc21 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 21) 21 :=
  UWordF.repW (rcG sg21 (by decide)) wr21
    ⟨hf0, hf2, hf4, hf7, hf8, hf11, hf21, hf23, hf25, hf32, hf34, hf35,
     hf36, hf37, hf39, hf46, hf48, hf50, hf60, hf63, hf64, hf67, hf69, hf71, trivial⟩
    ⟨hf3, hf6, hf9, hf10, hf13, hf15, hf19, hf22, hf26, hf27, hf28, hf31,
     hf40, hf43, hf44, hf45, hf49, hf52, hf56, hf58, hf61, hf62, hf65, hf68, trivial⟩
theorem wr22 : Pilot.Q91.wr 22 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f11.val, f12.val, f17.val, f18.val, f20.val, f25.val, f30.val, f32.val, f33.val, f34.val, f35.val,
     f36.val, f37.val, f38.val, f39.val, f41.val, f46.val, f51.val, f53.val, f54.val, f59.val, f60.val, f67.val]
    [f1.val, f3.val, f5.val, f10.val, f13.val, f14.val, f16.val, f22.val, f24.val, f28.val, f29.val, f31.val,
     f40.val, f42.val, f43.val, f47.val, f49.val, f55.val, f57.val, f58.val, f61.val, f66.val, f68.val, f70.val] := rfl
theorem sg22 : UWordF.sgnB Pilot.LinT.t91 22
    [4, 11, 12, 17, 18, 20, 25, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 46, 51, 53, 54, 59, 60, 67]
    [1, 3, 5, 10, 13, 14, 16, 22, 24, 28, 29, 31, 40, 42, 43, 47, 49, 55, 57, 58, 61, 66, 68, 70] = true := by
  decide +kernel
theorem rc22 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 22) 22 :=
  UWordF.repW (rcG sg22 (by decide)) wr22
    ⟨hf4, hf11, hf12, hf17, hf18, hf20, hf25, hf30, hf32, hf33, hf34, hf35,
     hf36, hf37, hf38, hf39, hf41, hf46, hf51, hf53, hf54, hf59, hf60, hf67, trivial⟩
    ⟨hf1, hf3, hf5, hf10, hf13, hf14, hf16, hf22, hf24, hf28, hf29, hf31,
     hf40, hf42, hf43, hf47, hf49, hf55, hf57, hf58, hf61, hf66, hf68, hf70, trivial⟩
theorem wr23 : Pilot.Q91.wr 23 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f1.val, f2.val, f3.val, f4.val, f5.val, f6.val, f8.val, f10.val, f12.val, f16.val, f18.val,
     f19.val, f25.val, f29.val, f31.val, f36.val, f37.val, f38.val, f44.val, f50.val, f54.val, f58.val, f62.val]
    [f9.val, f13.val, f17.val, f21.val, f27.val, f33.val, f34.val, f35.val, f40.val, f42.val, f46.val, f52.val,
     f53.val, f55.val, f59.val, f61.val, f63.val, f65.val, f66.val, f67.val, f68.val, f69.val, f70.val, f71.val] := rfl
theorem sg23 : UWordF.sgnB Pilot.LinT.t91 23
    [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 19, 25, 29, 31, 36, 37, 38, 44, 50, 54, 58, 62]
    [9, 13, 17, 21, 27, 33, 34, 35, 40, 42, 46, 52, 53, 55, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71] = true := by
  decide +kernel
theorem rc23 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 23) 23 :=
  UWordF.repW (rcG sg23 (by decide)) wr23
    ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf8, hf10, hf12, hf16, hf18,
     hf19, hf25, hf29, hf31, hf36, hf37, hf38, hf44, hf50, hf54, hf58, hf62, trivial⟩
    ⟨hf9, hf13, hf17, hf21, hf27, hf33, hf34, hf35, hf40, hf42, hf46, hf52,
     hf53, hf55, hf59, hf61, hf63, hf65, hf66, hf67, hf68, hf69, hf70, hf71, trivial⟩
theorem wr24 : Pilot.Q91.wr 24 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f4.val, f5.val, f7.val, f8.val, f10.val, f11.val, f14.val, f16.val, f19.val, f20.val, f22.val,
     f23.val, f28.val, f31.val, f37.val, f38.val, f39.val, f41.val, f45.val, f47.val, f54.val, f56.val, f62.val]
    [f9.val, f15.val, f17.val, f24.val, f26.val, f30.val, f32.val, f33.val, f34.val, f40.val, f43.val, f48.val,
     f49.val, f51.val, f52.val, f55.val, f57.val, f60.val, f61.val, f63.val, f64.val, f66.val, f67.val, f69.val] := rfl
theorem sg24 : UWordF.sgnB Pilot.LinT.t91 24
    [2, 4, 5, 7, 8, 10, 11, 14, 16, 19, 20, 22, 23, 28, 31, 37, 38, 39, 41, 45, 47, 54, 56, 62]
    [9, 15, 17, 24, 26, 30, 32, 33, 34, 40, 43, 48, 49, 51, 52, 55, 57, 60, 61, 63, 64, 66, 67, 69] = true := by
  decide +kernel
theorem rc24 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 24) 24 :=
  UWordF.repW (rcG sg24 (by decide)) wr24
    ⟨hf2, hf4, hf5, hf7, hf8, hf10, hf11, hf14, hf16, hf19, hf20, hf22,
     hf23, hf28, hf31, hf37, hf38, hf39, hf41, hf45, hf47, hf54, hf56, hf62, trivial⟩
    ⟨hf9, hf15, hf17, hf24, hf26, hf30, hf32, hf33, hf34, hf40, hf43, hf48,
     hf49, hf51, hf52, hf55, hf57, hf60, hf61, hf63, hf64, hf66, hf67, hf69, trivial⟩
theorem wr25 : Pilot.Q91.wr 25 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f4.val, f6.val, f7.val, f9.val, f10.val, f13.val, f23.val, f31.val, f32.val, f35.val, f37.val,
     f43.val, f44.val, f45.val, f46.val, f49.val, f50.val, f52.val, f56.val, f60.val, f63.val, f68.val, f69.val]
    [f2.val, f3.val, f8.val, f11.val, f15.val, f19.val, f21.val, f22.val, f25.val, f26.val, f27.val, f28.val,
     f34.val, f36.val, f39.val, f40.val, f48.val, f58.val, f61.val, f62.val, f64.val, f65.val, f67.val, f71.val] := rfl
theorem sg25 : UWordF.sgnB Pilot.LinT.t91 25
    [0, 4, 6, 7, 9, 10, 13, 23, 31, 32, 35, 37, 43, 44, 45, 46, 49, 50, 52, 56, 60, 63, 68, 69]
    [2, 3, 8, 11, 15, 19, 21, 22, 25, 26, 27, 28, 34, 36, 39, 40, 48, 58, 61, 62, 64, 65, 67, 71] = true := by
  decide +kernel
theorem rc25 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 25) 25 :=
  UWordF.repW (rcG sg25 (by decide)) wr25
    ⟨hf0, hf4, hf6, hf7, hf9, hf10, hf13, hf23, hf31, hf32, hf35, hf37,
     hf43, hf44, hf45, hf46, hf49, hf50, hf52, hf56, hf60, hf63, hf68, hf69, trivial⟩
    ⟨hf2, hf3, hf8, hf11, hf15, hf19, hf21, hf22, hf25, hf26, hf27, hf28,
     hf34, hf36, hf39, hf40, hf48, hf58, hf61, hf62, hf64, hf65, hf67, hf71, trivial⟩
theorem wr26 : Pilot.Q91.wr 26 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f4.val, f10.val, f12.val, f13.val, f14.val, f17.val, f18.val, f20.val, f29.val, f31.val, f32.val,
     f33.val, f35.val, f37.val, f41.val, f43.val, f46.val, f47.val, f49.val, f55.val, f60.val, f66.val, f68.val]
    [f3.val, f5.val, f11.val, f16.val, f22.val, f24.val, f25.val, f28.val, f30.val, f34.val, f36.val, f38.val,
     f39.val, f40.val, f42.val, f51.val, f53.val, f54.val, f57.val, f58.val, f59.val, f61.val, f67.val, f70.val] := rfl
theorem sg26 : UWordF.sgnB Pilot.LinT.t91 26
    [1, 4, 10, 12, 13, 14, 17, 18, 20, 29, 31, 32, 33, 35, 37, 41, 43, 46, 47, 49, 55, 60, 66, 68]
    [3, 5, 11, 16, 22, 24, 25, 28, 30, 34, 36, 38, 39, 40, 42, 51, 53, 54, 57, 58, 59, 61, 67, 70] = true := by
  decide +kernel
theorem rc26 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 26) 26 :=
  UWordF.repW (rcG sg26 (by decide)) wr26
    ⟨hf1, hf4, hf10, hf12, hf13, hf14, hf17, hf18, hf20, hf29, hf31, hf32,
     hf33, hf35, hf37, hf41, hf43, hf46, hf47, hf49, hf55, hf60, hf66, hf68, trivial⟩
    ⟨hf3, hf5, hf11, hf16, hf22, hf24, hf25, hf28, hf30, hf34, hf36, hf38,
     hf39, hf40, hf42, hf51, hf53, hf54, hf57, hf58, hf59, hf61, hf67, hf70, trivial⟩
theorem wr27 : Pilot.Q91.wr 27 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f6.val, f8.val, f11.val, f13.val, f17.val, f19.val, f22.val, f24.val, f28.val, f30.val,
     f33.val, f35.val, f39.val, f44.val, f46.val, f50.val, f51.val, f55.val, f57.val, f62.val, f66.val, f68.val]
    [f3.val, f5.val, f9.val, f14.val, f16.val, f20.val, f21.val, f25.val, f27.val, f32.val, f36.val, f38.val,
     f41.val, f43.val, f47.val, f49.val, f52.val, f54.val, f58.val, f60.val, f63.val, f65.val, f69.val, f71.val] := rfl
theorem sg27 : UWordF.sgnB Pilot.LinT.t91 27
    [0, 2, 6, 8, 11, 13, 17, 19, 22, 24, 28, 30, 33, 35, 39, 44, 46, 50, 51, 55, 57, 62, 66, 68]
    [3, 5, 9, 14, 16, 20, 21, 25, 27, 32, 36, 38, 41, 43, 47, 49, 52, 54, 58, 60, 63, 65, 69, 71] = true := by
  decide +kernel
theorem rc27 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 27) 27 :=
  UWordF.repW (rcG sg27 (by decide)) wr27
    ⟨hf0, hf2, hf6, hf8, hf11, hf13, hf17, hf19, hf22, hf24, hf28, hf30,
     hf33, hf35, hf39, hf44, hf46, hf50, hf51, hf55, hf57, hf62, hf66, hf68, trivial⟩
    ⟨hf3, hf5, hf9, hf14, hf16, hf20, hf21, hf25, hf27, hf32, hf36, hf38,
     hf41, hf43, hf47, hf49, hf52, hf54, hf58, hf60, hf63, hf65, hf69, hf71, trivial⟩
theorem wr28 : Pilot.Q91.wr 28 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f2.val, f7.val, f8.val, f12.val, f13.val, f18.val, f19.val, f23.val, f24.val, f29.val, f30.val,
     f34.val, f35.val, f40.val, f45.val, f46.val, f51.val, f56.val, f57.val, f61.val, f62.val, f67.val, f68.val]
    [f3.val, f4.val, f9.val, f10.val, f14.val, f15.val, f20.val, f25.val, f26.val, f31.val, f36.val, f37.val,
     f41.val, f42.val, f47.val, f48.val, f52.val, f53.val, f58.val, f59.val, f63.val, f64.val, f69.val, f70.val] := rfl
theorem sg28 : UWordF.sgnB Pilot.LinT.t91 28
    [1, 2, 7, 8, 12, 13, 18, 19, 23, 24, 29, 30, 34, 35, 40, 45, 46, 51, 56, 57, 61, 62, 67, 68]
    [3, 4, 9, 10, 14, 15, 20, 25, 26, 31, 36, 37, 41, 42, 47, 48, 52, 53, 58, 59, 63, 64, 69, 70] = true := by
  decide +kernel
theorem rc28 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 28) 28 :=
  UWordF.repW (rcG sg28 (by decide)) wr28
    ⟨hf1, hf2, hf7, hf8, hf12, hf13, hf18, hf19, hf23, hf24, hf29, hf30,
     hf34, hf35, hf40, hf45, hf46, hf51, hf56, hf57, hf61, hf62, hf67, hf68, trivial⟩
    ⟨hf3, hf4, hf9, hf10, hf14, hf15, hf20, hf25, hf26, hf31, hf36, hf37,
     hf41, hf42, hf47, hf48, hf52, hf53, hf58, hf59, hf63, hf64, hf69, hf70, trivial⟩
theorem wr29 : Pilot.Q91.wr 29 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f1.val, f9.val, f10.val, f11.val, f19.val, f20.val, f21.val, f29.val, f30.val, f31.val, f32.val,
     f39.val, f40.val, f41.val, f42.val, f50.val, f51.val, f52.val, f60.val, f61.val, f62.val, f70.val, f71.val]
    [f2.val, f4.val, f6.val, f8.val, f12.val, f14.val, f18.val, f22.val, f24.val, f27.val, f28.val, f34.val,
     f37.val, f43.val, f44.val, f47.val, f49.val, f53.val, f57.val, f59.val, f63.val, f65.val, f67.val, f69.val] := rfl
theorem sg29 : UWordF.sgnB Pilot.LinT.t91 29
    [0, 1, 9, 10, 11, 19, 20, 21, 29, 30, 31, 32, 39, 40, 41, 42, 50, 51, 52, 60, 61, 62, 70, 71]
    [2, 4, 6, 8, 12, 14, 18, 22, 24, 27, 28, 34, 37, 43, 44, 47, 49, 53, 57, 59, 63, 65, 67, 69] = true := by
  decide +kernel
theorem rc29 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 29) 29 :=
  UWordF.repW (rcG sg29 (by decide)) wr29
    ⟨hf0, hf1, hf9, hf10, hf11, hf19, hf20, hf21, hf29, hf30, hf31, hf32,
     hf39, hf40, hf41, hf42, hf50, hf51, hf52, hf60, hf61, hf62, hf70, hf71, trivial⟩
    ⟨hf2, hf4, hf6, hf8, hf12, hf14, hf18, hf22, hf24, hf27, hf28, hf34,
     hf37, hf43, hf44, hf47, hf49, hf53, hf57, hf59, hf63, hf65, hf67, hf69, trivial⟩
theorem wr30 : Pilot.Q91.wr 30 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f3.val, f7.val, f9.val, f11.val, f13.val, f17.val, f19.val, f23.val, f29.val, f32.val, f33.val,
     f38.val, f39.val, f42.val, f48.val, f52.val, f54.val, f58.val, f60.val, f62.val, f64.val, f68.val, f70.val]
    [f2.val, f5.val, f8.val, f12.val, f15.val, f16.val, f18.val, f22.val, f25.val, f26.val, f28.val, f35.val,
     f36.val, f43.val, f45.val, f46.val, f49.val, f53.val, f55.val, f56.val, f59.val, f63.val, f66.val, f69.val] := rfl
theorem sg30 : UWordF.sgnB Pilot.LinT.t91 30
    [1, 3, 7, 9, 11, 13, 17, 19, 23, 29, 32, 33, 38, 39, 42, 48, 52, 54, 58, 60, 62, 64, 68, 70]
    [2, 5, 8, 12, 15, 16, 18, 22, 25, 26, 28, 35, 36, 43, 45, 46, 49, 53, 55, 56, 59, 63, 66, 69] = true := by
  decide +kernel
theorem rc30 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 30) 30 :=
  UWordF.repW (rcG sg30 (by decide)) wr30
    ⟨hf1, hf3, hf7, hf9, hf11, hf13, hf17, hf19, hf23, hf29, hf32, hf33,
     hf38, hf39, hf42, hf48, hf52, hf54, hf58, hf60, hf62, hf64, hf68, hf70, trivial⟩
    ⟨hf2, hf5, hf8, hf12, hf15, hf16, hf18, hf22, hf25, hf26, hf28, hf35,
     hf36, hf43, hf45, hf46, hf49, hf53, hf55, hf56, hf59, hf63, hf66, hf69, trivial⟩
theorem wr31 : Pilot.Q91.wr 31 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f3.val, f8.val, f9.val, f10.val, f12.val, f18.val, f27.val, f31.val, f34.val, f35.val,
     f38.val, f42.val, f46.val, f50.val, f52.val, f54.val, f55.val, f58.val, f65.val, f66.val, f67.val, f70.val]
    [f1.val, f4.val, f5.val, f6.val, f13.val, f16.val, f17.val, f19.val, f21.val, f25.val, f29.val, f33.val,
     f36.val, f37.val, f40.val, f44.val, f53.val, f59.val, f61.val, f62.val, f63.val, f68.val, f69.val, f71.val] := rfl
theorem sg31 : UWordF.sgnB Pilot.LinT.t91 31
    [0, 2, 3, 8, 9, 10, 12, 18, 27, 31, 34, 35, 38, 42, 46, 50, 52, 54, 55, 58, 65, 66, 67, 70]
    [1, 4, 5, 6, 13, 16, 17, 19, 21, 25, 29, 33, 36, 37, 40, 44, 53, 59, 61, 62, 63, 68, 69, 71] = true := by
  decide +kernel
theorem rc31 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 31) 31 :=
  UWordF.repW (rcG sg31 (by decide)) wr31
    ⟨hf0, hf2, hf3, hf8, hf9, hf10, hf12, hf18, hf27, hf31, hf34, hf35,
     hf38, hf42, hf46, hf50, hf52, hf54, hf55, hf58, hf65, hf66, hf67, hf70, trivial⟩
    ⟨hf1, hf4, hf5, hf6, hf13, hf16, hf17, hf19, hf21, hf25, hf29, hf33,
     hf36, hf37, hf40, hf44, hf53, hf59, hf61, hf62, hf63, hf68, hf69, hf71, trivial⟩
theorem wr32 : Pilot.Q91.wr 32 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f7.val, f8.val, f9.val, f10.val, f15.val, f20.val, f22.val, f23.val, f24.val, f26.val, f28.val,
     f31.val, f32.val, f34.val, f38.val, f41.val, f52.val, f54.val, f55.val, f57.val, f60.val, f66.val, f67.val]
    [f4.val, f5.val, f11.val, f14.val, f16.val, f17.val, f19.val, f30.val, f33.val, f37.val, f39.val, f40.val,
     f43.val, f45.val, f47.val, f48.val, f49.val, f51.val, f56.val, f61.val, f62.val, f63.val, f64.val, f69.val] := rfl
theorem sg32 : UWordF.sgnB Pilot.LinT.t91 32
    [2, 7, 8, 9, 10, 15, 20, 22, 23, 24, 26, 28, 31, 32, 34, 38, 41, 52, 54, 55, 57, 60, 66, 67]
    [4, 5, 11, 14, 16, 17, 19, 30, 33, 37, 39, 40, 43, 45, 47, 48, 49, 51, 56, 61, 62, 63, 64, 69] = true := by
  decide +kernel
theorem rc32 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 32) 32 :=
  UWordF.repW (rcG sg32 (by decide)) wr32
    ⟨hf2, hf7, hf8, hf9, hf10, hf15, hf20, hf22, hf23, hf24, hf26, hf28,
     hf31, hf32, hf34, hf38, hf41, hf52, hf54, hf55, hf57, hf60, hf66, hf67, trivial⟩
    ⟨hf4, hf5, hf11, hf14, hf16, hf17, hf19, hf30, hf33, hf37, hf39, hf40,
     hf43, hf45, hf47, hf48, hf49, hf51, hf56, hf61, hf62, hf63, hf64, hf69, trivial⟩
theorem wr33 : Pilot.Q91.wr 33 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f5.val, f8.val, f9.val, f13.val, f14.val, f16.val, f17.val, f22.val, f25.val, f27.val,
     f28.val, f30.val, f32.val, f33.val, f36.val, f47.val, f50.val, f51.val, f52.val, f60.val, f65.val, f68.val]
    [f3.val, f6.val, f11.val, f19.val, f20.val, f21.val, f24.val, f35.val, f38.val, f39.val, f41.val, f43.val,
     f44.val, f46.val, f49.val, f54.val, f55.val, f57.val, f58.val, f62.val, f63.val, f66.val, f69.val, f71.val] := rfl
theorem sg33 : UWordF.sgnB Pilot.LinT.t91 33
    [0, 2, 5, 8, 9, 13, 14, 16, 17, 22, 25, 27, 28, 30, 32, 33, 36, 47, 50, 51, 52, 60, 65, 68]
    [3, 6, 11, 19, 20, 21, 24, 35, 38, 39, 41, 43, 44, 46, 49, 54, 55, 57, 58, 62, 63, 66, 69, 71] = true := by
  decide +kernel
theorem rc33 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 33) 33 :=
  UWordF.repW (rcG sg33 (by decide)) wr33
    ⟨hf0, hf2, hf5, hf8, hf9, hf13, hf14, hf16, hf17, hf22, hf25, hf27,
     hf28, hf30, hf32, hf33, hf36, hf47, hf50, hf51, hf52, hf60, hf65, hf68, trivial⟩
    ⟨hf3, hf6, hf11, hf19, hf20, hf21, hf24, hf35, hf38, hf39, hf41, hf43,
     hf44, hf46, hf49, hf54, hf55, hf57, hf58, hf62, hf63, hf66, hf69, hf71, trivial⟩
theorem wr34 : Pilot.Q91.wr 34 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f4.val, f7.val, f8.val, f9.val, f12.val, f13.val, f14.val, f15.val, f18.val, f23.val, f25.val,
     f26.val, f30.val, f36.val, f37.val, f40.val, f42.val, f47.val, f51.val, f52.val, f61.val, f68.val, f70.val]
    [f1.val, f3.val, f10.val, f19.val, f20.val, f24.val, f29.val, f31.val, f34.val, f35.val, f41.val, f45.val,
     f46.val, f48.val, f53.val, f56.val, f57.val, f58.val, f59.val, f62.val, f63.val, f64.val, f67.val, f69.val] := rfl
theorem sg34 : UWordF.sgnB Pilot.LinT.t91 34
    [2, 4, 7, 8, 9, 12, 13, 14, 15, 18, 23, 25, 26, 30, 36, 37, 40, 42, 47, 51, 52, 61, 68, 70]
    [1, 3, 10, 19, 20, 24, 29, 31, 34, 35, 41, 45, 46, 48, 53, 56, 57, 58, 59, 62, 63, 64, 67, 69] = true := by
  decide +kernel
theorem rc34 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 34) 34 :=
  UWordF.repW (rcG sg34 (by decide)) wr34
    ⟨hf2, hf4, hf7, hf8, hf9, hf12, hf13, hf14, hf15, hf18, hf23, hf25,
     hf26, hf30, hf36, hf37, hf40, hf42, hf47, hf51, hf52, hf61, hf68, hf70, trivial⟩
    ⟨hf1, hf3, hf10, hf19, hf20, hf24, hf29, hf31, hf34, hf35, hf41, hf45,
     hf46, hf48, hf53, hf56, hf57, hf58, hf59, hf62, hf63, hf64, hf67, hf69, trivial⟩
theorem wr35 : Pilot.Q91.wr 35 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f7.val, f8.val, f10.val, f12.val, f13.val, f17.val, f22.val, f30.val, f41.val, f49.val, f54.val,
     f58.val, f59.val, f61.val, f63.val, f64.val, f71.val]
    [f2.val, f3.val, f18.val, f20.val, f21.val, f23.val, f28.val, f31.val, f33.val, f38.val, f40.val, f43.val,
     f48.val, f50.val, f51.val, f53.val, f68.val, f69.val] := rfl
theorem sg35 : UWordF.sgnB Pilot.LinT.t91 35
    [0, 7, 8, 10, 12, 13, 17, 22, 30, 41, 49, 54, 58, 59, 61, 63, 64, 71]
    [2, 3, 18, 20, 21, 23, 28, 31, 33, 38, 40, 43, 48, 50, 51, 53, 68, 69] = true := by
  decide +kernel
theorem rc35 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 35) 35 :=
  UWordF.repW (rcG sg35 (by decide)) wr35
    ⟨hf0, hf7, hf8, hf10, hf12, hf13, hf17, hf22, hf30, hf41, hf49, hf54,
     hf58, hf59, hf61, hf63, hf64, hf71, trivial⟩
    ⟨hf2, hf3, hf18, hf20, hf21, hf23, hf28, hf31, hf33, hf38, hf40, hf43,
     hf48, hf50, hf51, hf53, hf68, hf69, trivial⟩
end CutSound.UW91
end
end
section
noncomputable section
namespace CutSound.UW91
open CutSound.Word Pilot.Fw91
theorem wr36 : Pilot.Q91.wr 36 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f5.val, f6.val, f9.val, f15.val, f24.val, f29.val, f32.val, f35.val, f36.val, f39.val, f42.val,
     f47.val, f56.val, f62.val, f65.val, f66.val, f67.val]
    [f1.val, f11.val, f14.val, f16.val, f19.val, f25.val, f26.val, f27.val, f34.val, f37.val, f44.val, f45.val,
     f46.val, f52.val, f55.val, f57.val, f60.val, f70.val] := rfl
theorem sg36 : UWordF.sgnB Pilot.LinT.t91 36 [4, 5, 6, 9, 15, 24, 29, 32, 35, 36, 39, 42, 47, 56, 62, 65, 66, 67]
    [1, 11, 14, 16, 19, 25, 26, 27, 34, 37, 44, 45, 46, 52, 55, 57, 60, 70] = true := by decide +kernel
theorem rc36 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 36) 36 :=
  UWordF.repW (rcG sg36 (by decide)) wr36
    ⟨hf4, hf5, hf6, hf9, hf15, hf24, hf29, hf32, hf35, hf36, hf39, hf42,
     hf47, hf56, hf62, hf65, hf66, hf67, trivial⟩
    ⟨hf1, hf11, hf14, hf16, hf19, hf25, hf26, hf27, hf34, hf37, hf44, hf45,
     hf46, hf52, hf55, hf57, hf60, hf70, trivial⟩
theorem wr37 : Pilot.Q91.wr 37 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f7.val, f12.val, f17.val, f21.val, f22.val, f31.val, f38.val, f41.val, f43.val, f48.val,
     f51.val, f53.val, f58.val, f61.val, f63.val, f68.val]
    [f3.val, f8.val, f10.val, f13.val, f18.val, f20.val, f23.val, f28.val, f30.val, f33.val, f40.val, f49.val,
     f50.val, f54.val, f59.val, f64.val, f69.val, f71.val] := rfl
theorem sg37 : UWordF.sgnB Pilot.LinT.t91 37 [0, 2, 7, 12, 17, 21, 22, 31, 38, 41, 43, 48, 51, 53, 58, 61, 63, 68]
    [3, 8, 10, 13, 18, 20, 23, 28, 30, 33, 40, 49, 50, 54, 59, 64, 69, 71] = true := by decide +kernel
theorem rc37 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 37) 37 :=
  UWordF.repW (rcG sg37 (by decide)) wr37
    ⟨hf0, hf2, hf7, hf12, hf17, hf21, hf22, hf31, hf38, hf41, hf43, hf48,
     hf51, hf53, hf58, hf61, hf63, hf68, trivial⟩
    ⟨hf3, hf8, hf10, hf13, hf18, hf20, hf23, hf28, hf30, hf33, hf40, hf49,
     hf50, hf54, hf59, hf64, hf69, hf71, trivial⟩
theorem wr38 : Pilot.Q91.wr 38 = UWordF.cwr 489688 30 10 370622 227038
    [f6.val, f9.val, f16.val, f19.val, f26.val, f27.val, f29.val, f36.val, f37.val, f39.val, f46.val, f47.val,
     f56.val, f57.val, f60.val, f66.val, f67.val, f70.val]
    [f1.val, f4.val, f5.val, f11.val, f14.val, f15.val, f24.val, f25.val, f32.val, f34.val, f35.val, f42.val,
     f44.val, f45.val, f52.val, f55.val, f62.val, f65.val] := rfl
theorem sg38 : UWordF.sgnB Pilot.LinT.t91 38 [6, 9, 16, 19, 26, 27, 29, 36, 37, 39, 46, 47, 56, 57, 60, 66, 67, 70]
    [1, 4, 5, 11, 14, 15, 24, 25, 32, 34, 35, 42, 44, 45, 52, 55, 62, 65] = true := by decide +kernel
theorem rc38 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 38) 38 :=
  UWordF.repW (rcG sg38 (by decide)) wr38
    ⟨hf6, hf9, hf16, hf19, hf26, hf27, hf29, hf36, hf37, hf39, hf46, hf47,
     hf56, hf57, hf60, hf66, hf67, hf70, trivial⟩
    ⟨hf1, hf4, hf5, hf11, hf14, hf15, hf24, hf25, hf32, hf34, hf35, hf42,
     hf44, hf45, hf52, hf55, hf62, hf65, trivial⟩
theorem wr39 : Pilot.Q91.wr 39 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f7.val, f18.val, f20.val, f21.val, f30.val, f33.val, f48.val, f54.val, f59.val, f63.val]
    [f8.val, f12.val, f17.val, f23.val, f38.val, f41.val, f50.val, f51.val, f53.val, f64.val, f69.val, f71.val] := rfl
theorem sg39 : UWordF.sgnB Pilot.LinT.t91 39 [0, 2, 7, 18, 20, 21, 30, 33, 48, 54, 59, 63]
    [8, 12, 17, 23, 38, 41, 50, 51, 53, 64, 69, 71] = true := by decide +kernel
theorem rc39 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 39) 39 :=
  UWordF.repW (rcG sg39 (by decide)) wr39
    ⟨hf0, hf2, hf7, hf18, hf20, hf21, hf30, hf33, hf48, hf54, hf59, hf63, trivial⟩
    ⟨hf8, hf12, hf17, hf23, hf38, hf41, hf50, hf51, hf53, hf64, hf69, hf71, trivial⟩
theorem wr40 : Pilot.Q91.wr 40 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f5.val, f14.val, f24.val, f36.val, f37.val, f39.val, f42.val, f46.val, f55.val, f60.val, f67.val]
    [f4.val, f11.val, f16.val, f25.val, f29.val, f32.val, f34.val, f35.val, f47.val, f57.val, f66.val, f70.val] := rfl
theorem sg40 : UWordF.sgnB Pilot.LinT.t91 40 [1, 5, 14, 24, 36, 37, 39, 42, 46, 55, 60, 67]
    [4, 11, 16, 25, 29, 32, 34, 35, 47, 57, 66, 70] = true := by decide +kernel
theorem rc40 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 40) 40 :=
  UWordF.repW (rcG sg40 (by decide)) wr40
    ⟨hf1, hf5, hf14, hf24, hf36, hf37, hf39, hf42, hf46, hf55, hf60, hf67, trivial⟩
    ⟨hf4, hf11, hf16, hf25, hf29, hf32, hf34, hf35, hf47, hf57, hf66, hf70, trivial⟩
theorem wr41 : Pilot.Q91.wr 41 = UWordF.cwr 489688 30 10 370622 227038
    [f3.val, f10.val, f12.val, f13.val, f17.val, f28.val, f38.val, f40.val, f41.val, f49.val, f51.val, f53.val]
    [f18.val, f20.val, f22.val, f30.val, f31.val, f33.val, f43.val, f54.val, f58.val, f59.val, f61.val, f68.val] := rfl
theorem sg41 : UWordF.sgnB Pilot.LinT.t91 41 [3, 10, 12, 13, 17, 28, 38, 40, 41, 49, 51, 53]
    [18, 20, 22, 30, 31, 33, 43, 54, 58, 59, 61, 68] = true := by decide +kernel
theorem rc41 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 41) 41 :=
  UWordF.repW (rcG sg41 (by decide)) wr41
    ⟨hf3, hf10, hf12, hf13, hf17, hf28, hf38, hf40, hf41, hf49, hf51, hf53, trivial⟩
    ⟨hf18, hf20, hf22, hf30, hf31, hf33, hf43, hf54, hf58, hf59, hf61, hf68, trivial⟩
theorem wr42 : Pilot.Q91.wr 42 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f6.val, f9.val, f11.val, f19.val, f25.val, f26.val, f27.val, f32.val, f34.val, f35.val, f56.val]
    [f15.val, f36.val, f37.val, f39.val, f44.val, f45.val, f46.val, f52.val, f60.val, f62.val, f65.val, f67.val] := rfl
theorem sg42 : UWordF.sgnB Pilot.LinT.t91 42 [4, 6, 9, 11, 19, 25, 26, 27, 32, 34, 35, 56]
    [15, 36, 37, 39, 44, 45, 46, 52, 60, 62, 65, 67] = true := by decide +kernel
theorem rc42 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 42) 42 :=
  UWordF.repW (rcG sg42 (by decide)) wr42
    ⟨hf4, hf6, hf9, hf11, hf19, hf25, hf26, hf27, hf32, hf34, hf35, hf56, trivial⟩
    ⟨hf15, hf36, hf37, hf39, hf44, hf45, hf46, hf52, hf60, hf62, hf65, hf67, trivial⟩
theorem wr43 : Pilot.Q91.wr 43 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f3.val, f10.val, f23.val, f30.val, f33.val, f38.val, f41.val, f48.val, f61.val, f68.val, f71.val]
    [f7.val, f13.val, f17.val, f20.val, f21.val, f31.val, f40.val, f50.val, f51.val, f54.val, f58.val, f64.val] := rfl
theorem sg43 : UWordF.sgnB Pilot.LinT.t91 43 [0, 3, 10, 23, 30, 33, 38, 41, 48, 61, 68, 71]
    [7, 13, 17, 20, 21, 31, 40, 50, 51, 54, 58, 64] = true := by decide +kernel
theorem rc43 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 43) 43 :=
  UWordF.repW (rcG sg43 (by decide)) wr43
    ⟨hf0, hf3, hf10, hf23, hf30, hf33, hf38, hf41, hf48, hf61, hf68, hf71, trivial⟩
    ⟨hf7, hf13, hf17, hf20, hf21, hf31, hf40, hf50, hf51, hf54, hf58, hf64, trivial⟩
theorem wr44 : Pilot.Q91.wr 44 = UWordF.cwr 489688 30 10 370622 227038
    [f9.val, f16.val, f25.val, f26.val, f29.val, f32.val, f39.val, f42.val, f45.val, f46.val, f55.val, f62.val]
    [f1.val, f5.val, f11.val, f15.val, f19.val, f35.val, f36.val, f52.val, f56.val, f60.val, f66.val, f70.val] := rfl
theorem sg44 : UWordF.sgnB Pilot.LinT.t91 44 [9, 16, 25, 26, 29, 32, 39, 42, 45, 46, 55, 62]
    [1, 5, 11, 15, 19, 35, 36, 52, 56, 60, 66, 70] = true := by decide +kernel
theorem rc44 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 44) 44 :=
  UWordF.repW (rcG sg44 (by decide)) wr44
    ⟨hf9, hf16, hf25, hf26, hf29, hf32, hf39, hf42, hf45, hf46, hf55, hf62, trivial⟩
    ⟨hf1, hf5, hf11, hf15, hf19, hf35, hf36, hf52, hf56, hf60, hf66, hf70, trivial⟩
theorem wr45 : Pilot.Q91.wr 45 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f7.val, f13.val, f17.val, f18.val, f28.val, f43.val, f53.val, f54.val, f58.val, f64.val, f69.val]
    [f3.val, f8.val, f12.val, f22.val, f23.val, f33.val, f38.val, f48.val, f49.val, f59.val, f63.val, f68.val] := rfl
theorem sg45 : UWordF.sgnB Pilot.LinT.t91 45 [2, 7, 13, 17, 18, 28, 43, 53, 54, 58, 64, 69]
    [3, 8, 12, 22, 23, 33, 38, 48, 49, 59, 63, 68] = true := by decide +kernel
theorem rc45 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 45) 45 :=
  UWordF.repW (rcG sg45 (by decide)) wr45
    ⟨hf2, hf7, hf13, hf17, hf18, hf28, hf43, hf53, hf54, hf58, hf64, hf69, trivial⟩
    ⟨hf3, hf8, hf12, hf22, hf23, hf33, hf38, hf48, hf49, hf59, hf63, hf68, trivial⟩
theorem wr46 : Pilot.Q91.wr 46 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f4.val, f6.val, f11.val, f19.val, f24.val, f47.val, f52.val, f60.val, f65.val, f67.val, f70.val]
    [f9.val, f14.val, f27.val, f29.val, f32.val, f34.val, f37.val, f39.val, f42.val, f44.val, f57.val, f62.val] := rfl
theorem sg46 : UWordF.sgnB Pilot.LinT.t91 46 [1, 4, 6, 11, 19, 24, 47, 52, 60, 65, 67, 70]
    [9, 14, 27, 29, 32, 34, 37, 39, 42, 44, 57, 62] = true := by decide +kernel
theorem rc46 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 46) 46 :=
  UWordF.repW (rcG sg46 (by decide)) wr46
    ⟨hf1, hf4, hf6, hf11, hf19, hf24, hf47, hf52, hf60, hf65, hf67, hf70, trivial⟩
    ⟨hf9, hf14, hf27, hf29, hf32, hf34, hf37, hf39, hf42, hf44, hf57, hf62, trivial⟩
theorem wr47 : Pilot.Q91.wr 47 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f12.val, f13.val, f20.val, f23.val, f28.val, f43.val, f48.val, f51.val, f58.val, f59.val, f71.val]
    [f3.val, f7.val, f18.val, f21.val, f22.val, f30.val, f41.val, f49.val, f50.val, f53.val, f64.val, f68.val] := rfl
theorem sg47 : UWordF.sgnB Pilot.LinT.t91 47 [0, 12, 13, 20, 23, 28, 43, 48, 51, 58, 59, 71]
    [3, 7, 18, 21, 22, 30, 41, 49, 50, 53, 64, 68] = true := by decide +kernel
theorem rc47 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 47) 47 :=
  UWordF.repW (rcG sg47 (by decide)) wr47
    ⟨hf0, hf12, hf13, hf20, hf23, hf28, hf43, hf48, hf51, hf58, hf59, hf71, trivial⟩
    ⟨hf3, hf7, hf18, hf21, hf22, hf30, hf41, hf49, hf50, hf53, hf64, hf68, trivial⟩
theorem wr48 : Pilot.Q91.wr 48 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f5.val, f9.val, f11.val, f14.val, f26.val, f45.val, f57.val, f60.val, f62.val, f66.val, f67.val]
    [f15.val, f16.val, f19.val, f24.val, f32.val, f34.val, f37.val, f39.val, f47.val, f52.val, f55.val, f56.val] := rfl
theorem sg48 : UWordF.sgnB Pilot.LinT.t91 48 [4, 5, 9, 11, 14, 26, 45, 57, 60, 62, 66, 67]
    [15, 16, 19, 24, 32, 34, 37, 39, 47, 52, 55, 56] = true := by decide +kernel
theorem rc48 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 48) 48 :=
  UWordF.repW (rcG sg48 (by decide)) wr48
    ⟨hf4, hf5, hf9, hf11, hf14, hf26, hf45, hf57, hf60, hf62, hf66, hf67, trivial⟩
    ⟨hf15, hf16, hf19, hf24, hf32, hf34, hf37, hf39, hf47, hf52, hf55, hf56, trivial⟩
theorem wr49 : Pilot.Q91.wr 49 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f7.val, f22.val, f30.val, f31.val, f33.val, f38.val, f40.val, f41.val, f49.val, f64.val, f69.val]
    [f8.val, f10.val, f17.val, f20.val, f23.val, f28.val, f43.val, f48.val, f51.val, f54.val, f61.val, f63.val] := rfl
theorem sg49 : UWordF.sgnB Pilot.LinT.t91 49 [2, 7, 22, 30, 31, 33, 38, 40, 41, 49, 64, 69]
    [8, 10, 17, 20, 23, 28, 43, 48, 51, 54, 61, 63] = true := by decide +kernel
theorem rc49 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 49) 49 :=
  UWordF.repW (rcG sg49 (by decide)) wr49
    ⟨hf2, hf7, hf22, hf30, hf31, hf33, hf38, hf40, hf41, hf49, hf64, hf69, trivial⟩
    ⟨hf8, hf10, hf17, hf20, hf23, hf28, hf43, hf48, hf51, hf54, hf61, hf63, trivial⟩
theorem wr50 : Pilot.Q91.wr 50 = UWordF.cwr 489688 30 10 370622 227038
    [f6.val, f16.val, f19.val, f29.val, f34.val, f35.val, f36.val, f37.val, f42.val, f52.val, f55.val, f65.val]
    [f1.val, f4.val, f5.val, f9.val, f25.val, f27.val, f44.val, f46.val, f62.val, f66.val, f67.val, f70.val] := rfl
theorem sg50 : UWordF.sgnB Pilot.LinT.t91 50 [6, 16, 19, 29, 34, 35, 36, 37, 42, 52, 55, 65]
    [1, 4, 5, 9, 25, 27, 44, 46, 62, 66, 67, 70] = true := by decide +kernel
theorem rc50 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 50) 50 :=
  UWordF.repW (rcG sg50 (by decide)) wr50
    ⟨hf6, hf16, hf19, hf29, hf34, hf35, hf36, hf37, hf42, hf52, hf55, hf65, trivial⟩
    ⟨hf1, hf4, hf5, hf9, hf25, hf27, hf44, hf46, hf62, hf66, hf67, hf70, trivial⟩
theorem wr51 : Pilot.Q91.wr 51 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f3.val, f13.val, f21.val, f23.val, f31.val, f33.val, f41.val, f51.val, f54.val, f61.val, f64.val]
    [f7.val, f10.val, f17.val, f20.val, f30.val, f38.val, f40.val, f48.val, f50.val, f58.val, f68.val, f71.val] := rfl
theorem sg51 : UWordF.sgnB Pilot.LinT.t91 51 [0, 3, 13, 21, 23, 31, 33, 41, 51, 54, 61, 64]
    [7, 10, 17, 20, 30, 38, 40, 48, 50, 58, 68, 71] = true := by decide +kernel
theorem rc51 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 51) 51 :=
  UWordF.repW (rcG sg51 (by decide)) wr51
    ⟨hf0, hf3, hf13, hf21, hf23, hf31, hf33, hf41, hf51, hf54, hf61, hf64, trivial⟩
    ⟨hf7, hf10, hf17, hf20, hf30, hf38, hf40, hf48, hf50, hf58, hf68, hf71, trivial⟩
theorem wr52 : Pilot.Q91.wr 52 = UWordF.cwr 489688 30 10 370622 227038
    [f5.val, f9.val, f15.val, f19.val, f25.val, f29.val, f35.val, f39.val, f45.val, f55.val, f60.val, f70.val]
    [f1.val, f11.val, f16.val, f26.val, f32.val, f36.val, f42.val, f46.val, f52.val, f56.val, f62.val, f66.val] := rfl
theorem sg52 : UWordF.sgnB Pilot.LinT.t91 52 [5, 9, 15, 19, 25, 29, 35, 39, 45, 55, 60, 70]
    [1, 11, 16, 26, 32, 36, 42, 46, 52, 56, 62, 66] = true := by decide +kernel
theorem rc52 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 52) 52 :=
  UWordF.repW (rcG sg52 (by decide)) wr52
    ⟨hf5, hf9, hf15, hf19, hf25, hf29, hf35, hf39, hf45, hf55, hf60, hf70, trivial⟩
    ⟨hf1, hf11, hf16, hf26, hf32, hf36, hf42, hf46, hf52, hf56, hf62, hf66, trivial⟩
theorem wr53 : Pilot.Q91.wr 53 = UWordF.cwr 489688 30 10 370622 227038
    [f7.val, f8.val, f17.val, f18.val, f28.val, f38.val, f48.val, f49.val, f58.val, f59.val, f68.val, f69.val]
    [f2.val, f3.val, f12.val, f13.val, f22.val, f23.val, f33.val, f43.val, f53.val, f54.val, f63.val, f64.val] := rfl
theorem sg53 : UWordF.sgnB Pilot.LinT.t91 53 [7, 8, 17, 18, 28, 38, 48, 49, 58, 59, 68, 69]
    [2, 3, 12, 13, 22, 23, 33, 43, 53, 54, 63, 64] = true := by decide +kernel
theorem rc53 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 53) 53 :=
  UWordF.repW (rcG sg53 (by decide)) wr53
    ⟨hf7, hf8, hf17, hf18, hf28, hf38, hf48, hf49, hf58, hf59, hf68, hf69, trivial⟩
    ⟨hf2, hf3, hf12, hf13, hf22, hf23, hf33, hf43, hf53, hf54, hf63, hf64, trivial⟩
theorem wr54 : Pilot.Q91.wr 54 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f6.val, f11.val, f27.val, f32.val, f37.val, f42.val, f47.val, f52.val, f57.val, f62.val, f67.val]
    [f4.val, f9.val, f14.val, f19.val, f24.val, f29.val, f34.val, f39.val, f44.val, f60.val, f65.val, f70.val] := rfl
theorem sg54 : UWordF.sgnB Pilot.LinT.t91 54 [1, 6, 11, 27, 32, 37, 42, 47, 52, 57, 62, 67]
    [4, 9, 14, 19, 24, 29, 34, 39, 44, 60, 65, 70] = true := by decide +kernel
theorem rc54 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 54) 54 :=
  UWordF.repW (rcG sg54 (by decide)) wr54
    ⟨hf1, hf6, hf11, hf27, hf32, hf37, hf42, hf47, hf52, hf57, hf62, hf67, trivial⟩
    ⟨hf4, hf9, hf14, hf19, hf24, hf29, hf34, hf39, hf44, hf60, hf65, hf70, trivial⟩
theorem wr55 : Pilot.Q91.wr 55 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f7.val, f8.val, f18.val, f20.val, f33.val, f38.val, f51.val, f53.val, f63.val, f64.val, f71.val]
    [f2.val, f12.val, f17.val, f21.val, f23.val, f30.val, f41.val, f48.val, f50.val, f54.val, f59.val, f69.val] := rfl
theorem sg55 : UWordF.sgnB Pilot.LinT.t91 55 [0, 7, 8, 18, 20, 33, 38, 51, 53, 63, 64, 71]
    [2, 12, 17, 21, 23, 30, 41, 48, 50, 54, 59, 69] = true := by decide +kernel
theorem rc55 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 55) 55 :=
  UWordF.repW (rcG sg55 (by decide)) wr55
    ⟨hf0, hf7, hf8, hf18, hf20, hf33, hf38, hf51, hf53, hf63, hf64, hf71, trivial⟩
    ⟨hf2, hf12, hf17, hf21, hf23, hf30, hf41, hf48, hf50, hf54, hf59, hf69, trivial⟩
theorem wr56 : Pilot.Q91.wr 56 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f4.val, f14.val, f16.val, f32.val, f35.val, f36.val, f39.val, f55.val, f57.val, f67.val, f70.val]
    [f5.val, f11.val, f24.val, f25.val, f29.val, f34.val, f37.val, f42.val, f46.val, f47.val, f60.val, f66.val] := rfl
theorem sg56 : UWordF.sgnB Pilot.LinT.t91 56 [1, 4, 14, 16, 32, 35, 36, 39, 55, 57, 67, 70]
    [5, 11, 24, 25, 29, 34, 37, 42, 46, 47, 60, 66] = true := by decide +kernel
theorem rc56 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 56) 56 :=
  UWordF.repW (rcG sg56 (by decide)) wr56
    ⟨hf1, hf4, hf14, hf16, hf32, hf35, hf36, hf39, hf55, hf57, hf67, hf70, trivial⟩
    ⟨hf5, hf11, hf24, hf25, hf29, hf34, hf37, hf42, hf46, hf47, hf60, hf66, trivial⟩
theorem wr57 : Pilot.Q91.wr 57 = UWordF.cwr 489688 30 10 370622 227038
    [f3.val, f12.val, f17.val, f28.val, f30.val, f31.val, f40.val, f41.val, f43.val, f54.val, f59.val, f68.val]
    [f10.val, f13.val, f18.val, f20.val, f22.val, f33.val, f38.val, f49.val, f51.val, f53.val, f58.val, f61.val] := rfl
theorem sg57 : UWordF.sgnB Pilot.LinT.t91 57 [3, 12, 17, 28, 30, 31, 40, 41, 43, 54, 59, 68]
    [10, 13, 18, 20, 22, 33, 38, 49, 51, 53, 58, 61] = true := by decide +kernel
theorem rc57 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 57) 57 :=
  UWordF.repW (rcG sg57 (by decide)) wr57
    ⟨hf3, hf12, hf17, hf28, hf30, hf31, hf40, hf41, hf43, hf54, hf59, hf68, trivial⟩
    ⟨hf10, hf13, hf18, hf20, hf22, hf33, hf38, hf49, hf51, hf53, hf58, hf61, trivial⟩
theorem wr58 : Pilot.Q91.wr 58 = UWordF.cwr 489688 30 10 370622 227038
    [f6.val, f9.val, f11.val, f15.val, f25.val, f34.val, f37.val, f46.val, f56.val, f60.val, f62.val, f65.val]
    [f4.val, f19.val, f26.val, f27.val, f32.val, f35.val, f36.val, f39.val, f44.val, f45.val, f52.val, f67.val] := rfl
theorem sg58 : UWordF.sgnB Pilot.LinT.t91 58 [6, 9, 11, 15, 25, 34, 37, 46, 56, 60, 62, 65]
    [4, 19, 26, 27, 32, 35, 36, 39, 44, 45, 52, 67] = true := by decide +kernel
theorem rc58 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 58) 58 :=
  UWordF.repW (rcG sg58 (by decide)) wr58
    ⟨hf6, hf9, hf11, hf15, hf25, hf34, hf37, hf46, hf56, hf60, hf62, hf65, trivial⟩
    ⟨hf4, hf19, hf26, hf27, hf32, hf35, hf36, hf39, hf44, hf45, hf52, hf67, trivial⟩
theorem wr59 : Pilot.Q91.wr 59 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f10.val, f17.val, f18.val, f21.val, f22.val, f23.val, f38.val, f40.val, f43.val, f59.val, f64.val]
    [f7.val, f12.val, f28.val, f31.val, f33.val, f48.val, f49.val, f50.val, f53.val, f54.val, f61.val, f71.val] := rfl
theorem sg59 : UWordF.sgnB Pilot.LinT.t91 59 [0, 10, 17, 18, 21, 22, 23, 38, 40, 43, 59, 64]
    [7, 12, 28, 31, 33, 48, 49, 50, 53, 54, 61, 71] = true := by decide +kernel
theorem rc59 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 59) 59 :=
  UWordF.repW (rcG sg59 (by decide)) wr59
    ⟨hf0, hf10, hf17, hf18, hf21, hf22, hf23, hf38, hf40, hf43, hf59, hf64, trivial⟩
    ⟨hf7, hf12, hf28, hf31, hf33, hf48, hf49, hf50, hf53, hf54, hf61, hf71, trivial⟩
theorem wr60 : Pilot.Q91.wr 60 = UWordF.cwr 489688 30 10 370622 227038
    [f1.val, f4.val, f9.val, f15.val, f19.val, f34.val, f36.val, f42.val, f45.val, f46.val, f47.val, f57.val]
    [f14.val, f24.val, f25.val, f26.val, f29.val, f35.val, f37.val, f52.val, f56.val, f62.val, f67.val, f70.val] := rfl
theorem sg60 : UWordF.sgnB Pilot.LinT.t91 60 [1, 4, 9, 15, 19, 34, 36, 42, 45, 46, 47, 57]
    [14, 24, 25, 26, 29, 35, 37, 52, 56, 62, 67, 70] = true := by decide +kernel
theorem rc60 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 60) 60 :=
  UWordF.repW (rcG sg60 (by decide)) wr60
    ⟨hf1, hf4, hf9, hf15, hf19, hf34, hf36, hf42, hf45, hf46, hf47, hf57, trivial⟩
    ⟨hf14, hf24, hf25, hf26, hf29, hf35, hf37, hf52, hf56, hf62, hf67, hf70, trivial⟩
theorem wr61 : Pilot.Q91.wr 61 = UWordF.cwr 489688 30 10 370622 227038
    [f3.val, f7.val, f8.val, f12.val, f13.val, f20.val, f30.val, f31.val, f48.val, f53.val, f61.val, f69.val]
    [f2.val, f10.val, f18.val, f23.val, f40.val, f41.val, f51.val, f58.val, f59.val, f63.val, f64.val, f68.val] := rfl
theorem sg61 : UWordF.sgnB Pilot.LinT.t91 61 [3, 7, 8, 12, 13, 20, 30, 31, 48, 53, 61, 69]
    [2, 10, 18, 23, 40, 41, 51, 58, 59, 63, 64, 68] = true := by decide +kernel
theorem rc61 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 61) 61 :=
  UWordF.repW (rcG sg61 (by decide)) wr61
    ⟨hf3, hf7, hf8, hf12, hf13, hf20, hf30, hf31, hf48, hf53, hf61, hf69, trivial⟩
    ⟨hf2, hf10, hf18, hf23, hf40, hf41, hf51, hf58, hf59, hf63, hf64, hf68, trivial⟩
theorem wr62 : Pilot.Q91.wr 62 = UWordF.cwr 489688 30 10 370622 227038
    [f6.val, f14.val, f16.val, f24.val, f25.val, f27.val, f35.val, f39.val, f52.val, f60.val, f62.val, f66.val]
    [f5.val, f9.val, f11.val, f19.val, f32.val, f36.val, f44.val, f46.val, f47.val, f55.val, f57.val, f65.val] := rfl
theorem sg62 : UWordF.sgnB Pilot.LinT.t91 62 [6, 14, 16, 24, 25, 27, 35, 39, 52, 60, 62, 66]
    [5, 9, 11, 19, 32, 36, 44, 46, 47, 55, 57, 65] = true := by decide +kernel
theorem rc62 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 62) 62 :=
  UWordF.repW (rcG sg62 (by decide)) wr62
    ⟨hf6, hf14, hf16, hf24, hf25, hf27, hf35, hf39, hf52, hf60, hf62, hf66, trivial⟩
    ⟨hf5, hf9, hf11, hf19, hf32, hf36, hf44, hf46, hf47, hf55, hf57, hf65, trivial⟩
theorem wr63 : Pilot.Q91.wr 63 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f4.val, f6.val, f10.val, f14.val, f20.val, f21.val, f24.val, f27.val, f30.val, f31.val, f34.val,
     f37.val, f40.val, f41.val, f44.val, f47.val, f50.val, f51.val, f57.val, f61.val, f65.val, f67.val, f71.val]
    [f1.val, f2.val, f8.val, f9.val, f11.val, f12.val, f18.val, f19.val, f22.val, f28.val, f29.val, f32.val,
     f39.val, f42.val, f43.val, f49.val, f52.val, f53.val, f59.val, f60.val, f62.val, f63.val, f69.val, f70.val] := rfl
theorem sg63 : UWordF.sgnB Pilot.LinT.t91 63
    [0, 4, 6, 10, 14, 20, 21, 24, 27, 30, 31, 34, 37, 40, 41, 44, 47, 50, 51, 57, 61, 65, 67, 71]
    [1, 2, 8, 9, 11, 12, 18, 19, 22, 28, 29, 32, 39, 42, 43, 49, 52, 53, 59, 60, 62, 63, 69, 70] = true := by
  decide +kernel
theorem rc63 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 63) 63 :=
  UWordF.repW (rcG sg63 (by decide)) wr63
    ⟨hf0, hf4, hf6, hf10, hf14, hf20, hf21, hf24, hf27, hf30, hf31, hf34,
     hf37, hf40, hf41, hf44, hf47, hf50, hf51, hf57, hf61, hf65, hf67, hf71, trivial⟩
    ⟨hf1, hf2, hf8, hf9, hf11, hf12, hf18, hf19, hf22, hf28, hf29, hf32,
     hf39, hf42, hf43, hf49, hf52, hf53, hf59, hf60, hf62, hf63, hf69, hf70, trivial⟩
theorem wr64 : Pilot.Q91.wr 64 = UWordF.cwr 489688 30 10 370622 227038
    [f3.val, f5.val, f7.val, f13.val, f15.val, f16.val, f17.val, f23.val, f25.val, f26.val, f33.val, f35.val,
     f36.val, f38.val, f45.val, f46.val, f48.val, f54.val, f55.val, f56.val, f58.val, f64.val, f66.val, f68.val]
    [f1.val, f2.val, f8.val, f9.val, f11.val, f12.val, f18.val, f19.val, f22.val, f28.val, f29.val, f32.val,
     f39.val, f42.val, f43.val, f49.val, f52.val, f53.val, f59.val, f60.val, f62.val, f63.val, f69.val, f70.val] := rfl
theorem sg64 : UWordF.sgnB Pilot.LinT.t91 64
    [3, 5, 7, 13, 15, 16, 17, 23, 25, 26, 33, 35, 36, 38, 45, 46, 48, 54, 55, 56, 58, 64, 66, 68]
    [1, 2, 8, 9, 11, 12, 18, 19, 22, 28, 29, 32, 39, 42, 43, 49, 52, 53, 59, 60, 62, 63, 69, 70] = true := by
  decide +kernel
theorem rc64 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 64) 64 :=
  UWordF.repW (rcG sg64 (by decide)) wr64
    ⟨hf3, hf5, hf7, hf13, hf15, hf16, hf17, hf23, hf25, hf26, hf33, hf35,
     hf36, hf38, hf45, hf46, hf48, hf54, hf55, hf56, hf58, hf64, hf66, hf68, trivial⟩
    ⟨hf1, hf2, hf8, hf9, hf11, hf12, hf18, hf19, hf22, hf28, hf29, hf32,
     hf39, hf42, hf43, hf49, hf52, hf53, hf59, hf60, hf62, hf63, hf69, hf70, trivial⟩
theorem wr65 : Pilot.Q91.wr 65 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f6.val, f8.val, f14.val, f19.val, f20.val, f32.val, f34.val, f40.val, f41.val, f42.val,
     f43.val, f44.val, f47.val, f49.val, f50.val, f53.val, f59.val, f60.val, f61.val, f62.val, f67.val, f70.val]
    [f1.val, f4.val, f9.val, f10.val, f11.val, f12.val, f18.val, f21.val, f22.val, f24.val, f27.val, f28.val,
     f29.val, f30.val, f31.val, f37.val, f39.val, f51.val, f52.val, f57.val, f63.val, f65.val, f69.val, f71.val] := rfl
theorem sg65 : UWordF.sgnB Pilot.LinT.t91 65
    [0, 2, 6, 8, 14, 19, 20, 32, 34, 40, 41, 42, 43, 44, 47, 49, 50, 53, 59, 60, 61, 62, 67, 70]
    [1, 4, 9, 10, 11, 12, 18, 21, 22, 24, 27, 28, 29, 30, 31, 37, 39, 51, 52, 57, 63, 65, 69, 71] = true := by
  decide +kernel
theorem rc65 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 65) 65 :=
  UWordF.repW (rcG sg65 (by decide)) wr65
    ⟨hf0, hf2, hf6, hf8, hf14, hf19, hf20, hf32, hf34, hf40, hf41, hf42,
     hf43, hf44, hf47, hf49, hf50, hf53, hf59, hf60, hf61, hf62, hf67, hf70, trivial⟩
    ⟨hf1, hf4, hf9, hf10, hf11, hf12, hf18, hf21, hf22, hf24, hf27, hf28,
     hf29, hf30, hf31, hf37, hf39, hf51, hf52, hf57, hf63, hf65, hf69, hf71, trivial⟩
theorem wr66 : Pilot.Q91.wr 66 = UWordF.cwr 489688 30 10 370622 227038
    [f2.val, f3.val, f7.val, f8.val, f17.val, f19.val, f23.val, f25.val, f32.val, f33.val, f36.val, f42.val,
     f43.val, f45.val, f49.val, f53.val, f55.val, f56.val, f58.val, f59.val, f60.val, f62.val, f66.val, f70.val]
    [f1.val, f5.val, f9.val, f11.val, f12.val, f13.val, f15.val, f16.val, f18.val, f22.val, f26.val, f28.val,
     f29.val, f35.val, f38.val, f39.val, f46.val, f48.val, f52.val, f54.val, f63.val, f64.val, f68.val, f69.val] := rfl
theorem sg66 : UWordF.sgnB Pilot.LinT.t91 66
    [2, 3, 7, 8, 17, 19, 23, 25, 32, 33, 36, 42, 43, 45, 49, 53, 55, 56, 58, 59, 60, 62, 66, 70]
    [1, 5, 9, 11, 12, 13, 15, 16, 18, 22, 26, 28, 29, 35, 38, 39, 46, 48, 52, 54, 63, 64, 68, 69] = true := by
  decide +kernel
theorem rc66 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 66) 66 :=
  UWordF.repW (rcG sg66 (by decide)) wr66
    ⟨hf2, hf3, hf7, hf8, hf17, hf19, hf23, hf25, hf32, hf33, hf36, hf42,
     hf43, hf45, hf49, hf53, hf55, hf56, hf58, hf59, hf60, hf62, hf66, hf70, trivial⟩
    ⟨hf1, hf5, hf9, hf11, hf12, hf13, hf15, hf16, hf18, hf22, hf26, hf28,
     hf29, hf35, hf38, hf39, hf46, hf48, hf52, hf54, hf63, hf64, hf68, hf69, trivial⟩
theorem wr67 : Pilot.Q91.wr 67 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f3.val, f4.val, f5.val, f9.val, f12.val, f13.val, f16.val, f18.val, f19.val, f21.val, f34.val,
     f37.val, f50.val, f52.val, f53.val, f55.val, f58.val, f59.val, f62.val, f66.val, f67.val, f68.val, f71.val]
    [f1.val, f2.val, f6.val, f8.val, f10.val, f17.val, f25.val, f27.val, f29.val, f31.val, f33.val, f35.val,
     f36.val, f38.val, f40.val, f42.val, f44.val, f46.val, f54.val, f61.val, f63.val, f65.val, f69.val, f70.val] := rfl
theorem sg67 : UWordF.sgnB Pilot.LinT.t91 67
    [0, 3, 4, 5, 9, 12, 13, 16, 18, 19, 21, 34, 37, 50, 52, 53, 55, 58, 59, 62, 66, 67, 68, 71]
    [1, 2, 6, 8, 10, 17, 25, 27, 29, 31, 33, 35, 36, 38, 40, 42, 44, 46, 54, 61, 63, 65, 69, 70] = true := by
  decide +kernel
theorem rc67 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 67) 67 :=
  UWordF.repW (rcG sg67 (by decide)) wr67
    ⟨hf0, hf3, hf4, hf5, hf9, hf12, hf13, hf16, hf18, hf19, hf21, hf34,
     hf37, hf50, hf52, hf53, hf55, hf58, hf59, hf62, hf66, hf67, hf68, hf71, trivial⟩
    ⟨hf1, hf2, hf6, hf8, hf10, hf17, hf25, hf27, hf29, hf31, hf33, hf35,
     hf36, hf38, hf40, hf42, hf44, hf46, hf54, hf61, hf63, hf65, hf69, hf70, trivial⟩
theorem wr68 : Pilot.Q91.wr 68 = UWordF.cwr 489688 30 10 370622 227038
    [f4.val, f5.val, f7.val, f9.val, f16.val, f19.val, f20.val, f22.val, f23.val, f28.val, f30.val, f34.val,
     f37.val, f41.val, f43.val, f48.val, f49.val, f51.val, f52.val, f55.val, f62.val, f64.val, f66.val, f67.val]
    [f2.val, f8.val, f10.val, f11.val, f14.val, f15.val, f17.val, f24.val, f26.val, f31.val, f32.val, f33.val,
     f38.val, f39.val, f40.val, f45.val, f47.val, f54.val, f56.val, f57.val, f60.val, f61.val, f63.val, f69.val] := rfl
theorem sg68 : UWordF.sgnB Pilot.LinT.t91 68
    [4, 5, 7, 9, 16, 19, 20, 22, 23, 28, 30, 34, 37, 41, 43, 48, 49, 51, 52, 55, 62, 64, 66, 67]
    [2, 8, 10, 11, 14, 15, 17, 24, 26, 31, 32, 33, 38, 39, 40, 45, 47, 54, 56, 57, 60, 61, 63, 69] = true := by
  decide +kernel
theorem rc68 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 68) 68 :=
  UWordF.repW (rcG sg68 (by decide)) wr68
    ⟨hf4, hf5, hf7, hf9, hf16, hf19, hf20, hf22, hf23, hf28, hf30, hf34,
     hf37, hf41, hf43, hf48, hf49, hf51, hf52, hf55, hf62, hf64, hf66, hf67, trivial⟩
    ⟨hf2, hf8, hf10, hf11, hf14, hf15, hf17, hf24, hf26, hf31, hf32, hf33,
     hf38, hf39, hf40, hf45, hf47, hf54, hf56, hf57, hf60, hf61, hf63, hf69, trivial⟩
theorem wr69 : Pilot.Q91.wr 69 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f1.val, f3.val, f6.val, f7.val, f9.val, f11.val, f12.val, f14.val, f17.val, f18.val, f20.val,
     f22.val, f23.val, f25.val, f28.val, f29.val, f33.val, f34.val, f36.val, f39.val, f40.val, f41.val, f44.val,
     f45.val, f47.val, f50.val, f52.val, f55.val, f56.val, f58.val, f61.val, f63.val, f66.val, f67.val, f69.val]
    [f2.val, f4.val, f5.val, f8.val, f10.val, f13.val, f15.val, f16.val, f19.val, f21.val, f24.val, f26.val,
     f27.val, f30.val, f31.val, f32.val, f35.val, f37.val, f38.val, f42.val, f43.val, f46.val, f48.val, f49.val,
     f51.val, f53.val, f54.val, f57.val, f59.val, f60.val, f62.val, f64.val, f65.val, f68.val, f70.val, f71.val] := rfl
theorem sg69 : UWordF.sgnB Pilot.LinT.t91 69
    [0, 1, 3, 6, 7, 9, 11, 12, 14, 17, 18, 20, 22, 23, 25, 28, 29, 33, 34, 36, 39, 40, 41, 44,
     45, 47, 50, 52, 55, 56, 58, 61, 63, 66, 67, 69]
    [2, 4, 5, 8, 10, 13, 15, 16, 19, 21, 24, 26, 27, 30, 31, 32, 35, 37, 38, 42, 43, 46, 48, 49,
     51, 53, 54, 57, 59, 60, 62, 64, 65, 68, 70, 71] = true := by
  decide +kernel
theorem rc69 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 69) 69 :=
  UWordF.repW (rcG sg69 (by decide)) wr69
    ⟨hf0, hf1, hf3, hf6, hf7, hf9, hf11, hf12, hf14, hf17, hf18, hf20,
     hf22, hf23, hf25, hf28, hf29, hf33, hf34, hf36, hf39, hf40, hf41, hf44,
     hf45, hf47, hf50, hf52, hf55, hf56, hf58, hf61, hf63, hf66, hf67, hf69, trivial⟩
    ⟨hf2, hf4, hf5, hf8, hf10, hf13, hf15, hf16, hf19, hf21, hf24, hf26,
     hf27, hf30, hf31, hf32, hf35, hf37, hf38, hf42, hf43, hf46, hf48, hf49,
     hf51, hf53, hf54, hf57, hf59, hf60, hf62, hf64, hf65, hf68, hf70, hf71, trivial⟩
theorem wr70 : Pilot.Q91.wr 70 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f2.val, f3.val, f7.val, f8.val, f10.val, f12.val, f13.val, f17.val, f18.val, f20.val, f21.val,
     f22.val, f23.val, f28.val, f30.val, f31.val, f33.val, f38.val, f40.val, f41.val, f43.val, f48.val, f49.val,
     f50.val, f51.val, f53.val, f54.val, f58.val, f59.val, f61.val, f63.val, f64.val, f68.val, f69.val, f71.val]
    [f1.val, f4.val, f5.val, f6.val, f9.val, f11.val, f14.val, f15.val, f16.val, f19.val, f24.val, f25.val,
     f26.val, f27.val, f29.val, f32.val, f34.val, f35.val, f36.val, f37.val, f39.val, f42.val, f44.val, f45.val,
     f46.val, f47.val, f52.val, f55.val, f56.val, f57.val, f60.val, f62.val, f65.val, f66.val, f67.val, f70.val] := rfl
theorem sg70 : UWordF.sgnB Pilot.LinT.t91 70
    [0, 2, 3, 7, 8, 10, 12, 13, 17, 18, 20, 21, 22, 23, 28, 30, 31, 33, 38, 40, 41, 43, 48, 49,
     50, 51, 53, 54, 58, 59, 61, 63, 64, 68, 69, 71]
    [1, 4, 5, 6, 9, 11, 14, 15, 16, 19, 24, 25, 26, 27, 29, 32, 34, 35, 36, 37, 39, 42, 44, 45,
     46, 47, 52, 55, 56, 57, 60, 62, 65, 66, 67, 70] = true := by
  decide +kernel
theorem rc70 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 70) 70 :=
  UWordF.repW (rcG sg70 (by decide)) wr70
    ⟨hf0, hf2, hf3, hf7, hf8, hf10, hf12, hf13, hf17, hf18, hf20, hf21,
     hf22, hf23, hf28, hf30, hf31, hf33, hf38, hf40, hf41, hf43, hf48, hf49,
     hf50, hf51, hf53, hf54, hf58, hf59, hf61, hf63, hf64, hf68, hf69, hf71, trivial⟩
    ⟨hf1, hf4, hf5, hf6, hf9, hf11, hf14, hf15, hf16, hf19, hf24, hf25,
     hf26, hf27, hf29, hf32, hf34, hf35, hf36, hf37, hf39, hf42, hf44, hf45,
     hf46, hf47, hf52, hf55, hf56, hf57, hf60, hf62, hf65, hf66, hf67, hf70, trivial⟩
theorem wr71 : Pilot.Q91.wr 71 = UWordF.cwr 489688 30 10 370622 227038
    [f0.val, f3.val, f4.val, f5.val, f7.val, f12.val, f15.val, f16.val, f17.val, f18.val, f19.val, f20.val,
     f22.val, f23.val, f24.val, f26.val, f27.val, f28.val, f32.val, f33.val, f35.val, f37.val, f40.val, f41.val,
     f42.val, f46.val, f50.val, f57.val, f58.val, f60.val, f61.val, f62.val, f63.val, f65.val, f69.val, f70.val]
    [f1.val, f2.val, f6.val, f8.val, f9.val, f10.val, f11.val, f13.val, f14.val, f21.val, f25.val, f29.val,
     f30.val, f31.val, f34.val, f36.val, f38.val, f39.val, f43.val, f44.val, f45.val, f47.val, f48.val, f49.val,
     f51.val, f52.val, f53.val, f54.val, f55.val, f56.val, f59.val, f64.val, f66.val, f67.val, f68.val, f71.val] := rfl
theorem sg71 : UWordF.sgnB Pilot.LinT.t91 71
    [0, 3, 4, 5, 7, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 32, 33, 35, 37, 40, 41,
     42, 46, 50, 57, 58, 60, 61, 62, 63, 65, 69, 70]
    [1, 2, 6, 8, 9, 10, 11, 13, 14, 21, 25, 29, 30, 31, 34, 36, 38, 39, 43, 44, 45, 47, 48, 49,
     51, 52, 53, 54, 55, 56, 59, 64, 66, 67, 68, 71] = true := by
  decide +kernel
theorem rc71 : UWordF.RepC5 91 Pilot.LinT.t91 21850 1399990 Node.cap 82182 30 489688 (Pilot.Q91.wr 71) 71 :=
  UWordF.repW (rcG sg71 (by decide)) wr71
    ⟨hf0, hf3, hf4, hf5, hf7, hf12, hf15, hf16, hf17, hf18, hf19, hf20,
     hf22, hf23, hf24, hf26, hf27, hf28, hf32, hf33, hf35, hf37, hf40, hf41,
     hf42, hf46, hf50, hf57, hf58, hf60, hf61, hf62, hf63, hf65, hf69, hf70, trivial⟩
    ⟨hf1, hf2, hf6, hf8, hf9, hf10, hf11, hf13, hf14, hf21, hf25, hf29,
     hf30, hf31, hf34, hf36, hf38, hf39, hf43, hf44, hf45, hf47, hf48, hf49,
     hf51, hf52, hf53, hf54, hf55, hf56, hf59, hf64, hf66, hf67, hf68, hf71, trivial⟩
end CutSound.UW91
end
end
