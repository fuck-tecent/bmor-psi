import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K29
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K30
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K28
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x26
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x27
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x3
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd81x4
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
section
namespace CutSound.CMap77
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t77
def res : ClassQ.resB t 77 = true := LinQG77.res
def mul : ClassQ.mulB t 77 5 LinQG77.kd = true := LinQG77.mul
def pm : List (List ℕ) := [[0, 1], [14], [15], [8], [9], [4, 5], [12], [13], [10], [11], [2, 3], [6, 7]]
def wf : List (List ℕ) := [[], [0, 1], [2, 3], [4, 5], [6, 7], [8], [9], [10], [11], [12], [13], [14], [15]]
def wix : List ℕ := [1, 11, 12, 5, 6, 3, 9, 10, 7, 8, 2, 4]
def jx : List ℕ := [12, 0, 10, 5, 11, 3, 4, 8, 9, 6, 7, 1, 2]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (39, 3, 1), (1, 4, 1), (40, 1, 1), (2, 2, 1), (41, 2, 1), (42, 4, 1), (4, 3, 1), (43, 0, 1), (44, 0, 1), (6, 3, 1), (7, 1, 1), (46, 2, 1), (8, 2, 1), (47, 1, 1), (9, 4, 1), (48, 3, 1), (11, 0, 1), (50, 3, 1), (12, 4, 1), (51, 1, 1), (13, 2, 1), (14, 1, 1), (53, 4, 1), (15, 3, 1), (54, 0, 1), (55, 0, 1), (56, 4, 1), (18, 1, 1), (57, 2, 1), (19, 2, 1), (58, 1, 1), (20, 4, 1), (21, 0, 1), (22, 0, 1), (61, 3, 1), (23, 4, 1), (62, 1, 1), (63, 2, 1), (25, 1, 1), (64, 4, 1), (26, 3, 1), (65, 0, 1), (28, 3, 1), (67, 4, 1), (29, 1, 1), (68, 2, 1), (30, 2, 1), (69, 1, 1), (70, 3, 1), (32, 0, 1), (33, 0, 1), (72, 3, 1), (34, 4, 1), (35, 2, 1), (74, 2, 1), (36, 1, 1), (75, 4, 1), (37, 3, 1), (76, 0, 1)],
   [(0, 0, 1), (39, 3, 0), (1, 4, 1), (40, 1, -1), (2, 2, 0), (41, 2, 1), (42, 4, -1), (4, 3, 0), (43, 0, -1), (44, 0, 0), (6, 3, 1), (7, 1, 1), (46, 2, 0), (8, 2, -1), (47, 1, 1), (9, 4, 0), (48, 3, -1), (11, 0, 0), (50, 3, -1), (12, 4, -1), (51, 1, 0), (13, 2, -1), (14, 1, -1), (53, 4, 0), (15, 3, 1), (54, 0, 1), (55, 0, -1), (56, 4, 1), (18, 1, 0), (57, 2, 1), (19, 2, 1), (58, 1, 0), (20, 4, 1), (21, 0, -1), (22, 0, 1), (61, 3, 1), (23, 4, 0), (62, 1, -1), (63, 2, -1), (25, 1, 0), (64, 4, -1), (26, 3, -1), (65, 0, 0), (28, 3, -1), (67, 4, 0), (29, 1, 1), (68, 2, -1), (30, 2, 0), (69, 1, 1), (70, 3, 1), (32, 0, 0), (33, 0, -1), (72, 3, 0), (34, 4, -1), (35, 2, 1), (74, 2, 0), (36, 1, -1), (75, 4, 1), (37, 3, 0), (76, 0, 1)],
   [(0, 0, 0), (39, 3, -1), (1, 4, 1), (40, 1, -1), (2, 2, -1), (41, 2, 0), (42, 4, 0), (4, 3, 1), (43, 0, -1), (44, 0, -1), (6, 3, 0), (7, 1, 0), (46, 2, 1), (8, 2, -1), (47, 1, 1), (9, 4, 1), (48, 3, 0), (11, 0, 1), (50, 3, -1), (12, 4, -1), (51, 1, -1), (13, 2, 0), (14, 1, 0), (53, 4, -1), (15, 3, 1), (54, 0, 1), (55, 0, 0), (56, 4, 0), (18, 1, 1), (57, 2, 1), (19, 2, 1), (58, 1, 1), (20, 4, 0), (21, 0, 0), (22, 0, 1), (61, 3, 1), (23, 4, -1), (62, 1, 0), (63, 2, 0), (25, 1, -1), (64, 4, -1), (26, 3, -1), (65, 0, 1), (28, 3, 0), (67, 4, 1), (29, 1, 1), (68, 2, -1), (30, 2, 1), (69, 1, 0), (70, 3, 0), (32, 0, -1), (33, 0, -1), (72, 3, 1), (34, 4, 0), (35, 2, 0), (74, 2, -1), (36, 1, -1), (75, 4, 1), (37, 3, -1), (76, 0, 0)],
   [(0, 0, 1), (39, 3, 0), (1, 4, -1), (40, 1, -1), (2, 2, 0), (41, 2, 1), (42, 4, 1), (4, 3, 0), (43, 0, -1), (44, 0, 0), (6, 3, 1), (7, 1, 1), (46, 2, 0), (8, 2, -1), (47, 1, -1), (9, 4, 0), (48, 3, 1), (11, 0, 0), (50, 3, -1), (12, 4, -1), (51, 1, 0), (13, 2, 1), (14, 1, 1), (53, 4, 0), (15, 3, -1), (54, 0, -1), (55, 0, 1), (56, 4, 1), (18, 1, 0), (57, 2, -1), (19, 2, -1), (58, 1, 0), (20, 4, 1), (21, 0, 1), (22, 0, -1), (61, 3, -1), (23, 4, 0), (62, 1, 1), (63, 2, 1), (25, 1, 0), (64, 4, -1), (26, 3, -1), (65, 0, 0), (28, 3, 1), (67, 4, 0), (29, 1, -1), (68, 2, -1), (30, 2, 0), (69, 1, 1), (70, 3, 1), (32, 0, 0), (33, 0, -1), (72, 3, 0), (34, 4, 1), (35, 2, 1), (74, 2, 0), (36, 1, -1), (75, 4, -1), (37, 3, 0), (76, 0, 1)],
   [(0, 0, 0), (39, 3, 1), (1, 4, -1), (40, 1, -1), (2, 2, 1), (41, 2, 0), (42, 4, 0), (4, 3, 1), (43, 0, -1), (44, 0, 1), (6, 3, 0), (7, 1, 0), (46, 2, 1), (8, 2, -1), (47, 1, -1), (9, 4, 1), (48, 3, 0), (11, 0, 1), (50, 3, -1), (12, 4, -1), (51, 1, 1), (13, 2, 0), (14, 1, 0), (53, 4, 1), (15, 3, -1), (54, 0, -1), (55, 0, 0), (56, 4, 0), (18, 1, 1), (57, 2, -1), (19, 2, -1), (58, 1, 1), (20, 4, 0), (21, 0, 0), (22, 0, -1), (61, 3, -1), (23, 4, 1), (62, 1, 0), (63, 2, 0), (25, 1, 1), (64, 4, -1), (26, 3, -1), (65, 0, 1), (28, 3, 0), (67, 4, 1), (29, 1, -1), (68, 2, -1), (30, 2, 1), (69, 1, 0), (70, 3, 0), (32, 0, 1), (33, 0, -1), (72, 3, 1), (34, 4, 0), (35, 2, 0), (74, 2, 1), (36, 1, -1), (75, 4, -1), (37, 3, 1), (76, 0, 0)],
   [(0, 0, 1), (39, 3, 1), (1, 4, -1), (40, 1, 1), (2, 2, -1), (41, 2, -1), (42, 4, 1), (4, 3, 1), (43, 0, -1), (44, 0, -1), (6, 3, -1), (7, 1, 1), (46, 2, 1), (8, 2, -1), (47, 1, 1), (9, 4, -1), (48, 3, -1), (11, 0, 1), (50, 3, -1), (12, 4, 1), (51, 1, -1), (13, 2, -1), (14, 1, 1), (53, 4, 1), (15, 3, -1), (54, 0, 1), (55, 0, -1), (56, 4, 1), (18, 1, 1), (57, 2, -1), (19, 2, 1), (58, 1, -1), (20, 4, -1), (21, 0, 1), (22, 0, -1), (61, 3, 1), (23, 4, -1), (62, 1, -1), (63, 2, 1), (25, 1, 1), (64, 4, -1), (26, 3, 1), (65, 0, -1), (28, 3, 1), (67, 4, 1), (29, 1, -1), (68, 2, 1), (30, 2, -1), (69, 1, -1), (70, 3, 1), (32, 0, 1), (33, 0, 1), (72, 3, -1), (34, 4, -1), (35, 2, 1), (74, 2, 1), (36, 1, -1), (75, 4, 1), (37, 3, -1), (76, 0, -1)],
   [(0, 0, 1), (39, 3, 0), (1, 4, 1), (40, 1, -1), (2, 2, 0), (41, 2, -1), (42, 4, 1), (4, 3, 0), (43, 0, 1), (44, 0, 0), (6, 3, -1), (7, 1, 1), (46, 2, 0), (8, 2, 1), (47, 1, -1), (9, 4, 0), (48, 3, -1), (11, 0, 0), (50, 3, 1), (12, 4, -1), (51, 1, 0), (13, 2, -1), (14, 1, 1), (53, 4, 0), (15, 3, 1), (54, 0, -1), (55, 0, -1), (56, 4, 1), (18, 1, 0), (57, 2, 1), (19, 2, -1), (58, 1, 0), (20, 4, -1), (21, 0, 1), (22, 0, 1), (61, 3, -1), (23, 4, 0), (62, 1, -1), (63, 2, 1), (25, 1, 0), (64, 4, 1), (26, 3, -1), (65, 0, 0), (28, 3, 1), (67, 4, 0), (29, 1, 1), (68, 2, -1), (30, 2, 0), (69, 1, -1), (70, 3, 1), (32, 0, 0), (33, 0, -1), (72, 3, 0), (34, 4, -1), (35, 2, 1), (74, 2, 0), (36, 1, 1), (75, 4, -1), (37, 3, 0), (76, 0, -1)],
   [(0, 0, 0), (39, 3, 1), (1, 4, 1), (40, 1, -1), (2, 2, -1), (41, 2, 0), (42, 4, 0), (4, 3, 1), (43, 0, 1), (44, 0, -1), (6, 3, 0), (7, 1, 0), (46, 2, 1), (8, 2, 1), (47, 1, -1), (9, 4, -1), (48, 3, 0), (11, 0, 1), (50, 3, 1), (12, 4, -1), (51, 1, -1), (13, 2, 0), (14, 1, 0), (53, 4, 1), (15, 3, 1), (54, 0, -1), (55, 0, 0), (56, 4, 0), (18, 1, 1), (57, 2, 1), (19, 2, -1), (58, 1, -1), (20, 4, 0), (21, 0, 0), (22, 0, 1), (61, 3, -1), (23, 4, -1), (62, 1, 0), (63, 2, 0), (25, 1, 1), (64, 4, 1), (26, 3, -1), (65, 0, -1), (28, 3, 0), (67, 4, 1), (29, 1, 1), (68, 2, -1), (30, 2, -1), (69, 1, 0), (70, 3, 0), (32, 0, 1), (33, 0, -1), (72, 3, -1), (34, 4, 0), (35, 2, 0), (74, 2, 1), (36, 1, 1), (75, 4, -1), (37, 3, -1), (76, 0, 0)],
   [(0, 0, 1), (39, 3, 0), (1, 4, -1), (40, 1, -1), (2, 2, 0), (41, 2, -1), (42, 4, -1), (4, 3, 0), (43, 0, 1), (44, 0, 0), (6, 3, -1), (7, 1, 1), (46, 2, 0), (8, 2, 1), (47, 1, 1), (9, 4, 0), (48, 3, 1), (11, 0, 0), (50, 3, 1), (12, 4, -1), (51, 1, 0), (13, 2, 1), (14, 1, -1), (53, 4, 0), (15, 3, -1), (54, 0, 1), (55, 0, 1), (56, 4, 1), (18, 1, 0), (57, 2, -1), (19, 2, 1), (58, 1, 0), (20, 4, -1), (21, 0, -1), (22, 0, -1), (61, 3, 1), (23, 4, 0), (62, 1, 1), (63, 2, -1), (25, 1, 0), (64, 4, 1), (26, 3, -1), (65, 0, 0), (28, 3, -1), (67, 4, 0), (29, 1, -1), (68, 2, -1), (30, 2, 0), (69, 1, -1), (70, 3, 1), (32, 0, 0), (33, 0, -1), (72, 3, 0), (34, 4, 1), (35, 2, 1), (74, 2, 0), (36, 1, 1), (75, 4, 1), (37, 3, 0), (76, 0, -1)],
   [(0, 0, 0), (39, 3, -1), (1, 4, -1), (40, 1, -1), (2, 2, 1), (41, 2, 0), (42, 4, 0), (4, 3, 1), (43, 0, 1), (44, 0, 1), (6, 3, 0), (7, 1, 0), (46, 2, 1), (8, 2, 1), (47, 1, 1), (9, 4, -1), (48, 3, 0), (11, 0, 1), (50, 3, 1), (12, 4, -1), (51, 1, 1), (13, 2, 0), (14, 1, 0), (53, 4, -1), (15, 3, -1), (54, 0, 1), (55, 0, 0), (56, 4, 0), (18, 1, 1), (57, 2, -1), (19, 2, 1), (58, 1, -1), (20, 4, 0), (21, 0, 0), (22, 0, -1), (61, 3, 1), (23, 4, 1), (62, 1, 0), (63, 2, 0), (25, 1, -1), (64, 4, 1), (26, 3, -1), (65, 0, -1), (28, 3, 0), (67, 4, 1), (29, 1, -1), (68, 2, -1), (30, 2, -1), (69, 1, 0), (70, 3, 0), (32, 0, -1), (33, 0, -1), (72, 3, -1), (34, 4, 0), (35, 2, 0), (74, 2, -1), (36, 1, 1), (75, 4, 1), (37, 3, 1), (76, 0, 0)],
   [(0, 0, 1), (39, 3, -1), (1, 4, 1), (40, 1, 1), (2, 2, 1), (41, 2, -1), (42, 4, -1), (4, 3, 1), (43, 0, -1), (44, 0, 1), (6, 3, -1), (7, 1, 1), (46, 2, 1), (8, 2, -1), (47, 1, -1), (9, 4, -1), (48, 3, 1), (11, 0, 1), (50, 3, -1), (12, 4, 1), (51, 1, 1), (13, 2, 1), (14, 1, -1), (53, 4, -1), (15, 3, 1), (54, 0, -1), (55, 0, 1), (56, 4, 1), (18, 1, 1), (57, 2, 1), (19, 2, -1), (58, 1, -1), (20, 4, -1), (21, 0, -1), (22, 0, 1), (61, 3, -1), (23, 4, 1), (62, 1, 1), (63, 2, -1), (25, 1, -1), (64, 4, -1), (26, 3, 1), (65, 0, -1), (28, 3, -1), (67, 4, 1), (29, 1, 1), (68, 2, 1), (30, 2, -1), (69, 1, -1), (70, 3, 1), (32, 0, -1), (33, 0, 1), (72, 3, -1), (34, 4, 1), (35, 2, 1), (74, 2, -1), (36, 1, -1), (75, 4, -1), (37, 3, 1), (76, 0, -1)],
   [(0, 0, 1), (39, 3, -1), (1, 4, -1), (40, 1, 1), (2, 2, -1), (41, 2, 1), (42, 4, -1), (4, 3, 1), (43, 0, 1), (44, 0, -1), (6, 3, 1), (7, 1, 1), (46, 2, 1), (8, 2, 1), (47, 1, -1), (9, 4, 1), (48, 3, -1), (11, 0, 1), (50, 3, 1), (12, 4, 1), (51, 1, -1), (13, 2, -1), (14, 1, -1), (53, 4, -1), (15, 3, -1), (54, 0, -1), (55, 0, -1), (56, 4, 1), (18, 1, 1), (57, 2, -1), (19, 2, -1), (58, 1, 1), (20, 4, 1), (21, 0, -1), (22, 0, -1), (61, 3, -1), (23, 4, -1), (62, 1, -1), (63, 2, -1), (25, 1, -1), (64, 4, 1), (26, 3, 1), (65, 0, 1), (28, 3, -1), (67, 4, 1), (29, 1, -1), (68, 2, 1), (30, 2, 1), (69, 1, 1), (70, 3, 1), (32, 0, -1), (33, 0, 1), (72, 3, 1), (34, 4, -1), (35, 2, 1), (74, 2, -1), (36, 1, 1), (75, 4, -1), (37, 3, -1), (76, 0, 1)]]
theorem hJ : t.J = 12 := by decide +kernel
def tab : S1DigQ.tabB t 77 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q77.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 12, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 12, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 13, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 12) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q77.cfg hb (SegQ.bcnt 77 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 77 5 LinQG77.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 77) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 77 5 LinQG77.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG77.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap77
end
section
noncomputable section
namespace CutSound.Glue77
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig77 : contig (fun x : Pilot.SegBox Pilot.Q77.sg => x.1) (fun x => x.2.2.2.1) 300143 S1G77.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end77 : endJ (fun x : Pilot.SegBox Pilot.Q77.sg => x.1) 300143 S1G77.segs = 1653717 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len77 : S1G77.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo77w : Edge.edgeOk Pilot.Q77.seed 300143 43 = true := by
  decide +kernel
theorem hi77w : Edge.edgeOk Pilot.Q77.seed 1653717 1000004840 = true := by
  decide +kernel
theorem mx77w : Edge.edgeOk Pilot.Q77.seed 1129328 1399997 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 26600) 300143 ≤ 43 := by
  rw [show (3:ℕ) * 26600 = 79800 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G77.cover (by norm_num) lo77w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 26600) 1653717 := by
  rw [show (3:ℕ) * 26600 = 79800 by norm_num, ← Edge.edgeOk_sound S1G77.cover (by norm_num) hi77w]
  decide
theorem e_mx : 1399997 = Edge.ideal (3 * 26600) (3 * (100047 + 276395) + 2) := by
  rw [show (3:ℕ) * 26600 = 79800 by norm_num, show 3 * (100047 + 276395) + 2 = 1129328 by norm_num]
  exact Edge.edgeOk_sound S1G77.cover (by norm_num) mx77w
theorem WC77 : PWordG.WinCtx 26600 1399997 Node.cap 100047 451192 276395 2 2 300143 1653717 where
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
theorem perm77 : ((List.range CMap77.t.nc).map
    (fun x => S1DigQ.rowI 77 (CMap77.t.res.getD x 0))).Perm Pilot.Q77.us := by
  decide +kernel
theorem FC77 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q77.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 77 79800 1000000001 100047 300143 1653717 451192 20 Pilot.Q77.cfg S1G77.segs
    (Pilot.WordsP.hsOf Pilot.Q77.rs) (Pilot.S77.l25 ++ Pilot.S77.l26) where
  cfgOk := List.all_eq_true.mp S1G77.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G77.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G77.elem hx
    exact PWordSeg.bcnt64 S1G77.cover hj ⟨hb1, hb2⟩ h3 h17 S1G77.hodd S1G77.hq3 S1G77.hqL S1G77.hcap
      (S1G77.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G77.part hx hsp
  hc := contig77
  hend := end77
  len := len77
  ha := by decide
  hS := by decide
  ehl := S1G77.hl
  els := S1G77.lval
theorem T77 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q77.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 77 79800 1000000001 27 Pilot.Q77.cfg Pilot.Q77.us S1G77.segs where
  tsl := fun x hx => S1G77.tslice hx
  tOk := S1G77.tOk
end CutSound.Glue77
end
end
section
namespace CutSound.LongQ25
open Density Rank Period
def ps : List ℕ := [2, 3, 7, 11, 13, 17, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 2348346 506880 15305268 15812148 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 3 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 2348346 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 25 LogShort.wheel (rho 25) ((53134176 : ℝ) / 177905) := by
  have t := base_of_bounds (q:=25) (by decide) (by decide) (by decide) profile
    (origins (e:=547946190) (z:=1784743) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 25 = 20 by decide] at z ⊢
  exact z
def rankq := (step 25 41 11 (step 25 37 23 (step 25 31 21 (step 25 29 19 (step 25 23 12 (step 25 19 4 (step 25 17 3 (step 25 13 2 (step 25 11 16 (step 25 7 18 (step 25 3 17 (step 25 2 13 (rank0 25)))))))))))))
theorem correct : RankCorrect 25 1521251317636050 rankq := by
  have h0 := initial (q:=25) (by decide)
  have h1 := extend (p:=2) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 25 LogShort.wheel (rho 25) 1000000000 (endpointError 25 75940195925563200) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 25 411 := by
  refine ⟨(53134176 : ℝ) / 177905, endpointError 25 75940195925563200, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 25 = 20 by decide]
end CutSound.LongQ25
namespace CutSound.LongQ33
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
theorem bound : ErrorBound 33 LogShort.wheel (rho 33) ((138034720 : ℝ) / 697697) := by
  have t := base_of_bounds (q:=33) (by decide) (by decide) (by decide) profile
    (origins (e:=129407550) (z:=442067) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 33 = 20 by decide] at z ⊢
  exact z
def rankq := (step 33 41 29 (step 33 37 25 (step 33 31 16 (step 33 29 8 (step 33 23 23 (step 33 19 7 (step 33 17 2 (step 33 13 28 (step 33 7 19 (step 33 5 20 (step 33 2 17 (rank0 33))))))))))))
theorem correct : RankCorrect 33 304250263527210 rankq := by
  have h0 := initial (q:=33) (by decide)
  have h1 := extend (p:=2) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 33 LogShort.wheel (rho 33) 1000000000 (endpointError 33 82269941108586000) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 33 278 := by
  refine ⟨(138034720 : ℝ) / 697697, endpointError 33 82269941108586000, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 33 = 20 by decide]
end CutSound.LongQ33
namespace CutSound.LongQ77
open Density Rank Period
def ps : List ℕ := [2, 3, 5, 13, 17, 19, 29]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3653130 774144 26152680 26926824 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 29 1 (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3653130 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 77 LogShort.wheel (rho 77) ((974945424 : ℝ) / 6697405) := by
  have t := base_of_bounds (q:=77) (by decide) (by decide) (by decide) profile
    (origins (e:=2559231738) (z:=189773) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 77 = 60 by decide] at z ⊢
  exact z
def rankq := (step 77 41 62 (step 77 37 25 (step 77 31 5 (step 77 29 8 (step 77 23 67 (step 77 19 73 (step 77 17 68 (step 77 13 6 (step 77 5 31 (step 77 3 26 (step 77 2 39 (rank0 77))))))))))))
theorem correct : RankCorrect 77 304250263527210 rankq := by
  have h0 := initial (q:=77) (by decide)
  have h1 := extend (p:=2) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=5) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 77 LogShort.wheel (rho 77) 1000000000 (endpointError 77 270905104495456200) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 77 209 := by
  refine ⟨(974945424 : ℝ) / 6697405, endpointError 77 270905104495456200, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 77 = 60 by decide]
end CutSound.LongQ77
end
section
noncomputable section
namespace CutSound.Inst77G
def D77 : PDesc.PDesc := ⟨26600, 1399997, 100047, 451192, 276395, 2, 2, 300143, 1653717, 5, 29, 10, 28, 9, 27, 81, 26,
  2250, 596143, 496097, 396051, 296006, 195959, 95914, 596142, 496095, 396048, 296002, 195954, 95908, 280, 290⟩
theorem N77 : PDesc.NumOK D77 where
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
theorem X77 : PDesc.PCtx 77 D77 Pilot.Check95.p77 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF77 : CompG.TabFacts 77 D77.hs CMap77.t LinQG77.kd where
  res := CMap77.res
  mul := CMap77.mul
  kds := LinQG77.kds
  chk := LinQG77.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestC.orth77
  dvd := LinQG77.dvd
theorem TC77 : PWordG.TabCtx 77 CMap77.t CMap77.pm CMap77.ck Pilot.Q77.cfg where
  res := CMap77.res
  tabk := CMap77.tab
  cfgk := CMap77.cfgok
  dvd := LinQG77.dvd
  odd := by decide
theorem W77 : CompG.WordCtx 77 D77 CMap77.t LinQG77.kd CMap77.pm CMap77.ck Pilot.Q77.cfg
    (fun x : Pilot.SegBox Pilot.Q77.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 79800 1000000001 20
    S1G77.segs (Pilot.WordsP.hsOf Pilot.Q77.rs) (Pilot.S77.l25 ++ Pilot.S77.l26) where
  TF := TF77
  TC := TC77
  WC := Glue77.WC77
  C := Glue77.FC77
  hR3 := by decide
  hcap := by decide +kernel
  N := N77
theorem JF77 : CompG.JFacts D77 Pilot.Check95.p77 CMap77.t LinQG77.kd where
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
theorem htc77 : CompG.tabC Pilot.Check95.p77 = CMap77.t := by
  have h : Pilot.Check95.p77.slot = Pilot.Check95.p77.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot77 : ∀ x < Pilot.Check95.p77.t.nc, Pilot.Check95.p77.slot.getD x 0 < Pilot.Check95.p77.hs := by
  decide +kernel
theorem hJ12 : Pilot.Check95.p77.t.J = 12 := by
  decide +kernel
theorem len77 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).length = Pilot.Check95.p77.t.J := by
  have h1 : (Pilot.Check95.p77.outs o).length = 12 := rfl
  rw [h1, hJ12]
def g1112 : Pilot.CheckP.CXSg := ⟨true, false, false, false, false, false, true, false, false, false, true, true,
  false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
def g910 : Pilot.CheckP.CXSg := ⟨true, true, false, true, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
  true, true⟩
def g78 : Pilot.CheckP.CXSg := ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true,
  true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D77.hs D77.wG D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7
      (fun cu => Pilot.CheckP.bodyGT D77.hs D77.wG D77.bG D77.TW D77.wG D77.t2 D77.t3 D77.t4 D77.t5 D77.t6 D77.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 1 [] =
    (o.getD 11 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g1112 (o.getD 11 ⟨0, 0, 0, 0, 0⟩) (o.getD 12
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD (1 + 1) [] =
    (o.getD 12 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g1112 (o.getD 11 ⟨0, 0, 0, 0, 0⟩) (o.getD 12
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 3 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD (3 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 5 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7
      (fun cs => Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      false false F)) := rfl
theorem outs6 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 6 [] =
    (o.getD 9 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g910 (o.getD 9 ⟨0, 0, 0, 0, 0⟩) (o.getD 10
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs7 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD (6 + 1) [] =
    (o.getD 10 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g910 (o.getD 9 ⟨0, 0, 0, 0, 0⟩) (o.getD 10
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs8 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 8 [] =
    (o.getD 7 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs9 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD (8 + 1) [] =
    (o.getD 8 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5
      D77.m6 D77.m7 (fun cs => Pilot.CheckP.bodyCX true 0 D77.hs D77.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs10 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 10 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7
      (fun cs => Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      true false F)) := rfl
theorem outs11 (o : List Pilot.Check95.WR) : (Pilot.Check95.p77.outs o).getD 11 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7
      (fun cs => Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (o.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      true true F)) := rfl
theorem eG : (Pilot.Q77.o77.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.wG 9 D77.n D77.lm D77.p0 D77.rt 0 0 true [Pilot.Fw77.f0.val, Pilot.Fw77.f1.val],
     Pilot.WordsP.wordB D77.hs D77.wG 9 D77.n D77.lm D77.p0 D77.rt 1 0 true [Pilot.Fw77.f0.val, Pilot.Fw77.f1.val],
     Pilot.WordsP.wordB D77.hs D77.wG 9 D77.n D77.lm D77.p0 D77.rt 2 0 true [Pilot.Fw77.f0.val, Pilot.Fw77.f1.val],
     Pilot.WordsP.wordB D77.hs D77.wG 9 D77.n D77.lm D77.p0 D77.rt 3 0 true [Pilot.Fw77.f0.val, Pilot.Fw77.f1.val],
     Pilot.WordsP.wordB D77.hs D77.wG 9 D77.n D77.lm D77.p0 D77.rt 4 0 true [Pilot.Fw77.f0.val, Pilot.Fw77.f1.val]⟩ := rfl
theorem eT : (Pilot.Q77.o77.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D77.ft D77.n D77.lm 0 Pilot.Fw77.fT.val,
     Pilot.Words9.kind D77.ft D77.n D77.lm 1 Pilot.Fw77.fT.val,
     Pilot.Words9.kind D77.ft D77.n D77.lm 2 Pilot.Fw77.fT.val,
     Pilot.Words9.kind D77.ft D77.n D77.lm 3 Pilot.Fw77.fT.val,
     Pilot.Words9.kind D77.ft D77.n D77.lm 4 Pilot.Fw77.fT.val⟩ := rfl
theorem e11 : (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g1112.P0r [Pilot.Fw77.f14.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g1112.Wr [Pilot.Fw77.f14.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g1112.Rr [Pilot.Fw77.f14.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g1112.Ar [Pilot.Fw77.f14.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g1112.Mr [Pilot.Fw77.f14.val]⟩ := rfl
theorem e12 : (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g1112.P0i [Pilot.Fw77.f15.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g1112.Wi [Pilot.Fw77.f15.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g1112.Ri [Pilot.Fw77.f15.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g1112.Ai [Pilot.Fw77.f15.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g1112.Mi [Pilot.Fw77.f15.val]⟩ := rfl
theorem e5 : (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g56.P0r [Pilot.Fw77.f8.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g56.Wr [Pilot.Fw77.f8.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g56.Rr [Pilot.Fw77.f8.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g56.Ar [Pilot.Fw77.f8.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g56.Mr [Pilot.Fw77.f8.val]⟩ := rfl
theorem e6 : (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g56.P0i [Pilot.Fw77.f9.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g56.Wi [Pilot.Fw77.f9.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g56.Ri [Pilot.Fw77.f9.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g56.Ai [Pilot.Fw77.f9.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g56.Mi [Pilot.Fw77.f9.val]⟩ := rfl
theorem e3 : (Pilot.Q77.o77.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 2 true [Pilot.Fw77.f4.val, Pilot.Fw77.f5.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 2 false [Pilot.Fw77.f4.val, Pilot.Fw77.f5.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 2 false [Pilot.Fw77.f4.val, Pilot.Fw77.f5.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 2 false [Pilot.Fw77.f4.val, Pilot.Fw77.f5.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 2 false [Pilot.Fw77.f4.val, Pilot.Fw77.f5.val]⟩ := rfl
theorem e9 : (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g910.P0r [Pilot.Fw77.f12.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g910.Wr [Pilot.Fw77.f12.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g910.Rr [Pilot.Fw77.f12.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g910.Ar [Pilot.Fw77.f12.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g910.Mr [Pilot.Fw77.f12.val]⟩ := rfl
theorem e10 : (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g910.P0i [Pilot.Fw77.f13.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g910.Wi [Pilot.Fw77.f13.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g910.Ri [Pilot.Fw77.f13.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g910.Ai [Pilot.Fw77.f13.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g910.Mi [Pilot.Fw77.f13.val]⟩ := rfl
theorem e7 : (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g78.P0r [Pilot.Fw77.f10.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g78.Wr [Pilot.Fw77.f10.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g78.Rr [Pilot.Fw77.f10.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g78.Ar [Pilot.Fw77.f10.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g78.Mr [Pilot.Fw77.f10.val]⟩ := rfl
theorem e8 : (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 1 g78.P0i [Pilot.Fw77.f11.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 1 g78.Wi [Pilot.Fw77.f11.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 1 g78.Ri [Pilot.Fw77.f11.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 1 g78.Ai [Pilot.Fw77.f11.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 1 g78.Mi [Pilot.Fw77.f11.val]⟩ := rfl
theorem e2 : (Pilot.Q77.o77.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 2 false [Pilot.Fw77.f2.val, Pilot.Fw77.f3.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 2 true [Pilot.Fw77.f2.val, Pilot.Fw77.f3.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 2 true [Pilot.Fw77.f2.val, Pilot.Fw77.f3.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 2 false [Pilot.Fw77.f2.val, Pilot.Fw77.f3.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 2 true [Pilot.Fw77.f2.val, Pilot.Fw77.f3.val]⟩ := rfl
theorem e4 : (Pilot.Q77.o77.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 0 2 false [Pilot.Fw77.f6.val, Pilot.Fw77.f7.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 1 2 true [Pilot.Fw77.f6.val, Pilot.Fw77.f7.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 2 2 true [Pilot.Fw77.f6.val, Pilot.Fw77.f7.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 3 2 true [Pilot.Fw77.f6.val, Pilot.Fw77.f7.val],
     Pilot.WordsP.wordB D77.hs D77.w D77.fs D77.n D77.lm D77.p0 D77.rt 4 2 true [Pilot.Fw77.f6.val, Pilot.Fw77.f7.val]⟩ := rfl
structure Box77 : Prop where
  hG : Pilot.ChainH.cstU 5 29 596143 496097 396051 296006 195959 95914 (fun cu =>
    Pilot.CheckP.bodyGT 5 29 26 81 29 596142 496095 396048 296002 195954 95908 cu
      (Pilot.Q77.o77.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  ok1112 : ChainCXS.okOf23 true 0 5 28 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true
  okA1112 : ChainCXS.okOfA true 0 5 28 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true
  ok56 : ChainCXS.okOf23 true 0 5 28 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA true 0 5 28 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  pos3 : (Pilot.Q77.o77.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok910 : ChainCXS.okOf23 true 0 5 28 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true
  okA910 : ChainCXS.okOfA true 0 5 28 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true
  ok78 : ChainCXS.okOf23 true 0 5 28 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  okA78 : ChainCXS.okOfA true 0 5 28 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  pos2 : (Pilot.Q77.o77.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos4 : (Pilot.Q77.o77.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
theorem lit77 : S1I.TLit 81 29 ⟨596142, 496095, 396048, 296002, 195954, 95908⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link77 : ChainLink.LinkLen ⟨596143, 496097, 396051, 296006, 195959, 95914⟩ ⟨596142, 496095, 396048, 296002,
    195954, 95908⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box77) : Pilot.ChainH.cstU D77.hs D77.wG D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cu =>
    Pilot.CheckP.bodyGT D77.hs D77.wG D77.bG D77.TW D77.wG D77.t2 D77.t3 D77.t4 D77.t5 D77.t6 D77.t7 cu
      (Pilot.Q77.o77.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem k1112 (B : Box77) : ChainCXS.okOf23 true 0 D77.hs D77.w g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok1112
theorem kA1112 (B : Box77) : ChainCXS.okOfA true 0 D77.hs D77.w g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA1112
theorem b1112 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D77.hs D77.w cs g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 g1112
    (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩)).trans (k1112 B)
theorem bA1112 (B : Box77) : Pilot.CheckP.bodyCX47 true 0 D77.hs D77.w cs0 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D77.hs D77.w cs0 g1112 (Pilot.Q77.o77.getD 11 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 12 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA1112 B)
theorem k56 (B : Box77) : ChainCXS.okOf23 true 0 D77.hs D77.w g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box77) : ChainCXS.okOfA true 0 D77.hs D77.w g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
theorem b56 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D77.hs D77.w cs g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 g56
    (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩)).trans (k56 B)
theorem bA56 (B : Box77) : Pilot.CheckP.bodyCX47 true 0 D77.hs D77.w cs0 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D77.hs D77.w cs0 g56 (Pilot.Q77.o77.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA56 B)
theorem x3 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (Pilot.Q77.o77.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 true
    (Pilot.Q77.o77.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans B.pos3
theorem k910 (B : Box77) : ChainCXS.okOf23 true 0 D77.hs D77.w g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok910
theorem kA910 (B : Box77) : ChainCXS.okOfA true 0 D77.hs D77.w g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA910
theorem b910 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D77.hs D77.w cs g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 g910
    (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩)).trans (k910 B)
theorem bA910 (B : Box77) : Pilot.CheckP.bodyCX47 true 0 D77.hs D77.w cs0 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D77.hs D77.w cs0 g910 (Pilot.Q77.o77.getD 9 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 10 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA910 B)
theorem k78 (B : Box77) : ChainCXS.okOf23 true 0 D77.hs D77.w g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok78
theorem kA78 (B : Box77) : ChainCXS.okOfA true 0 D77.hs D77.w g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA78
theorem b78 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 true 0 D77.hs D77.w cs g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (EisG.box23_okE D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 g78
    (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩)).trans (k78 B)
theorem bA78 (B : Box77) : Pilot.CheckP.bodyCX47 true 0 D77.hs D77.w cs0 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (EisG.okA_eqE D77.hs D77.w cs0 g78 (Pilot.Q77.o77.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q77.o77.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA78 B)
theorem x2 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (Pilot.Q77.o77.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 true
    (Pilot.Q77.o77.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem x4 (B : Box77) : Pilot.ChainH.cstS D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D77.hs D77.w cs true (Pilot.Q77.o77.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D77.hs D77.w D77.m2 D77.m3 D77.m4 D77.m5 D77.m6 D77.m7 true
    (Pilot.Q77.o77.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans B.pos4
set_option maxHeartbeats 1000000 in
theorem g77 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    0 ∧
    CompG.GInfo 77 D77 CMap77.t LinQG77.kd W77.TF :=
  Comp2G.g_ok2 (o := Pilot.Q77.o77) (us := Pilot.Q77.us) (fs0 := 9) (i0 := 0) (i1 := 1) (pre0 := 0) (pre1 := 145)
    (F0 := Pilot.Fw77.f0.val) (F1 := Pilot.Fw77.f1.val) (FT := Pilot.Fw77.fT.val) W77 X77 JF77 Glue77.T77 Glue77.perm77
    (by decide +kernel) (outs0 Pilot.Q77.o77) eG eT rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Pilot.Fw77.f0.property Pilot.Fw77.f1.property (by decide +kernel) Pilot.Fw77.fT.property lit77 link77 (hG B)
set_option maxHeartbeats 1000000 in
theorem p12 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    1 ∧
    CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF) (1 + 1) :=
  EisG.eis_ok (o := Pilot.Q77.o77) (j := 1) (e := 11) (e' := 12) (g := g1112) W77 X77 JF77 (g77 B).2
    (outs1 Pilot.Q77.o77) (outs2 Pilot.Q77.o77)
    (EisG.crep_of W77 (j := 1) (i := 14) (pre := 1970) (F := Pilot.Fw77.f14.val) e11 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f14.property)
    (EisG.crep_of W77 (j := 1 + 1) (i := 15) (pre := 2110) (F := Pilot.Fw77.f15.val) e12 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f15.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b1112 B) (bA1112 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem p34 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    3 ∧
    CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF) (3 + 1) :=
  EisG.eis_ok (o := Pilot.Q77.o77) (j := 3) (e := 5) (e' := 6) (g := g56) W77 X77 JF77 (g77 B).2
    (outs3 Pilot.Q77.o77) (outs4 Pilot.Q77.o77)
    (EisG.crep_of W77 (j := 3) (i := 8) (pre := 1130) (F := Pilot.Fw77.f8.val) e5 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f8.property)
    (EisG.crep_of W77 (j := 3 + 1) (i := 9) (pre := 1270) (F := Pilot.Fw77.f9.val) e6 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f9.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b56 B) (bA56 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem r5 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    5 :=
  EisG.real_okN (o := Pilot.Q77.o77) (j := 5) (e := 3) (s0 := true) (sw := false) (sr := false) (sa := false) (sm := false)
    (negPW := true) W77 X77 JF77 (g77 B).2 (outs5 Pilot.Q77.o77)
    (Comp2G.crep_of2 W77 (j := 5) (i1 := 4) (i2 := 5) (pre1 := 570) (pre2 := 710) (F1 := Pilot.Fw77.f4.val)
      (F2 := Pilot.Fw77.f5.val) e3 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f4.property
      Pilot.Fw77.f5.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x3 B) rfl
set_option maxHeartbeats 1000000 in
theorem p67 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    6 ∧
    CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF) (6 + 1) :=
  EisG.eis_ok (o := Pilot.Q77.o77) (j := 6) (e := 9) (e' := 10) (g := g910) W77 X77 JF77 (g77 B).2
    (outs6 Pilot.Q77.o77) (outs7 Pilot.Q77.o77)
    (EisG.crep_of W77 (j := 6) (i := 12) (pre := 1690) (F := Pilot.Fw77.f12.val) e9 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f12.property)
    (EisG.crep_of W77 (j := 6 + 1) (i := 13) (pre := 1830) (F := Pilot.Fw77.f13.val) e10 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f13.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b910 B) (bA910 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem p89 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    8 ∧
    CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF) (8 + 1) :=
  EisG.eis_ok (o := Pilot.Q77.o77) (j := 8) (e := 7) (e' := 8) (g := g78) W77 X77 JF77 (g77 B).2
    (outs8 Pilot.Q77.o77) (outs9 Pilot.Q77.o77)
    (EisG.crep_of W77 (j := 8) (i := 10) (pre := 1410) (F := Pilot.Fw77.f10.val) e7 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f10.property)
    (EisG.crep_of W77 (j := 8 + 1) (i := 11) (pre := 1550) (F := Pilot.Fw77.f11.val) e8 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f11.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (b78 B) (bA78 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem r10 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    10 :=
  EisG.real_okN (o := Pilot.Q77.o77) (j := 10) (e := 2) (s0 := false) (sw := true) (sr := true) (sa := false) (sm := true)
    (negPW := true) W77 X77 JF77 (g77 B).2 (outs10 Pilot.Q77.o77)
    (Comp2G.crep_of2 W77 (j := 10) (i1 := 2) (i2 := 3) (pre1 := 290) (pre2 := 430) (F1 := Pilot.Fw77.f2.val)
      (F2 := Pilot.Fw77.f3.val) e2 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f2.property
      Pilot.Fw77.f3.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem r11 (B : Box77) : CompG.CompOK Pilot.Check95.p77 Pilot.Q77.o77 (CompG.dT 77 D77 CMap77.t LinQG77.kd W77.TF)
    11 :=
  EisG.real_okN (o := Pilot.Q77.o77) (j := 11) (e := 4) (s0 := false) (sw := true) (sr := true) (sa := true) (sm := true)
    (negPW := true) W77 X77 JF77 (g77 B).2 (outs11 Pilot.Q77.o77)
    (Comp2G.crep_of2 W77 (j := 11) (i1 := 6) (i2 := 7) (pre1 := 850) (pre2 := 990) (F1 := Pilot.Fw77.f6.val)
      (F2 := Pilot.Fw77.f7.val) e4 (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw77.f6.property
      Pilot.Fw77.f7.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x4 B) rfl
theorem lowCert77_of (hN : BridgeP.NodeSoundP Pilot.Check95.p77 Pilot.Q77.o77 209) (B : Box77) : LowCert 77 := by
  refine CompG.lowCert_of X77 N77 W77.TF htc77 W77.WC (by decide) LongQ77.longCert hN hslot77
    (len77 Pilot.Q77.o77) ?_
  intro j hj
  rw [hJ12] at hj
  interval_cases j
  · exact (g77 B).1
  · exact (p12 B).1
  · exact (p12 B).2
  · exact (p34 B).1
  · exact (p34 B).2
  · exact (r5 B)
  · exact (p67 B).1
  · exact (p67 B).2
  · exact (p89 B).1
  · exact (p89 B).2
  · exact (r10 B)
  · exact (r11 B)
theorem lowCert77 {Kc KA : ℕ} (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t77.J,
        NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k j)
    (B : Box77) : LowCert 77 :=
  lowCert77_of (Inst77R1.nodeSound77_r C hrec) B
end CutSound.Inst77G
end
end
section
noncomputable section
namespace CutSound.SplitRecC
section C2
variable {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem c2r_vR (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyC2r eis tau h w cs g re im (fun _ a => a) = SplitRec.vR eis tau h w cs g re im := by
  simp only [SplitRec.vR, Pilot.ChainS.bodyC2r, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2r, Pilot.ChainS.combV,
    Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, Pilot.ChainS.bodyPG, Pilot.ChainS.formsR,
    ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem c2i_vI (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyC2i eis tau h w cs g re im (fun _ a => a) = SplitRec.vI eis tau h w cs g re im := by
  first
    | (simp only [SplitRec.vI, Pilot.ChainS.bodyC2i, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2i,
        Pilot.ChainS.combV, Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, Pilot.ChainS.bodyPG,
        Pilot.ChainS.formsR, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]; done)
    | (cases eis <;> simp only [SplitRec.vI, Pilot.ChainS.bodyC2i, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2i,
        Pilot.ChainS.combV, Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, Pilot.ChainS.bodyPG,
        Pilot.ChainS.formsR, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_true, cond_false])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2r_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC2r eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyC2r eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyC2r, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2r, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2i_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC2i eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyC2i eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyC2i, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2i, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
end C2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c2r_read {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2r eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a]) X0 [a])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) (hX : X0 < 2^E) :
    Pilot.CheckP.fldAt E K v =
      SplitRec.vR eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im := by
  have e1 := ((hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC2r_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyC2r_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e1 (by rw [hN, List.length_singleton, Nat.one_mul])
  have hY := SplitG.fitW_lt (ChainCXS.band_split hok).2 _ (List.mem_singleton_self _)
  rw [e1, hok, SplitG.fldAt_recB2 hX hY]
  exact c2r_vR ht h w _ g re im
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c2i_read {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2i eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a]) X0 [a])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) (hX : X0 < 2^E) :
    Pilot.CheckP.fldAt E K v =
      SplitRec.vI eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im := by
  have e1 := ((hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC2i_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyC2i_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e1 (by rw [hN, List.length_singleton, Nat.one_mul])
  have hY := SplitG.fitW_lt (ChainCXS.band_split hok).2 _ (List.mem_singleton_self _)
  rw [e1, hok, SplitG.fldAt_recB2 hX hY]
  exact c2i_vI ht h w _ g re im
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recCXt {v2 v3 v4 v5 v67 N2 N3 N4 N5 N67 YR YI E2x E3 E4 K4 b40 b41 E5 K5 b50 b51 E67
    h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau : ℕ}
    {C2 C3 C4 C5 C67 CS6 : List ℕ} {eis : Bool} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hYR : YR = SplitRec.vR eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hYI : YI = SplitRec.vI eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.withChk E2x true
      (Pilot.CheckP.extW lb hs ww nW C2 (Pilot.CheckP.bias2 cs [YR, YI]))))
    (h3 : v3 = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3 eis tau h w cs g re im
      YR YI (fun ok re3 im3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [re3, im3]))))
    (h4 : v4 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4 eis tau h cs w YR YI
      (fun re4 im4 wr4 wi4 => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [wr4, wi4])
        (Pilot.CheckP.extW lb hs ww nW C4 [re4, im4]) [wr4, wi4])))
    (h5 : v5 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5 eis tau h w cs g re im
      (Pilot.CheckP.fldAt b40 K4 v4) (Pilot.CheckP.fldAt b41 K4 v4)
      (fun ok re5 im5 => Pilot.natStrict (re5 &&& cs.mh7) (fun r5h => Pilot.natStrict (im5 &&& cs.mh7) (fun i5h =>
        Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [r5h, i5h])
          (Pilot.CheckP.extW lb hs ww nW C5 [re5, im5]) [r5h, i5h])))))
    (h67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC67 eis tau h cs w
      YR YI (Pilot.CheckP.fldAt b40 K4 v4)
      (Pilot.CheckP.fldAt b41 K4 v4) (Pilot.CheckP.fldAt b50 K5 v5) (Pilot.CheckP.fldAt b51 K5 v5)
      (fun F => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 F))))
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (k3 : Pilot.CheckP.ckTop N3 v3 = true)
    (k4 : Pilot.CheckP.ckTop N4 v4 = true) (k5 : Pilot.CheckP.ckTop N5 v5 = true)
    (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (n2 : N2 = E2x) (n3 : N3 = E3) (n4 : N4 = E4 + 2 * K4) (e40 : b40 = E4 + 0 * K4)
    (e41 : b41 = E4 + 1 * K4) (n5 : N5 = E5 + 2 * K5) (e50 : b50 = E5 + 0 * K5) (e51 : b51 = E5 + 1 * K5)
    (n67 : N67 = E67) (h3w : 3 * ww ≤ 128) (hE2 : (lb * nW + 256 * hs) * 2 ≤ E2x)
    (hE3 : (lb * nW + 256 * hs) * 2 ≤ E3) (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4)
    (hE5 : (lb * nW + 256 * hs) * 2 ≤ E5) (hE67 : (lb * nW + 256 * hs) * 4 ≤ E67)
    (hC2 : C2 = [CS6.getD 0 0, CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0, CS6.getD 1 0])
    (hC4 : C4 = [CS6.getD 2 0, CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 4 0, CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
        2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 0 0)) ∧
    (∃ C, C2.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 1 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 2 0)) ∧
    (∃ C, C3.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 3 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 4 0)) ∧
    (∃ C, C4.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 5 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 6 0)) ∧
    (∃ C, C5.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 7 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) ∧
    (∃ C, C67.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 2 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C67.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 3 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) := by
  subst hC2 hC3 hC4 hC5 hC67
  subst hYR hYI
  have hOB : SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im
      (fun _ F => Pilot.CheckP.bias2 cs F))).trans (SplitRec.cx_out ht h w _ g re im)
  have e2 := h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  rw [SplitRec.bias2_two, SplitRec.L2_ms2, SplitRec.L2_mh2] at e2
  have f2 := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD i 0) e2
    (by rw [← n2]; exact k2) hE2 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 0 (by norm_num)).1, (htop 0 (by norm_num)).2])
  have e3 := ((h3.trans (SplitG.cstL3_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.bodyC3_L3 ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans (SplitG.bodyC3_cps ht h w _ g re im _ _ _)
  have f3 := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 2) 0) e3
    (by rw [← n3]; exact k3) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 1 (by norm_num)).1, (htop 1 (by norm_num)).2])
  have e4 := ((h4.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.chainC4_L45 eis tau h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (SplitRec.chainC4_cps ht h _ w _ _ _)
  obtain ⟨rb4, f4⟩ := SplitRec.fieldsB (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 4) 0)
    e4 k4 (n4.trans rfl) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 2 (by norm_num)).1, (htop 2 (by norm_num)).2])
  have rW0 := rb4 0 (by norm_num : 0 < 2)
  have rW1 := rb4 1 (by norm_num : 1 < 2)
  rw [← e40, SplitRec.gd0] at rW0
  rw [← e41, SplitRec.gd1] at rW1
  rw [rW0, rW1] at h5
  have e5 := ((h5.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.bodyC5_L45 ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans (SplitG.bodyC5_cps ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, SplitRec.L45_mh7] at e5
  obtain ⟨rb5, f5⟩ := SplitRec.fieldsB (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 6) 0)
    e5 k5 (n5.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 3 (by norm_num)).1, (htop 3 (by norm_num)).2])
  have rR0 := rb5 0 (by norm_num : 0 < 2)
  have rR1 := rb5 1 (by norm_num : 1 < 2)
  rw [← e50, SplitRec.gd0] at rR0
  rw [← e51, SplitRec.gd1] at rR1
  rw [rW0, rW1, rR0, rR1] at h67
  have e67 := ((h67.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.chainC67_L67 eis tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _ _)).trans
    (SplitRec.chainC67_cps ht h _ w _ _ _ _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 8) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl (SplitRec.len67 ht h _ w _ _ _ _ _ _)
    (fun i _ => by
      rw [hOB]
      rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 4 (by norm_num)).1, (htop 4 (by norm_num)).2, (htop 5 (by norm_num)).1,
        (htop 5 (by norm_num)).2])
  exact ⟨f2 0 (by norm_num), f2 1 (by norm_num), f3 0 (by norm_num), f3 1 (by norm_num), f4 0 (by norm_num),
    f4 1 (by norm_num), f5 0 (by norm_num), f5 1 (by norm_num), f67 0 (by norm_num), f67 1 (by norm_num),
    f67 2 (by norm_num), f67 3 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recCS {vR2 vI2 v2 v3 v4 v5 v67 NR NI N2 N3 N4 N5 N67 ER KR XR EI KI XI E2x E3 E4 K4 b40 b41 E5 K5 b50 b51
    E67 h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau : ℕ}
    {C2 C3 C4 C5 C67 CS6 : List ℕ} {eis : Bool} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hR : vR2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2r eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 ER KR (ok && Pilot.ChainS.fitW KR [a]) XR [a])))
    (hI : vI2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2i eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 EI KI (ok && Pilot.ChainS.fitW KI [a]) XI [a])))
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.withChk E2x true
      (Pilot.CheckP.extW lb hs ww nW C2 (Pilot.CheckP.bias2 cs [Pilot.CheckP.fldAt ER KR vR2,
        Pilot.CheckP.fldAt EI KI vI2]))))
    (h3 : v3 = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3 eis tau h w cs g re im
      (Pilot.CheckP.fldAt ER KR vR2) (Pilot.CheckP.fldAt EI KI vI2)
      (fun ok re3 im3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [re3, im3]))))
    (h4 : v4 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4 eis tau h cs w
      (Pilot.CheckP.fldAt ER KR vR2) (Pilot.CheckP.fldAt EI KI vI2)
      (fun re4 im4 wr4 wi4 => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [wr4, wi4])
        (Pilot.CheckP.extW lb hs ww nW C4 [re4, im4]) [wr4, wi4])))
    (h5 : v5 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5 eis tau h w cs g re im
      (Pilot.CheckP.fldAt b40 K4 v4) (Pilot.CheckP.fldAt b41 K4 v4)
      (fun ok re5 im5 => Pilot.natStrict (re5 &&& cs.mh7) (fun r5h => Pilot.natStrict (im5 &&& cs.mh7) (fun i5h =>
        Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [r5h, i5h])
          (Pilot.CheckP.extW lb hs ww nW C5 [re5, im5]) [r5h, i5h])))))
    (h67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC67 eis tau h cs w
      (Pilot.CheckP.fldAt ER KR vR2) (Pilot.CheckP.fldAt EI KI vI2) (Pilot.CheckP.fldAt b40 K4 v4)
      (Pilot.CheckP.fldAt b41 K4 v4) (Pilot.CheckP.fldAt b50 K5 v5) (Pilot.CheckP.fldAt b51 K5 v5)
      (fun F => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 F))))
    (kR : Pilot.CheckP.ckTop NR vR2 = true) (kI : Pilot.CheckP.ckTop NI vI2 = true)
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (k3 : Pilot.CheckP.ckTop N3 v3 = true)
    (k4 : Pilot.CheckP.ckTop N4 v4 = true) (k5 : Pilot.CheckP.ckTop N5 v5 = true)
    (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (nR : NR = ER + KR) (xR : XR < 2^ER) (nI : NI = EI + KI) (xI : XI < 2^EI)
    (n2 : N2 = E2x) (n3 : N3 = E3) (n4 : N4 = E4 + 2 * K4) (e40 : b40 = E4 + 0 * K4)
    (e41 : b41 = E4 + 1 * K4) (n5 : N5 = E5 + 2 * K5) (e50 : b50 = E5 + 0 * K5) (e51 : b51 = E5 + 1 * K5)
    (n67 : N67 = E67) (h3w : 3 * ww ≤ 128) (hE2 : (lb * nW + 256 * hs) * 2 ≤ E2x)
    (hE3 : (lb * nW + 256 * hs) * 2 ≤ E3) (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4)
    (hE5 : (lb * nW + 256 * hs) * 2 ≤ E5) (hE67 : (lb * nW + 256 * hs) * 4 ≤ E67)
    (hC2 : C2 = [CS6.getD 0 0, CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0, CS6.getD 1 0])
    (hC4 : C4 = [CS6.getD 2 0, CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 4 0, CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
        2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 0 0)) ∧
    (∃ C, C2.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 1 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 2 0)) ∧
    (∃ C, C3.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 3 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 4 0)) ∧
    (∃ C, C4.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 5 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 6 0)) ∧
    (∃ C, C5.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 7 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) ∧
    (∃ C, C67.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 2 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C67.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 3 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) :=
  recCXt ht (c2r_read ht hR kR nR xR) (c2i_read ht hI kI nI xI) h2 h3 h4 h5 h67 k2 k3 k4 k5 k67 n2 n3 n4 e40 e41
    n5 e50 e51 n67 h3w hE2 hE3 hE4 hE5 hE67 hC2 hC3 hC4 hC5 hC67 htop
end CutSound.SplitRecC
end
end
section
noncomputable section
namespace CutSound.SplitRec77
theorem tJ : Pilot.Check95.p77.t.J = 12 := by decide
theorem enW : Pilot.Nd77.pP.nW = 61255 := rfl
theorem ehs : Pilot.Check95.p77.hs = 5 := rfl
theorem ob0 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 0 [] = (Pilot.Q77.wr 1).A ::
    SplitRec.obG 5 29 26 81 29 596142 496095 396048 296002 195954 95908 596143 496097 396051 296006 195959 95914
      (Pilot.Q77.wr 1) (Pilot.Q77.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 1 [] = (Pilot.Q77.wr 11).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12)) := rfl
theorem ob2 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 2 [] = (Pilot.Q77.wr 12).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12)) := rfl
theorem ob3 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 3 [] = (Pilot.Q77.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false,
        false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6)) := rfl
theorem ob4 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 4 [] = (Pilot.Q77.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false,
        false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 5 [] = (Pilot.Q77.wr 3).A ::
    SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true false false (Pilot.Q77.wr 3) := rfl
theorem ob6 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 6 [] = (Pilot.Q77.wr 9).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false,
        false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10)) := rfl
theorem ob7 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 7 [] = (Pilot.Q77.wr 10).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false,
        false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10)) := rfl
theorem ob8 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 8 [] = (Pilot.Q77.wr 7).A ::
    Pilot.NodesPK.evenL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false,
        true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8)) := rfl
theorem ob9 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 9 [] = (Pilot.Q77.wr 8).A ::
    Pilot.NodesPK.oddL (SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false,
        true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8)) := rfl
theorem ob10 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 10 [] = (Pilot.Q77.wr 2).A ::
    SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true true false (Pilot.Q77.wr 2) := rfl
theorem ob11 : (Pilot.Check95.p77.outs Pilot.Q77.o77).getD 11 [] = (Pilot.Q77.wr 4).A ::
    SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true true true (Pilot.Q77.wr 4) := rfl
theorem gx (i : ℕ) : Pilot.Nd77.XsP.getD i 0 = [Pilot.Nd77.xGra.val, Pilot.Nd77.xGrb.val, Pilot.Nd77.xR1av.val,
    Pilot.Nd77.xR1b.val, Pilot.Nd77.xR2av.val, Pilot.Nd77.xR2b.val, Pilot.Nd77.xR3av.val, Pilot.Nd77.xR3b.val,
    Pilot.Nd77.xC4L2x.val, Pilot.Nd77.xC4L3.val, Pilot.Nd77.xC4L4v.val, Pilot.Nd77.xC4L5v.val,
    Pilot.Nd77.xC4L67.val, Pilot.Nd77.xC5L2x.val, Pilot.Nd77.xC5L3.val, Pilot.Nd77.xC5L4v.val,
    Pilot.Nd77.xC5L5v.val, Pilot.Nd77.xC5L67.val, Pilot.Nd77.xC6L2x.val, Pilot.Nd77.xC6L3.val,
    Pilot.Nd77.xC6L4v.val, Pilot.Nd77.xC6L5v.val, Pilot.Nd77.xC6L67.val, Pilot.Nd77.xC7L2x.val,
    Pilot.Nd77.xC7L3.val, Pilot.Nd77.xC7L4v.val, Pilot.Nd77.xC7L5v.val, Pilot.Nd77.xC7L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd77.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd77.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd77.pP Pilot.Nd77.XsP k j = Pilot.NodesU.fld (280 * 61255 + 256 * 5) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd77.pP.E1 b (Pilot.Nd77.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd77.pP.E1 = 280 * 61255 + 256 * 5 from rfl]
theorem top77 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) {j L : ℕ} (hj : j < 12)
    (hL : Pilot.Check95.p77.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p77 Pilot.Q77.o77 j (i + 2) < 2 ^ (L * (Pilot.Nd77.pP.cs.getD i 0 + 61255)) := by
  have hj' : j < Pilot.LinT.t77.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj12 : j < 12) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (280 * 61255 + 256 * 5) i v = NdRecG.recC 280 5 28 61255 Cc c X)
    (hc : c = Pilot.Nd77.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p77 Pilot.Q77.o77 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd77.pP Pilot.Nd77.XsP k j = Pilot.NodesU.fld (280 * 61255 + 256 * 5) i v) :
    NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k j := by
  have hj' : j < Pilot.LinT.t77.J := by
    rw [← C.ht, tJ]
    exact hj12
  have hlb : Pilot.Check95.p77.lb.getD j 0 = 280 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p77.w.getD j 0 = 28 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd77.pP.lay.getD j (0, 0) = (Pilot.Check95.p77.hs * 28, 28) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 280) (w := 28) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (290 * 61255 + 256 * 5) i v = NdRecG.recC 290 5 29 61255 Cc c X)
    (hc : c = Pilot.Nd77.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p77 Pilot.Q77.o77 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd77.pP Pilot.Nd77.XsP k 0 =
      Pilot.NodesPK.reG 290 280 5 29 61255 16 (Pilot.NodesU.fld (290 * 61255 + 256 * 5) i v)) :
    NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 290) (L2 := 280) (wG := 29) (dd := 16) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd77.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p77 Pilot.Q77.o77 0 (i + 2)) :
    Pilot.NodesPK.reG 290 280 5 29 61255 16 (NdRecG.recC 290 5 29 61255 Cc (Pilot.Nd77.pP.cs.getD i 0) X) <
      2 ^ (280 * 61255 + 256 * 5) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 290) (L2 := 280) (wG := 29) (dd := 16) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 5 29 26 81 29 596142 496095 396048 296002 195954 95908 596143 496097 396051
      296006 195959 95914 (Pilot.Q77.wr 1) (Pilot.Q77.wr 0)).getD i 0 <
      2 ^ (290 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)) := fun i hi => by
    have h := top77 C hl (j := 0) (L := 290) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRec.recG (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xGa.property
    Pilot.Nd77.xGb.property Pilot.Nd77.kGa Pilot.Nd77.kGb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl htop
  have hlA : ∀ j < 2, Pilot.NodesPK.reG 290 280 5 29 61255 16
      (Pilot.NodesU.fld (290 * 61255 + 256 * 5) j (Pilot.CheckP.fldAt 0 35530460 Pilot.Nd77.xGa.val)) <
      2 ^ (280 * 61255 + 256 * 5) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g2
      rw [he]
      exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
    · obtain ⟨Cc, hC, he⟩ := g3
      rw [he]
      exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlB : ∀ j < 4, Pilot.NodesPK.reG 290 280 5 29 61255 16
      (Pilot.NodesU.fld (290 * 61255 + 256 * 5) j Pilot.Nd77.xGb.val) < 2 ^ (280 * 61255 + 256 * 5) := by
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
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd77.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 0 1 rfl ((gx 0).trans Pilot.Nd77.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 1 0 rfl ((gx 1).trans Pilot.Nd77.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 1 1 rfl ((gx 1).trans Pilot.Nd77.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 1 2 rfl ((gx 1).trans Pilot.Nd77.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 1 3 rfl ((gx 1).trans Pilot.Nd77.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec10 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 10 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true true false
      (Pilot.Q77.wr 2)).getD i 0 < 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)) := fun i hi => by
    have h := top77 C hl (j := 10) (L := 280) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob10] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xR1a.property
    Pilot.Nd77.xR1b.property Pilot.Nd77.kR1a Pilot.Nd77.kR1b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob10 0).symm
      (hK 2 10 2 0 rfl ((gx 2).trans Pilot.Nd77.xR1av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob10 1).symm
      (hK 3 10 2 1 rfl ((gx 2).trans Pilot.Nd77.xR1av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob10 2).symm
      (hK 4 10 3 0 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob10 3).symm
      (hK 5 10 3 1 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob10 4).symm
      (hK 6 10 3 2 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob10 5).symm
      (hK 7 10 3 3 rfl (gx 3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec5 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 5 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true false false
      (Pilot.Q77.wr 3)).getD i 0 < 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)) := fun i hi => by
    have h := top77 C hl (j := 5) (L := 280) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob5] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xR2a.property
    Pilot.Nd77.xR2b.property Pilot.Nd77.kR2a Pilot.Nd77.kR2b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob5 0).symm
      (hK 2 5 4 0 rfl ((gx 4).trans Pilot.Nd77.xR2av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob5 1).symm
      (hK 3 5 4 1 rfl ((gx 4).trans Pilot.Nd77.xR2av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob5 2).symm
      (hK 4 5 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob5 3).symm
      (hK 5 5 5 1 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob5 4).symm
      (hK 6 5 5 2 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob5 5).symm
      (hK 7 5 5 3 rfl (gx 5))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec11 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 11 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 5 28 596143 496097 396051 296006 195959 95914 true true true
      (Pilot.Q77.wr 4)).getD i 0 < 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)) := fun i hi => by
    have h := top77 C hl (j := 11) (L := 280) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob11] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRec.recR (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xR3a.property
    Pilot.Nd77.xR3b.property Pilot.Nd77.kR3a Pilot.Nd77.kR3b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob11 0).symm
      (hK 2 11 6 0 rfl ((gx 6).trans Pilot.Nd77.xR3av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob11 1).symm
      (hK 3 11 6 1 rfl ((gx 6).trans Pilot.Nd77.xR3av.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob11 2).symm
      (hK 4 11 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob11 3).symm
      (hK 5 11 7 1 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob11 4).symm
      (hK 6 11 7 2 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob11 5).symm
      (hK 7 11 7 3 rfl (gx 7))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec12 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 1 ∧
      NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 2 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false,
        true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12))
    (B := fun i => 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)))
    (fun i hi => by
      have h := top77 C hl (j := 1) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob1] at h
      exact h)
    (fun i hi => by
      have h := top77 C hl (j := 2) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecC.recCS SplitRecCB.te0
    (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xC7C2r.property Pilot.Nd77.xC7C2i.property
    Pilot.Nd77.xC7L2x.property Pilot.Nd77.xC7L3.property Pilot.Nd77.xC7L4.property Pilot.Nd77.xC7L5.property
    Pilot.Nd77.xC7L67.property Pilot.Nd77.kC7C2r Pilot.Nd77.kC7C2i Pilot.Nd77.kC7L2x Pilot.Nd77.kC7L3
    Pilot.Nd77.kC7L4 Pilot.Nd77.kC7L5 Pilot.Nd77.kC7L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob1 0)
      (hK 2 1 23 0 rfl (gx 23)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob2 0)
      (hK 2 2 23 1 rfl (gx 23))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob1 1)
      (hK 3 1 24 0 rfl (gx 24)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob2 1)
      (hK 3 2 24 1 rfl (gx 24))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob1 2)
      (hK 4 1 25 0 rfl ((gx 25).trans Pilot.Nd77.xC7L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob2 2)
      (hK 4 2 25 1 rfl ((gx 25).trans Pilot.Nd77.xC7L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob1 3)
      (hK 5 1 26 0 rfl ((gx 26).trans Pilot.Nd77.xC7L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob2 3)
      (hK 5 2 26 1 rfl ((gx 26).trans Pilot.Nd77.xC7L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob1 4)
      (hK 6 1 27 0 rfl (gx 27)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob2 4)
      (hK 6 2 27 1 rfl (gx 27))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob1 5)
      (hK 7 1 27 2 rfl (gx 27)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob2 5)
      (hK 7 2 27 3 rfl (gx 27))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec34 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 3 ∧
      NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 4 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false,
        false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 5) (Pilot.Q77.wr 6))
    (B := fun i => 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)))
    (fun i hi => by
      have h := top77 C hl (j := 3) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob3] at h
      exact h)
    (fun i hi => by
      have h := top77 C hl (j := 4) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecC.recCS SplitRecCB.te0
    (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xC4C2r.property Pilot.Nd77.xC4C2i.property
    Pilot.Nd77.xC4L2x.property Pilot.Nd77.xC4L3.property Pilot.Nd77.xC4L4.property Pilot.Nd77.xC4L5.property
    Pilot.Nd77.xC4L67.property Pilot.Nd77.kC4C2r Pilot.Nd77.kC4C2i Pilot.Nd77.kC4L2x Pilot.Nd77.kC4L3
    Pilot.Nd77.kC4L4 Pilot.Nd77.kC4L5 Pilot.Nd77.kC4L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob3 0)
      (hK 2 3 8 0 rfl (gx 8)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob4 0)
      (hK 2 4 8 1 rfl (gx 8))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob3 1)
      (hK 3 3 9 0 rfl (gx 9)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob4 1)
      (hK 3 4 9 1 rfl (gx 9))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob3 2)
      (hK 4 3 10 0 rfl ((gx 10).trans Pilot.Nd77.xC4L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob4 2)
      (hK 4 4 10 1 rfl ((gx 10).trans Pilot.Nd77.xC4L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob3 3)
      (hK 5 3 11 0 rfl ((gx 11).trans Pilot.Nd77.xC4L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob4 3)
      (hK 5 4 11 1 rfl ((gx 11).trans Pilot.Nd77.xC4L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob3 4)
      (hK 6 3 12 0 rfl (gx 12)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob4 4)
      (hK 6 4 12 1 rfl (gx 12))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob3 5)
      (hK 7 3 12 2 rfl (gx 12)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob4 5)
      (hK 7 4 12 3 rfl (gx 12))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec67 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 6 ∧
      NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 7 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false,
        false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10))
    (B := fun i => 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)))
    (fun i hi => by
      have h := top77 C hl (j := 6) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob6] at h
      exact h)
    (fun i hi => by
      have h := top77 C hl (j := 7) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob7] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecC.recCS SplitRecCB.te0
    (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xC6C2r.property Pilot.Nd77.xC6C2i.property
    Pilot.Nd77.xC6L2x.property Pilot.Nd77.xC6L3.property Pilot.Nd77.xC6L4.property Pilot.Nd77.xC6L5.property
    Pilot.Nd77.xC6L67.property Pilot.Nd77.kC6C2r Pilot.Nd77.kC6C2i Pilot.Nd77.kC6L2x Pilot.Nd77.kC6L3
    Pilot.Nd77.kC6L4 Pilot.Nd77.kC6L5 Pilot.Nd77.kC6L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob6 0)
      (hK 2 6 18 0 rfl (gx 18)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob7 0)
      (hK 2 7 18 1 rfl (gx 18))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob6 1)
      (hK 3 6 19 0 rfl (gx 19)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob7 1)
      (hK 3 7 19 1 rfl (gx 19))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob6 2)
      (hK 4 6 20 0 rfl ((gx 20).trans Pilot.Nd77.xC6L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob7 2)
      (hK 4 7 20 1 rfl ((gx 20).trans Pilot.Nd77.xC6L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob6 3)
      (hK 5 6 21 0 rfl ((gx 21).trans Pilot.Nd77.xC6L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob7 3)
      (hK 5 7 21 1 rfl ((gx 21).trans Pilot.Nd77.xC6L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob6 4)
      (hK 6 6 22 0 rfl (gx 22)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob7 4)
      (hK 6 7 22 1 rfl (gx 22))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob6 5)
      (hK 7 6 22 2 rfl (gx 22)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob7 5)
      (hK 7 7 22 3 rfl (gx 22))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec89 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 8 ∧
      NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k 9 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC true 0 5 28 596143 496097 396051 296006 195959 95914
      ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false,
        true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8))
    (B := fun i => 2 ^ (280 * (Pilot.Nd77.pP.cs.getD i 0 + 61255)))
    (fun i hi => by
      have h := top77 C hl (j := 8) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob8] at h
      exact h)
    (fun i hi => by
      have h := top77 C hl (j := 9) (L := 280) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob9] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecC.recCS SplitRecCB.te0
    (CS6 := Pilot.Nd77.pP.cs) Pilot.Nd77.xC5C2r.property Pilot.Nd77.xC5C2i.property
    Pilot.Nd77.xC5L2x.property Pilot.Nd77.xC5L3.property Pilot.Nd77.xC5L4.property Pilot.Nd77.xC5L5.property
    Pilot.Nd77.xC5L67.property Pilot.Nd77.kC5C2r Pilot.Nd77.kC5C2i Pilot.Nd77.kC5L2x Pilot.Nd77.kC5L3
    Pilot.Nd77.kC5L4 Pilot.Nd77.kC5L5 Pilot.Nd77.kC5L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob8 0)
      (hK 2 8 13 0 rfl (gx 13)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob9 0)
      (hK 2 9 13 1 rfl (gx 13))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob8 1)
      (hK 3 8 14 0 rfl (gx 14)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob9 1)
      (hK 3 9 14 1 rfl (gx 14))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob8 2)
      (hK 4 8 15 0 rfl ((gx 15).trans Pilot.Nd77.xC5L4v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob9 2)
      (hK 4 9 15 1 rfl ((gx 15).trans Pilot.Nd77.xC5L4v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob8 3)
      (hK 5 8 16 0 rfl ((gx 16).trans Pilot.Nd77.xC5L5v.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob9 3)
      (hK 5 9 16 1 rfl ((gx 16).trans Pilot.Nd77.xC5L5v.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob8 4)
      (hK 6 8 17 0 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob9 4)
      (hK 6 9 17 1 rfl (gx 17))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob8 5)
      (hK 7 8 17 2 rfl (gx 17)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob9 5)
      (hK 7 9 17 3 rfl (gx 17))⟩
theorem hrec77 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p77 (Pilot.Check95.p77.outs Pilot.Q77.o77) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t77.J,
        NdG.RecP Pilot.Check95.p77 Pilot.Q77.o77 Pilot.Nd77.pP Pilot.Nd77.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj12 : j < 12 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact (rec12 C hl k hk2 hk7).1
  · exact (rec12 C hl k hk2 hk7).2
  · exact (rec34 C hl k hk2 hk7).1
  · exact (rec34 C hl k hk2 hk7).2
  · exact rec5 C hl k hk2 hk7
  · exact (rec67 C hl k hk2 hk7).1
  · exact (rec67 C hl k hk2 hk7).2
  · exact (rec89 C hl k hk2 hk7).1
  · exact (rec89 C hl k hk2 hk7).2
  · exact rec10 C hl k hk2 hk7
  · exact rec11 C hl k hk2 hk7
end CutSound.SplitRec77
end
end
section
namespace CutSound.LowQ77F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 77 Pilot.Check95.p77 Pilot.LinT.t77 Pilot.Nd77.pP ThrQ77.P Kc KA) : LowCert 77 :=
  Inst77G.lowCert77 C (SplitRec77.hrec77 C)
    ⟨SplitB77.hG77, SplitB77.ok1112, SplitB77.okA1112, SplitB77.ok56, SplitB77.okA56, SplitB77.pos3, SplitB77.ok910,
     SplitB77.okA910, SplitB77.ok78, SplitB77.okA78, SplitB77.pos2, SplitB77.pos4⟩
theorem lowCert : LowCert 77 := lowCert_of Inst77N.C77
end CutSound.LowQ77F
end
section
noncomputable section
namespace CutSound.S1G81
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q81.sg) := Pilot.S81.s26 ++ Pilot.S81.s27
theorem ok : segs.all (fun x => Pilot.Q81.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ Pilot.S81.ok26 Pilot.S81.ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q81.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S81.l26 ++ Pilot.S81.l27 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S81.l26 Pilot.S81.l27 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q81.okS x.1 (@sgOf Pilot.Q81.sg x) = true :=
  segbox_flags (sg := Pilot.Q81.sg) (okS := Pilot.Q81.okS) segs ok
theorem cover : Edge.Covers 100200 1 (Edge.unit Pilot.Q81.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 100200 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 100200 by norm_num)
    (show (1 : ℝ) / 100200 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q81.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 100200) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 100200) ≤ ((Pilot.Q81.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q81.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 81 / 2 * 2 + 1 = 81 := by norm_num
theorem hq3 : 3 ≤ 81 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 81).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 11, 10, 9, 8, 6, 5, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 11, 10, 9, 8, 6, 5, 3], (HEdge.mhi Pilot.Q81.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q81.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 11, 10, 9, 8, 6, 5, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q81.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q81.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q81.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 81 Pilot.Q81.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 81 27 Pilot.Q81.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q81.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q81.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q81.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 1476 x.1 (Pilot.SegP.segRecP 81 Pilot.Q81.seed 1000000001 125624 27 Pilot.Q81.us Pilot.Q81.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q81.okS sgOf Pilot.Q81.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q81.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q81.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 125624) 3) (bcnt 81 100200 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q81.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q81.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q81.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q81.us (bcnt 81 100200 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q81.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G81
end
end
section
noncomputable section
namespace CutSound.SplitB81
theorem twE2 : ChainPXS.TwOK true 2 0 1 := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
def g34 : Pilot.CheckP.CXSg := ⟨true, false, false, false, false, false, true, false, false, false, true, false,
  false, true, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true,
  false, false, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨false, false, false, true, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false⟩
theorem wr_eq (i : ℕ) : Pilot.Q81.wr i = Pilot.Q81.o81.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG81 : Pilot.ChainH.cstU 9 29 748538 622915 497292 371670 246046 120424 (fun cu =>
      Pilot.CheckP.bodyGT 9 29 25 81 29 748537 622913 497289 371666 246041 120418 cu
        (Pilot.Q81.o81.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q81.o81.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitGX.gSplit4 Pilot.Nd81.xGL2.property Pilot.Nd81.xGL3.property Pilot.Nd81.xGL45.property
    Pilot.Nd81.xGL67.property Pilot.Nd81.kGL2 Pilot.Nd81.kGL3 Pilot.Nd81.kGL45 Pilot.Nd81.kGL67 Pilot.Nd81.kTk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q81.o81.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd81.xR1L2.property Pilot.Nd81.kR1L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd81.xR1L3.property Pilot.Nd81.kR1L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd81.xR1L45.property Pilot.Nd81.kR1L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok34 : ChainCXS.okOf23 true 2 9 27 g34 (Pilot.Q81.o81.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q81.o81.getD 4 ⟨0, 0, 0, 0, 0⟩) = true := by
  have h1 := SplitGX.okPF01 twE2 Pilot.Nd81.xC2PF01.property Pilot.Nd81.kC2PF01 (by norm_num)
  have h2 := SplitGX.okPF2 twE2 Pilot.Nd81.xC2PF2.property Pilot.Nd81.kC2PF2 (by norm_num)
  have h3 := SplitGX.okPG01Vr twE2 Pilot.Nd81.xC2PG01Vr.property Pilot.Nd81.kC2PG01Vr (by norm_num)
  have h4 := SplitGX.okPG2Vi twE2 Pilot.Nd81.xC2PG2Vi.property Pilot.Nd81.kC2PG2Vi (by norm_num)
  have hM := SplitGX.okC3m twE2 Pilot.Nd81.xC2L3m.property Pilot.Nd81.kC2L3m (by norm_num)
  have hk := SplitGX.okOf23_of2 h1 h2 h3 h4 hM
  rw [wr_eq 3, wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA34 : ChainCXS.okOfA true 2 9 27 g34 (Pilot.Q81.o81.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q81.o81.getD 4 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c twE2 Pilot.Nd81.xC2L5r.property Pilot.Nd81.kC2L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 3, wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 true 2 9 27 g56 (Pilot.Q81.o81.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q81.o81.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have h1 := SplitGX.okPF01 twE2 Pilot.Nd81.xC3PF01.property Pilot.Nd81.kC3PF01 (by norm_num)
  have h2 := SplitGX.okPF2 twE2 Pilot.Nd81.xC3PF2.property Pilot.Nd81.kC3PF2 (by norm_num)
  have h3 := SplitGX.okPG01Vr twE2 Pilot.Nd81.xC3PG01Vr.property Pilot.Nd81.kC3PG01Vr (by norm_num)
  have h4 := SplitGX.okPG2Vi twE2 Pilot.Nd81.xC3PG2Vi.property Pilot.Nd81.kC3PG2Vi (by norm_num)
  have hM := SplitGX.okC3m twE2 Pilot.Nd81.xC3L3m.property Pilot.Nd81.kC3L3m (by norm_num)
  have hk := SplitGX.okOf23_of2 h1 h2 h3 h4 hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA true 2 9 27 g56 (Pilot.Q81.o81.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q81.o81.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c twE2 Pilot.Nd81.xC3L5r.property Pilot.Nd81.kC3L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
end CutSound.SplitB81
end
end
