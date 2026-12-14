import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K20
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x3
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Th63
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
noncomputable section
namespace CutSound.Inst57N
def ws57 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 4, 7]⟩, ⟨0, 0, 16379, 16384, 0, [12, 16, 30]⟩, ⟨0, 0, 16379, 16384, 1, [6, 8, 18]⟩,
   ⟨0, 0, 16379, 16384, 1, [20, 21, 33]⟩, ⟨0, 0, 16379, 16384, 2, [3, 10, 11]⟩,
   ⟨0, 0, 16379, 16384, 2, [22, 26, 34]⟩, ⟨0, 0, 16379, 16384, 3, [5, 19, 23]⟩,
   ⟨0, 0, 16379, 16384, 3, [28, 31, 35]⟩, ⟨0, 0, 16379, 16384, 4, [2, 14, 15]⟩,
   ⟨0, 0, 16379, 16384, 4, [17, 27, 29]⟩, ⟨0, 0, 16379, 16384, 5, [1, 9, 13]⟩, ⟨0, 0, 16379, 16384, 5, [24, 25, 32]⟩,
   ⟨0, 16379, 16379, 16384, 0, [0, 4, 7]⟩, ⟨0, 16379, 16379, 16384, 0, [12, 16, 30]⟩,
   ⟨0, 16379, 16379, 16384, 1, [6, 8, 18]⟩, ⟨0, 16379, 16379, 16384, 1, [20, 21, 33]⟩,
   ⟨0, 16379, 16379, 16384, 2, [3, 10, 11]⟩, ⟨0, 16379, 16379, 16384, 2, [22, 26, 34]⟩,
   ⟨0, 16379, 16379, 16384, 3, [5, 19, 23]⟩, ⟨0, 16379, 16379, 16384, 3, [28, 31, 35]⟩,
   ⟨0, 16379, 16379, 16384, 4, [2, 14, 15]⟩, ⟨0, 16379, 16379, 16384, 4, [17, 27, 29]⟩,
   ⟨0, 16379, 16379, 16384, 5, [1, 9, 13]⟩, ⟨0, 16379, 16379, 16384, 5, [24, 25, 32]⟩,
   ⟨0, 32758, 16379, 16384, 0, [0, 4, 7]⟩, ⟨0, 32758, 16379, 16384, 0, [12, 16, 30]⟩,
   ⟨0, 32758, 16379, 16384, 1, [6, 8, 18]⟩, ⟨0, 32758, 16379, 16384, 1, [20, 21, 33]⟩,
   ⟨0, 32758, 16379, 16384, 2, [3, 10, 11]⟩, ⟨0, 32758, 16379, 16384, 2, [22, 26, 34]⟩,
   ⟨0, 32758, 16379, 16384, 3, [5, 19, 23]⟩, ⟨0, 32758, 16379, 16384, 3, [28, 31, 35]⟩,
   ⟨0, 32758, 16379, 16384, 4, [2, 14, 15]⟩, ⟨0, 32758, 16379, 16384, 4, [17, 27, 29]⟩,
   ⟨0, 32758, 16379, 16384, 5, [1, 9, 13]⟩, ⟨0, 32758, 16379, 16384, 5, [24, 25, 32]⟩,
   ⟨0, 49137, 16379, 16384, 0, [0, 4, 7]⟩, ⟨0, 49137, 16379, 16384, 0, [12, 16, 30]⟩,
   ⟨0, 49137, 16379, 16384, 1, [6, 8, 18]⟩, ⟨0, 49137, 16379, 16384, 1, [20, 21, 33]⟩,
   ⟨0, 49137, 16379, 16384, 2, [3, 10, 11]⟩, ⟨0, 49137, 16379, 16384, 2, [22, 26, 34]⟩,
   ⟨0, 49137, 16379, 16384, 3, [5, 19, 23]⟩, ⟨0, 49137, 16379, 16384, 3, [28, 31, 35]⟩,
   ⟨0, 49137, 16379, 16384, 4, [2, 14, 15]⟩, ⟨0, 49137, 16379, 16384, 4, [17, 27, 29]⟩,
   ⟨0, 49137, 16379, 16384, 5, [1, 9, 13]⟩, ⟨0, 49137, 16379, 16384, 5, [24, 25, 32]⟩,
   ⟨0, 65516, 15, 16384, 0, [0, 4, 7]⟩, ⟨0, 65516, 15, 16384, 0, [12, 16, 30]⟩, ⟨0, 65516, 15, 16384, 1, [6, 8, 18]⟩,
   ⟨0, 65516, 15, 16384, 1, [20, 21, 33]⟩, ⟨0, 65516, 15, 16384, 2, [3, 10, 11]⟩,
   ⟨0, 65516, 15, 16384, 2, [22, 26, 34]⟩, ⟨0, 65516, 15, 16384, 3, [5, 19, 23]⟩,
   ⟨0, 65516, 15, 16384, 3, [28, 31, 35]⟩, ⟨0, 65516, 15, 16384, 4, [2, 14, 15]⟩,
   ⟨0, 65516, 15, 16384, 4, [17, 27, 29]⟩, ⟨0, 65516, 15, 16384, 5, [1, 9, 13]⟩,
   ⟨0, 65516, 15, 16384, 5, [24, 25, 32]⟩, ⟨1, 65531, 16379, 16384, 0, [0, 4, 7]⟩,
   ⟨1, 65531, 16379, 16384, 0, [12, 16, 30]⟩, ⟨1, 65531, 16379, 16384, 1, [6, 8, 18]⟩,
   ⟨1, 65531, 16379, 16384, 1, [20, 21, 33]⟩, ⟨1, 65531, 16379, 16384, 2, [3, 10, 11]⟩,
   ⟨1, 65531, 16379, 16384, 2, [22, 26, 34]⟩, ⟨1, 65531, 16379, 16384, 3, [5, 19, 23]⟩,
   ⟨1, 65531, 16379, 16384, 3, [28, 31, 35]⟩, ⟨1, 65531, 16379, 16384, 4, [2, 14, 15]⟩,
   ⟨1, 65531, 16379, 16384, 4, [17, 27, 29]⟩, ⟨1, 65531, 16379, 16384, 5, [1, 9, 13]⟩,
   ⟨1, 65531, 16379, 16384, 5, [24, 25, 32]⟩, ⟨1, 81910, 16379, 16384, 0, [0, 4, 7]⟩,
   ⟨1, 81910, 16379, 16384, 0, [12, 16, 30]⟩, ⟨1, 81910, 16379, 16384, 1, [6, 8, 18]⟩,
   ⟨1, 81910, 16379, 16384, 1, [20, 21, 33]⟩, ⟨1, 81910, 16379, 16384, 2, [3, 10, 11]⟩,
   ⟨1, 81910, 16379, 16384, 2, [22, 26, 34]⟩, ⟨1, 81910, 16379, 16384, 3, [5, 19, 23]⟩,
   ⟨1, 81910, 16379, 16384, 3, [28, 31, 35]⟩, ⟨1, 81910, 16379, 16384, 4, [2, 14, 15]⟩,
   ⟨1, 81910, 16379, 16384, 4, [17, 27, 29]⟩, ⟨1, 81910, 16379, 16384, 5, [1, 9, 13]⟩,
   ⟨1, 81910, 16379, 16384, 5, [24, 25, 32]⟩, ⟨1, 98289, 8322, 8327, 0, [0, 4, 7]⟩,
   ⟨1, 98289, 8322, 8327, 0, [12, 16, 30]⟩, ⟨1, 98289, 8322, 8327, 1, [6, 8, 18]⟩,
   ⟨1, 98289, 8322, 8327, 1, [20, 21, 33]⟩, ⟨1, 98289, 8322, 8327, 2, [3, 10, 11]⟩,
   ⟨1, 98289, 8322, 8327, 2, [22, 26, 34]⟩, ⟨1, 98289, 8322, 8327, 3, [5, 19, 23]⟩,
   ⟨1, 98289, 8322, 8327, 3, [28, 31, 35]⟩, ⟨1, 98289, 8322, 8327, 4, [2, 14, 15]⟩,
   ⟨1, 98289, 8322, 8327, 4, [17, 27, 29]⟩, ⟨1, 98289, 8322, 8327, 5, [1, 9, 13]⟩,
   ⟨1, 98289, 8322, 8327, 5, [24, 25, 32]⟩]
theorem chks57 : ∀ w ∈ ws57, NdG.ChkTrue Pilot.Nd57.pP Pilot.LinT.t57 Pilot.Nd57.XsP Pilot.Nd57.R1P
    ThrQ57.P Pilot.Th57.tlWf Pilot.Th57.thWf w := by
  simp only [ws57, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_0_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_1_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_2_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_3_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk0_4_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_0_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_1_5_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_0_12,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_1_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_2_22,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_3_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_3_28,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_4_17,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_5_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd57.chk1_2_5_24,
    fun _ h => by simp at h⟩
theorem slots57 : ∀ w ∈ ws57, w.b < Pilot.Check95.p57.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t57.nc ∧ Pilot.Check95.p57.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def S57 (g : ℕ) : ℕ := [5, 3].getD g 0
def coverB : Bool :=
  (List.range Pilot.LinT.t57.nc).all fun x => (List.range ThrQ57.P.G).all fun g =>
    (List.range (S57 g)).all fun s => ws57.any fun w => w.xs.any (fun y => y == x) && w.g == g &&
      w.gb == ThrQ57.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ57.P.st * (g + 1)) (ThrQ57.P.N + 1) - (ThrQ57.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover57 : ∀ x < Pilot.LinT.t57.nc, ∀ g < ThrQ57.P.G, ∀ s < S57 g, ∃ w ∈ ws57, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ57.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ57.P.st * (g + 1)) (ThrQ57.P.N + 1) - (ThrQ57.P.st * g + 16379 * s)) := by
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
theorem hS57 : ∀ g < ThrQ57.P.G, min (ThrQ57.P.st * (g + 1)) (ThrQ57.P.N + 1) ≤
    ThrQ57.P.st * g + 16379 * S57 g := by
  decide +kernel
theorem C57 : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P 2 2 where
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
theorem nodeSound57_of {Kc KA : ℕ}
    (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t57.J,
        NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
      ∀ j < Pilot.LinT.t57.J,
        NdG.REC1 Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 Pilot.Nd57.pP Pilot.Nd57.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p57 Pilot.Q57.o57 291 :=
  NdG.nodeSound_of C
    (⟨hrec, hrec1, chks57, slots57, cover57, hS57, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 Pilot.Nd57.pP Pilot.Nd57.XsP Pilot.Nd57.R1P
        ThrQ57.P Pilot.Th57.tlWf Pilot.Th57.thWf ws57 16379 S57)
    ThrQ57.o1 ThrQ57.o2
end CutSound.Inst57N
end
end
section
noncomputable section
namespace CutSound.Inst57R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q57.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 1 []).getD 0 0 = (o.getD 2 Pilot.Q57.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 2 []).getD 0 0 = (o.getD 3 Pilot.Q57.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 3 []).getD 0 0 = (o.getD 4 Pilot.Q57.wz).A := rfl
theorem oA4 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 4 []).getD 0 0 = (o.getD 5 Pilot.Q57.wz).A := rfl
theorem oA5 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p57.outs o).getD 5 []).getD 0 0 = (o.getD 6 Pilot.Q57.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q57.o57.getD e Pilot.Q57.wz).A = (Pilot.Q57.wr e).A := rfl
theorem hJ : Pilot.LinT.t57.J = 6 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 6) : j < Pilot.LinT.t57.J := lt_of_lt_of_eq h hJ.symm
theorem box0 : Pilot.Nd57.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p57.hs)
    [NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 0,
     NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p57) (o := Pilot.Q57.o57) (t := Pilot.LinT.t57) (R1s := Pilot.Nd57.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd57.x1a.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 Pilot.Q57.o57).trans (wrA 1))
    rfl rfl (by decide +kernel) rfl ((oA1 Pilot.Q57.o57).trans (wrA 2))
theorem box1 : Pilot.Nd57.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p57.hs)
    [NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 2,
     NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p57) (o := Pilot.Q57.o57) (t := Pilot.LinT.t57) (R1s := Pilot.Nd57.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd57.x1b.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA2 Pilot.Q57.o57).trans (wrA 3))
    rfl rfl (by decide +kernel) rfl ((oA3 Pilot.Q57.o57).trans (wrA 4))
theorem box2 : Pilot.Nd57.R1P.getD 2 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p57.hs)
    [NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 4,
     NdRec1G.RB Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 5] :=
  NdRec1G.box_of (p := Pilot.Check95.p57) (o := Pilot.Q57.o57) (t := Pilot.LinT.t57) (R1s := Pilot.Nd57.R1P)
    (i := 2) (j1 := 4) (j2 := 5) Pilot.Nd57.x1c.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA4 Pilot.Q57.o57).trans (wrA 5))
    rfl rfl (by decide +kernel) rfl ((oA5 Pilot.Q57.o57).trans (wrA 6))
theorem hrec1_57 {Kc KA : ℕ} (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
    ∀ j < Pilot.LinT.t57.J,
      NdG.REC1 Pilot.Check95.p57 Pilot.Q57.o57 Pilot.LinT.t57 Pilot.Nd57.pP Pilot.Nd57.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd57.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd57.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  have b2 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd57.R1P) (i := 2) (j1 := 4) (j2 := 5)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box2
  rw [hJ] at hj
  interval_cases j
  · exact b0.1
  · exact b0.2
  · exact b1.1
  · exact b1.2
  · exact b2.1
  · exact b2.2
theorem nodeSound57_r {Kc KA : ℕ} (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t57.J,
        NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p57 Pilot.Q57.o57 291 :=
  Inst57N.nodeSound57_of C hrec (hrec1_57 C)
end CutSound.Inst57R1
end
end
section
namespace CutSound.CMap57
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t57
def res : ClassQ.resB t 57 = true := LinQGT57.res
def mul : LaneQT.mulBT t 57 6 LinQGT57.kd LinQGT57.tr LinQGT57.ti = true := LinQGT57.mul
def pm : List (List ℕ) := [[0], [1], [2], [3], [4], [5]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5]]
def wix : List ℕ := [1, 2, 3, 4, 5, 6]
def jx : List ℕ := [6, 0, 1, 2, 3, 4, 5]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (29, 5, 1), (30, 4, 1), (2, 2, 1), (3, 0, 1), (32, 3, 1), (33, 1, 1), (5, 0, 1), (6, 1, 1), (35, 5, 1), (36, 2, 1), (8, 2, 1), (38, 0, 1), (39, 5, 1), (11, 4, 1), (12, 4, 1), (41, 0, 1), (42, 4, 1), (14, 1, 1), (15, 3, 1), (44, 1, 1), (45, 1, 1), (17, 2, 1), (18, 3, 1), (48, 5, 1), (20, 5, 1), (21, 2, 1), (50, 4, 1), (51, 3, 1), (23, 4, 1), (24, 0, 1), (53, 3, 1), (54, 5, 1), (26, 1, 1), (27, 2, 1), (56, 3, 1)],
   [(0, 0, 1), (29, 5, -1), (30, 4, 1), (2, 2, -1), (3, 0, 1), (32, 3, -1), (33, 1, 1), (5, 0, -1), (6, 1, 1), (35, 5, -1), (36, 2, 1), (8, 2, -1), (38, 0, -1), (39, 5, 1), (11, 4, -1), (12, 4, 1), (41, 0, -1), (42, 4, 1), (14, 1, -1), (15, 3, 1), (44, 1, -1), (45, 1, 1), (17, 2, -1), (18, 3, 1), (48, 5, 1), (20, 5, -1), (21, 2, 1), (50, 4, -1), (51, 3, 1), (23, 4, -1), (24, 0, 1), (53, 3, -1), (54, 5, 1), (26, 1, -1), (27, 2, 1), (56, 3, -1)],
   [(0, 0, 1), (29, 5, 1), (30, 4, -1), (2, 2, -1), (3, 0, 0), (32, 3, 0), (33, 1, 0), (5, 0, -1), (6, 1, -1), (35, 5, 0), (36, 2, 1), (8, 2, 0), (38, 0, 1), (39, 5, -1), (11, 4, -1), (12, 4, 0), (41, 0, 0), (42, 4, 1), (14, 1, 0), (15, 3, 1), (44, 1, -1), (45, 1, 1), (17, 2, 1), (18, 3, -1), (48, 5, 1), (20, 5, -1), (21, 2, -1), (50, 4, 0), (51, 3, 0), (23, 4, 1), (24, 0, -1), (53, 3, 1), (54, 5, 0), (26, 1, 1), (27, 2, 0), (56, 3, -1)],
   [(0, 0, 0), (29, 5, 0), (30, 4, -1), (2, 2, -1), (3, 0, 1), (32, 3, 1), (33, 1, 1), (5, 0, -1), (6, 1, -1), (35, 5, 1), (36, 2, 0), (8, 2, 1), (38, 0, 0), (39, 5, -1), (11, 4, -1), (12, 4, 1), (41, 0, 1), (42, 4, 0), (14, 1, 1), (15, 3, 0), (44, 1, -1), (45, 1, 0), (17, 2, 0), (18, 3, -1), (48, 5, 0), (20, 5, -1), (21, 2, -1), (50, 4, 1), (51, 3, 1), (23, 4, 0), (24, 0, -1), (53, 3, 0), (54, 5, 1), (26, 1, 0), (27, 2, 1), (56, 3, -1)],
   [(0, 0, 1), (29, 5, -1), (30, 4, -1), (2, 2, 1), (3, 0, 0), (32, 3, 0), (33, 1, 0), (5, 0, 1), (6, 1, -1), (35, 5, 0), (36, 2, 1), (8, 2, 0), (38, 0, -1), (39, 5, -1), (11, 4, 1), (12, 4, 0), (41, 0, 0), (42, 4, 1), (14, 1, 0), (15, 3, 1), (44, 1, 1), (45, 1, 1), (17, 2, -1), (18, 3, -1), (48, 5, 1), (20, 5, 1), (21, 2, -1), (50, 4, 0), (51, 3, 0), (23, 4, -1), (24, 0, -1), (53, 3, -1), (54, 5, 0), (26, 1, -1), (27, 2, 0), (56, 3, 1)],
   [(0, 0, 0), (29, 5, 0), (30, 4, -1), (2, 2, 1), (3, 0, 1), (32, 3, -1), (33, 1, 1), (5, 0, 1), (6, 1, -1), (35, 5, -1), (36, 2, 0), (8, 2, -1), (38, 0, 0), (39, 5, -1), (11, 4, 1), (12, 4, 1), (41, 0, -1), (42, 4, 0), (14, 1, -1), (15, 3, 0), (44, 1, 1), (45, 1, 0), (17, 2, 0), (18, 3, -1), (48, 5, 0), (20, 5, 1), (21, 2, -1), (50, 4, -1), (51, 3, 1), (23, 4, 0), (24, 0, -1), (53, 3, 0), (54, 5, 1), (26, 1, 0), (27, 2, 1), (56, 3, 1)]]
theorem hJ : t.J = 6 := by decide +kernel
def tab : S1DigQ.tabB t 57 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q57.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 6, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 6, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 7, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 6) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q57.cfg hb (SegQ.bcnt 57 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (LaneQT.slotQT t 57 6 LinQGT57.kd LinQGT57.tr LinQGT57.ti res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 57) R B r) i b :=
  S1DigQ.dig_prjc (LaneQT.slotQT t 57 6 LinQGT57.kd LinQGT57.tr LinQGT57.ti res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQGT57.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap57
end
section
noncomputable section
namespace CutSound.Glue57
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig57 : contig (fun x : Pilot.SegBox Pilot.Q57.sg => x.1) (fun x => x.2.2.2.1) 522430 S1G57.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end57 : endJ (fun x : Pilot.SegBox Pilot.Q57.sg => x.1) 522430 S1G57.segs = 2878462 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len57 : S1G57.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo57w : Edge.edgeOk Pilot.Q57.seed 522430 43 = true := by
  decide +kernel
theorem hi57w : Edge.edgeOk Pilot.Q57.seed 2878462 1000002702 = true := by
  decide +kernel
theorem mx57w : Edge.edgeOk Pilot.Q57.seed 1965710 1399996 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 46300) 522430 ≤ 43 := by
  rw [show (3:ℕ) * 46300 = 138900 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G57.cover (by norm_num) lo57w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 46300) 2878462 := by
  rw [show (3:ℕ) * 46300 = 138900 by norm_num, ← Edge.edgeOk_sound S1G57.cover (by norm_num) hi57w]
  decide
theorem e_mx : 1399996 = Edge.ideal (3 * 46300) (3 * (174143 + 481093) + 2) := by
  rw [show (3:ℕ) * 46300 = 138900 by norm_num, show 3 * (174143 + 481093) + 2 = 1965710 by norm_num]
  exact Edge.edgeOk_sound S1G57.cover (by norm_num) mx57w
theorem WC57 : PWordG.WinCtx 46300 1399996 Node.cap 174143 785345 481093 1 0 522430 2878462 where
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
theorem perm57 : ((List.range CMap57.t.nc).map
    (fun x => S1DigQ.rowI 57 (CMap57.t.res.getD x 0))).Perm Pilot.Q57.us := by
  decide +kernel
theorem FC57 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q57.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 57 138900 1000000001 174143 522430 2878462 785345 20 Pilot.Q57.cfg S1G57.segs
    (Pilot.WordsP.hsOf Pilot.Q57.rs) (Pilot.S57.l19 ++ Pilot.S57.l20 ++ Pilot.S57.l21) where
  cfgOk := List.all_eq_true.mp S1G57.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G57.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G57.elem hx
    exact PWordSeg.bcnt64 S1G57.cover hj ⟨hb1, hb2⟩ h3 h17 S1G57.hodd S1G57.hq3 S1G57.hqL S1G57.hcap
      (S1G57.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G57.part hx hsp
  hc := contig57
  hend := end57
  len := len57
  ha := by decide
  hS := by decide
  ehl := S1G57.hl
  els := S1G57.lval
theorem T57 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q57.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 57 138900 1000000001 27 Pilot.Q57.cfg Pilot.Q57.us S1G57.segs where
  tsl := fun x hx => S1G57.tslice hx
  tOk := S1G57.tOk
end CutSound.Glue57
end
end
section
namespace CutSound.LongQ21
open Density Rank Period
def ps : List ℕ := [2, 5, 13, 17, 29, 31]
set_option maxHeartbeats 0 in
theorem profile : Bounds 1986790 645120 10731010 11376130 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 31 1 (step 2 29 1 (step 2 17 1 (step 2 13 1 (step 2 5 1 (rank0 2))))))
theorem rbase : RankCorrect 2 1986790 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 21 LogShort.wheel (rho 21) ((36403616 : ℝ) / 198679) := by
  have t := base_of_bounds (q:=21) (by decide) (by decide) (by decide) profile
    (origins (e:=238898730) (z:=1892181) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 21 = 12 by decide] at z ⊢
  exact z
def rankq := (step 21 41 20 (step 21 37 4 (step 21 31 19 (step 21 29 8 (step 21 23 11 (step 21 19 10 (step 21 17 5 (step 21 13 13 (step 21 11 2 (step 21 5 17 (step 21 2 11 (rank0 21))))))))))))
theorem correct : RankCorrect 21 304250263527210 rankq := by
  have h0 := initial (q:=21) (by decide)
  have h1 := extend (p:=2) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 21 LogShort.wheel (rho 21) 1000000000 (endpointError 21 43081167464624520) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 21 257 := by
  refine ⟨(36403616 : ℝ) / 198679, endpointError 21 43081167464624520, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 21 = 12 by decide]
end CutSound.LongQ21
namespace CutSound.LongQ51
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 29, 31]
set_option maxHeartbeats 0 in
theorem profile : Bounds 692230 201600 3435810 3637410 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 31 1 (step 2 29 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
theorem rbase : RankCorrect 2 692230 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 51 LogShort.wheel (rho 51) ((35229728 : ℝ) / 168113) := by
  have t := base_of_bounds (q:=51) (by decide) (by decide) (by decide) profile
    (origins (e:=231195090) (z:=393621) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=13) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 51 = 32 by decide] at z ⊢
  exact z
def rankq := (step 51 41 5 (step 51 37 40 (step 51 31 28 (step 51 29 44 (step 51 23 20 (step 51 19 43 (step 51 13 4 (step 51 11 14 (step 51 7 22 (step 51 5 41 (step 51 2 26 (rank0 51))))))))))))
theorem correct : RankCorrect 51 304250263527210 rankq := by
  have h0 := initial (q:=51) (by decide)
  have h1 := extend (p:=2) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 51 LogShort.wheel (rho 51) 1000000000 (endpointError 51 192772297120011840) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 51 300 := by
  refine ⟨(35229728 : ℝ) / 168113, endpointError 51 192772297120011840, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 51 = 32 by decide]
end CutSound.LongQ51
namespace CutSound.LongQ57
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 13, 17, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3913910 1013760 28743000 29756760 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3913910 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 57 LogShort.wheel (rho 57) ((134612096 : ℝ) / 676039) := by
  have t := base_of_bounds (q:=57) (by decide) (by decide) (by decide) profile
    (origins (e:=2776374480) (z:=2334613) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 57 = 36 by decide] at z ⊢
  exact z
def rankq := (step 57 41 32 (step 57 37 37 (step 57 31 46 (step 57 29 2 (step 57 23 5 (step 57 17 47 (step 57 13 22 (step 57 11 26 (step 57 7 49 (step 57 5 23 (step 57 2 29 (rank0 57))))))))))))
theorem correct : RankCorrect 57 304250263527210 rankq := by
  have h0 := initial (q:=57) (by decide)
  have h1 := extend (p:=2) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 57 LogShort.wheel (rho 57) 1000000000 (endpointError 57 276745369853521800) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 57 291 := by
  refine ⟨(134612096 : ℝ) / 676039, endpointError 57 276745369853521800, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 57 = 36 by decide]
end CutSound.LongQ57
end
section
noncomputable section
namespace CutSound.Inst57G
def D57 : PDesc.PDesc := ⟨46300, 1399996, 174143, 785345, 481093, 1, 0, 522430, 2878462, 6, 29, 9, 27, 9, 27, 81, 25,
  984, 1037643, 863501, 689359, 515218, 341075, 166934, 1037642, 863499, 689356, 515214, 341070, 166928, 324, 348⟩
theorem N57 : PDesc.NumOK D57 where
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
theorem X57 : PDesc.PCtx 57 D57 Pilot.Check95.p57 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF57 : CompT.TabFactsT 57 D57.hs CMap57.t LinQGT57.kd LinQGT57.tr LinQGT57.ti where
  res := CMap57.res
  mul := CMap57.mul
  kds := LinQGT57.kds
  chk := LinQGT57.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestB.orth57
  dvd := LinQGT57.dvd
theorem TC57 : PWordG.TabCtx 57 CMap57.t CMap57.pm CMap57.ck Pilot.Q57.cfg where
  res := CMap57.res
  tabk := CMap57.tab
  cfgk := CMap57.cfgok
  dvd := LinQGT57.dvd
  odd := by decide
theorem W57 : CompT.WordCtxT 57 D57 CMap57.t LinQGT57.kd LinQGT57.tr LinQGT57.ti CMap57.pm CMap57.ck Pilot.Q57.cfg
    (fun x : Pilot.SegBox Pilot.Q57.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 138900 1000000001 20
    S1G57.segs (Pilot.WordsP.hsOf Pilot.Q57.rs) (Pilot.S57.l19 ++ Pilot.S57.l20 ++ Pilot.S57.l21) where
  TF := TF57
  TC := TC57
  WC := Glue57.WC57
  C := Glue57.FC57
  hR3 := by decide
  hcap := by decide +kernel
  N := N57
theorem JF57 : CompG.JFacts D57 Pilot.Check95.p57 CMap57.t LinQGT57.kd where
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
theorem htc57 : CompG.tabC Pilot.Check95.p57 = CMap57.t := by
  have h : Pilot.Check95.p57.slot = Pilot.Check95.p57.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot57 : ∀ x < Pilot.Check95.p57.t.nc, Pilot.Check95.p57.slot.getD x 0 < Pilot.Check95.p57.hs := by
  decide +kernel
theorem hJ6 : Pilot.Check95.p57.t.J = 6 := by
  decide +kernel
theorem len57 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).length = Pilot.Check95.p57.t.J := by
  have h1 : (Pilot.Check95.p57.outs o).length = 6 := rfl
  rw [h1, hJ6]
def g34 : Pilot.CheckP.CXSg := ⟨false, true, true, true, true, false, false, true, false, true, false, true, true,
  false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false, true,
  false⟩
def g56 : Pilot.CheckP.CXSg := ⟨false, false, false, false, true, true, false, false, false, false, false, true,
  false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false,
  false, false, true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D57.hs D57.wG D57.m2 D57.m3 D57.m4 D57.m5 D57.m6 D57.m7
      (fun cu => Pilot.CheckP.bodyGT D57.hs D57.wG D57.bG D57.TW D57.wG D57.t2 D57.t3 D57.t4 D57.t5 D57.t6 D57.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD 1 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5 D57.m6 D57.m7
      (fun cs => Pilot.CheckP.bodyR 0 D57.hs D57.w cs true (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      false true F)) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD 2 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5
      D57.m6 D57.m7 (fun cs => Pilot.CheckP.bodyCX true 3 D57.hs D57.w cs g34 (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (o.getD 4
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD (2 + 1) [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5
      D57.m6 D57.m7 (fun cs => Pilot.CheckP.bodyCX true 3 D57.hs D57.w cs g34 (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (o.getD 4
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5
      D57.m6 D57.m7 (fun cs => Pilot.CheckP.bodyCX true 3 D57.hs D57.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p57.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5
      D57.m6 D57.m7 (fun cs => Pilot.CheckP.bodyCX true 3 D57.hs D57.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem eG : (Pilot.Q57.o57.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.wG D57.fsG D57.n D57.lm D57.p0 D57.rt 0 0 true [Pilot.Fw57.f0.val],
     Pilot.WordsP.wordB D57.hs D57.wG D57.fsG D57.n D57.lm D57.p0 D57.rt 1 0 true [Pilot.Fw57.f0.val],
     Pilot.WordsP.wordB D57.hs D57.wG D57.fsG D57.n D57.lm D57.p0 D57.rt 2 0 true [Pilot.Fw57.f0.val],
     Pilot.WordsP.wordB D57.hs D57.wG D57.fsG D57.n D57.lm D57.p0 D57.rt 3 0 true [Pilot.Fw57.f0.val],
     Pilot.WordsP.wordB D57.hs D57.wG D57.fsG D57.n D57.lm D57.p0 D57.rt 4 0 true [Pilot.Fw57.f0.val]⟩ := rfl
theorem eT : (Pilot.Q57.o57.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D57.ft D57.n D57.lm 0 Pilot.Fw57.fT.val,
     Pilot.Words9.kind D57.ft D57.n D57.lm 1 Pilot.Fw57.fT.val,
     Pilot.Words9.kind D57.ft D57.n D57.lm 2 Pilot.Fw57.fT.val,
     Pilot.Words9.kind D57.ft D57.n D57.lm 3 Pilot.Fw57.fT.val,
     Pilot.Words9.kind D57.ft D57.n D57.lm 4 Pilot.Fw57.fT.val⟩ := rfl
theorem e2 : (Pilot.Q57.o57.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 0 1 true [Pilot.Fw57.f1.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 1 1 false [Pilot.Fw57.f1.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 2 1 false [Pilot.Fw57.f1.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 3 1 true [Pilot.Fw57.f1.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 4 1 false [Pilot.Fw57.f1.val]⟩ := rfl
theorem e3 : (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 0 1 g34.P0r [Pilot.Fw57.f2.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 1 1 g34.Wr [Pilot.Fw57.f2.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 2 1 g34.Rr [Pilot.Fw57.f2.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 3 1 g34.Ar [Pilot.Fw57.f2.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 4 1 g34.Mr [Pilot.Fw57.f2.val]⟩ := rfl
theorem e4 : (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 0 1 g34.P0i [Pilot.Fw57.f3.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 1 1 g34.Wi [Pilot.Fw57.f3.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 2 1 g34.Ri [Pilot.Fw57.f3.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 3 1 g34.Ai [Pilot.Fw57.f3.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 4 1 g34.Mi [Pilot.Fw57.f3.val]⟩ := rfl
theorem e5 : (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 0 1 g56.P0r [Pilot.Fw57.f4.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 1 1 g56.Wr [Pilot.Fw57.f4.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 2 1 g56.Rr [Pilot.Fw57.f4.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 3 1 g56.Ar [Pilot.Fw57.f4.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 4 1 g56.Mr [Pilot.Fw57.f4.val]⟩ := rfl
theorem e6 : (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 0 1 g56.P0i [Pilot.Fw57.f5.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 1 1 g56.Wi [Pilot.Fw57.f5.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 2 1 g56.Ri [Pilot.Fw57.f5.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 3 1 g56.Ai [Pilot.Fw57.f5.val],
     Pilot.WordsP.wordB D57.hs D57.w D57.fs D57.n D57.lm D57.p0 D57.rt 4 1 g56.Mi [Pilot.Fw57.f5.val]⟩ := rfl
structure Box57 : Prop where
  hG : Pilot.ChainH.cstU 6 29 1037643 863501 689359 515218 341075 166934 (fun cu =>
    Pilot.CheckP.bodyGT 6 29 25 81 29 1037642 863499 689356 515214 341070 166928 cu
      (Pilot.Q57.o57.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q57.o57.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  pos2 : (Pilot.Q57.o57.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok34 : ChainCXS.okOf23 true 3 6 27 g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true
  okA34 : ChainCXS.okOfA true 3 6 27 g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true
  ok56 : ChainCXS.okOf23 true 3 6 27 g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA true 3 6 27 g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
theorem lit57 : S1I.TLit 81 29 ⟨1037642, 863499, 689356, 515214, 341070, 166928⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link57 : ChainLink.LinkLen ⟨1037643, 863501, 689359, 515218, 341075, 166934⟩ ⟨1037642, 863499, 689356, 515214,
    341070, 166928⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box57) : Pilot.ChainH.cstU D57.hs D57.wG D57.m2 D57.m3 D57.m4 D57.m5 D57.m6 D57.m7 (fun cu =>
    Pilot.CheckP.bodyGT D57.hs D57.wG D57.bG D57.TW D57.wG D57.t2 D57.t3 D57.t4 D57.t5 D57.t6 D57.t7 cu
      (Pilot.Q57.o57.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q57.o57.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
theorem x2 (B : Box57) : Pilot.ChainH.cstS D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5 D57.m6 D57.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D57.hs D57.w cs true (Pilot.Q57.o57.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (TwG.boxR_okT 0 D57.hs D57.w D57.m2 D57.m3 D57.m4 D57.m5 D57.m6 D57.m7 true
    (Pilot.Q57.o57.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem k34 (B : Box57) : ChainCXS.okOf23 true 3 D57.hs D57.w g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok34
theorem kA34 (B : Box57) : ChainCXS.okOfA true 3 D57.hs D57.w g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA34
theorem k56 (B : Box57) : ChainCXS.okOf23 true 3 D57.hs D57.w g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box57) : ChainCXS.okOfA true 3 D57.hs D57.w g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
set_option maxHeartbeats 1000000 in
theorem g57 (B : Box57) : CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd
    LinQGT57.tr LinQGT57.ti W57.TF) 0 ∧
    CompT.GInfoT 57 D57 CMap57.t LinQGT57.kd LinQGT57.tr LinQGT57.ti W57.TF :=
  CompT.g_okT (o := Pilot.Q57.o57) (us := Pilot.Q57.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw57.f0.val)
    (FT := Pilot.Fw57.fT.val) W57 X57 JF57 Glue57.T57 Glue57.perm57 (outs0 Pilot.Q57.o57) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f0.property
    (by decide +kernel) Pilot.Fw57.fT.property lit57 link57 (hG B)
set_option maxHeartbeats 1000000 in
theorem r1 (B : Box57) : CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd
    LinQGT57.tr LinQGT57.ti W57.TF) 1 :=
  TwG.real0T_ok (o := Pilot.Q57.o57) (j := 1) (e := 2) (s0 := true) (sw := false) (sr := false) (sa := true) (sm := false)
    (negPW := true) W57 X57 JF57 (g57 B).2 (outs1 Pilot.Q57.o57)
    (CompT.crep_ofT W57 (j := 1) (i := 1) (pre := 174) (F := Pilot.Fw57.f1.val) e2 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f1.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem p23 (B : Box57) : CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd
    LinQGT57.tr LinQGT57.ti W57.TF) 2 ∧
    CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd LinQGT57.tr LinQGT57.ti W57.TF) (2 + 1) :=
  TwG.pairT_ok (o := Pilot.Q57.o57) (j := 2) (e := 3) (e' := 4) (g := g34) W57 X57 JF57 (g57 B).2 TwG.tw_e3
    (outs2 Pilot.Q57.o57) (outs3 Pilot.Q57.o57)
    (CompT.crep_ofT W57 (j := 2) (i := 2) (pre := 336) (F := Pilot.Fw57.f2.val) e3 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f2.property)
    (CompT.crep_ofT W57 (j := 2 + 1) (i := 3) (pre := 498) (F := Pilot.Fw57.f3.val) e4 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f3.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k34 B) (kA34 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem p45 (B : Box57) : CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd
    LinQGT57.tr LinQGT57.ti W57.TF) 4 ∧
    CompG.CompOK Pilot.Check95.p57 Pilot.Q57.o57 (CompT.dTT 57 D57 CMap57.t LinQGT57.kd LinQGT57.tr LinQGT57.ti W57.TF) (4 + 1) :=
  TwG.pairT_ok (o := Pilot.Q57.o57) (j := 4) (e := 5) (e' := 6) (g := g56) W57 X57 JF57 (g57 B).2 TwG.tw_e3
    (outs4 Pilot.Q57.o57) (outs5 Pilot.Q57.o57)
    (CompT.crep_ofT W57 (j := 4) (i := 4) (pre := 660) (F := Pilot.Fw57.f4.val) e5 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f4.property)
    (CompT.crep_ofT W57 (j := 4 + 1) (i := 5) (pre := 822) (F := Pilot.Fw57.f5.val) e6 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw57.f5.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k56 B) (kA56 B) rfl rfl
theorem lowCert57_of (hN : BridgeP.NodeSoundP Pilot.Check95.p57 Pilot.Q57.o57 291) (B : Box57) : LowCert 57 := by
  refine CompT.lowCert_ofT X57 N57 W57.TF htc57 W57.WC (by decide) LongQ57.longCert hN hslot57
    (len57 Pilot.Q57.o57) ?_
  intro j hj
  rw [hJ6] at hj
  interval_cases j
  · exact (g57 B).1
  · exact (r1 B)
  · exact (p23 B).1
  · exact (p23 B).2
  · exact (p45 B).1
  · exact (p45 B).2
theorem lowCert57 {Kc KA : ℕ} (C : NdG.NdCtx 57 Pilot.Check95.p57 Pilot.LinT.t57 Pilot.Nd57.pP ThrQ57.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p57 (Pilot.Check95.p57.outs Pilot.Q57.o57) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t57.J,
        NdG.RecP Pilot.Check95.p57 Pilot.Q57.o57 Pilot.Nd57.pP Pilot.Nd57.XsP k j)
    (B : Box57) : LowCert 57 :=
  lowCert57_of (Inst57R1.nodeSound57_r C hrec) B
end CutSound.Inst57G
end
end
section
noncomputable section
namespace CutSound.SplitB57
theorem twE3 : ChainPXS.TwOK true 3 (-1) (-1) := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
def g34 : Pilot.CheckP.CXSg := ⟨false, true, true, true, true, false, false, true, false, true, false, true, true,
  false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, false,
  true, false⟩
def g56 : Pilot.CheckP.CXSg := ⟨false, false, false, false, true, true, false, false, false, false, false, true, false,
  true, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false,
  false, true⟩
theorem wr_eq (i : ℕ) : Pilot.Q57.wr i = Pilot.Q57.o57.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG57 : Pilot.ChainH.cstU 6 29 1037643 863501 689359 515218 341075 166934 (fun cu =>
      Pilot.CheckP.bodyGT 6 29 25 81 29 1037642 863499 689356 515214 341070 166928 cu
        (Pilot.Q57.o57.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q57.o57.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitGX.gSplit4 Pilot.Nd57.xGL2.property Pilot.Nd57.xGL3.property Pilot.Nd57.xGL45.property
    Pilot.Nd57.xGL67.property Pilot.Nd57.kGL2 Pilot.Nd57.kGL3 Pilot.Nd57.kGL45 Pilot.Nd57.kGL67 Pilot.Nd57.kTk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q57.o57.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd57.xR1L2.property Pilot.Nd57.kR1L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd57.xR1L3.property Pilot.Nd57.kR1L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd57.xR1L45.property Pilot.Nd57.kR1L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok34 : ChainCXS.okOf23 true 3 6 27 g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true := by
  have h1 := SplitGX.okPF01 twE3 Pilot.Nd57.xC2PF01.property Pilot.Nd57.kC2PF01 (by norm_num)
  have h2 := SplitGX.okPF2 twE3 Pilot.Nd57.xC2PF2.property Pilot.Nd57.kC2PF2 (by norm_num)
  have h3 := SplitGX.okPG01Vr twE3 Pilot.Nd57.xC2PG01Vr.property Pilot.Nd57.kC2PG01Vr (by norm_num)
  have h4 := SplitGX.okPG2Vi twE3 Pilot.Nd57.xC2PG2Vi.property Pilot.Nd57.kC2PG2Vi (by norm_num)
  have hM := SplitGX.okC3m twE3 Pilot.Nd57.xC2L3m.property Pilot.Nd57.kC2L3m (by norm_num)
  have hk := SplitGX.okOf23_of2 h1 h2 h3 h4 hM
  rw [wr_eq 3, wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA34 : ChainCXS.okOfA true 3 6 27 g34 (Pilot.Q57.o57.getD 3 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 4 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c twE3 Pilot.Nd57.xC2L5r.property Pilot.Nd57.kC2L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 3, wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 true 3 6 27 g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have h1 := SplitGX.okPF01 twE3 Pilot.Nd57.xC3PF01.property Pilot.Nd57.kC3PF01 (by norm_num)
  have h2 := SplitGX.okPF2 twE3 Pilot.Nd57.xC3PF2.property Pilot.Nd57.kC3PF2 (by norm_num)
  have h3 := SplitGX.okPG01Vr twE3 Pilot.Nd57.xC3PG01Vr.property Pilot.Nd57.kC3PG01Vr (by norm_num)
  have h4 := SplitGX.okPG2Vi twE3 Pilot.Nd57.xC3PG2Vi.property Pilot.Nd57.kC3PG2Vi (by norm_num)
  have hM := SplitGX.okC3m twE3 Pilot.Nd57.xC3L3m.property Pilot.Nd57.kC3L3m (by norm_num)
  have hk := SplitGX.okOf23_of2 h1 h2 h3 h4 hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA true 3 6 27 g56 (Pilot.Q57.o57.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q57.o57.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c twE3 Pilot.Nd57.xC3L5r.property Pilot.Nd57.kC3L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
end CutSound.SplitB57
end
end
section
noncomputable section
namespace CutSound.SplitRecB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem g_out4 (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      [SplitGX.g2F h w b cu G,
        Pilot.ChainS.bodyG3 h w b 0 cu G (SplitGX.g2F h w b cu G) (fun _ a => a),
        SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 0,
        SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 1,
        Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G) (SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 2)
          (SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 3) (fun _ u _ => u),
        Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G) (SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 2)
          (SplitGX.g45 h w b cu G (SplitGX.g2F h w b cu G) 3) (fun _ _ u => u)] := by
  rw [SplitG.bodyGT_out]
  simp only [SplitGX.g2F, SplitGX.g45, Pilot.ChainS.bodyG2, Pilot.ChainS.bodyG3, Pilot.ChainS.bodyG45,
    Pilot.ChainS.bodyG67, Pilot.ChainS.chainG2, SplitG.chainG3x_zero, Pilot.ChainS.chainG3, Pilot.ChainS.chainG45,
    Pilot.ChainS.chainG67, Pilot.ChainH.chainG, ChainUW.natStrict_eq, List.getD_cons_zero, List.getD_cons_succ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recG4 {xa xb xc xd Na Nb Nc Nd E K E3 E4 K4 E5 E6 h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 lb hs ww
    nW : ℕ} {C2 C3 C45 C67 CS6 : List ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2])
        (Pilot.CheckP.extW lb hs ww nW C2 [f2]) [f2])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b 0 cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [f3]))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG45 h w b cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok f4 f5 f4h f5h => Pilot.CheckP.recB2 E4 K4
        (ok && Pilot.ChainS.fitW K4 [f4h, f5h]) (Pilot.CheckP.extW lb hs ww nW C45 [f4, f5]) [f4h, f5h])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E K xa) (Pilot.CheckP.fldAt E4 K4 xc) (Pilot.CheckP.fldAt E5 K4 xc)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (Pilot.CheckP.extW lb hs ww nW C67 [f6, f7]))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (hlb2 : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hNa : Na = E + K) (hNb : Nb = E3) (hNc : Nc = E4 + 2 * K4) (hNd : Nd = E6) (hE5 : E5 = E4 + 1 * K4)
    (h3w : 3 * ww ≤ 128) (hE : (lb * nW + 256 * hs) * 1 ≤ E) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4) (hE6 : (lb * nW + 256 * hs) * 2 ≤ E6)
    (hC2 : C2 = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC45 : C45 = [CS6.getD 2 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E xa) =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xb =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 1 0)) ∧
    (∃ C, C45.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 xc) =
      NdRecG.recC lb hs ww nW C (C45.getD 0 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 2 0)) ∧
    (∃ C, C45.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E4 xc) =
      NdRecG.recC lb hs ww nW C (C45.getD 1 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xd =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 xd =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0)
        ((SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 5 0)) := by
  subst hC2 hC3 hC45 hC67
  have hOB : SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T = _ :=
    (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 (fun cu => Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T
      (fun _ F => F)) h3 h4 h5 h6 h7).trans (g_out4 h w b TW B t2 t3 t4 t5 t6 t7 _ G T)
  have ea := (hxa.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG2_cps h w b _ G _)
  obtain ⟨rb2, r2⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD i 0) ea ka
    (by rw [hNa, List.length_singleton, Nat.one_mul]) hE h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have rY := rb2 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rY
  rw [rY] at hxb hxc hxd
  have eb := (hxb.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG3_cps h w b _ G _ _)
  have rB := NdRecG.fieldsC
    (fun i => (SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD (i + 1) 0) eb
    (by rw [← hNb]; exact kb) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have ec := (hxc.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG45_cps h w b _ G _ _)
  obtain ⟨rb45, r45⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD (i + 2) 0) ec kc
    (hNc.trans rfl) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 2 (by norm_num), htop 3 (by norm_num)])
  have r4 := rb45 0 (by norm_num : 0 < 2)
  have r5 := rb45 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [← hE5, SplitRec.gd1] at r5
  rw [r4, r5] at hxd
  have ed := (hxd.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG67_cps h w b _ _ _ _ _)
  have rD := NdRecG.fieldsC
    (fun i => (SplitRec.obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD (i + 4) 0) ed
    (by rw [← hNd]; exact kd) hE6 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨r2 0 (by norm_num), rB 0 (by norm_num), r45 0 (by norm_num), r45 1 (by norm_num), rD 0 (by norm_num),
    rD 1 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR67_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (f2 v4l f5h : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w cs sA f2 v4l f5h k =
      k (Pilot.ChainS.bodyR67 tau h w cs sA f2 v4l f5h (fun a _ => a))
        (Pilot.ChainS.bodyR67 tau h w cs sA f2 v4l f5h (fun _ b => b)) := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR2_L2 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR2 tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k =
      Pilot.ChainS.bodyR2 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k := by
  simp only [Pilot.ChainS.bodyR2, Pilot.ChainS.chainR2, Pilot.ChainS.cstL2, Pilot.ChainH.cstS,
    ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR3_L3r {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sAm : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k =
      Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k := by
  simp only [Pilot.ChainS.bodyR3, SplitG.chainR3x_zero, Pilot.ChainS.chainR3, Pilot.ChainS.cstL3r,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR45_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR45 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k =
      Pilot.ChainS.bodyR45 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k := by
  simp only [Pilot.ChainS.bodyR45, Pilot.ChainS.chainV24, Pilot.ChainS.chainR45, Pilot.ChainS.cstL45,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR67_L67 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k =
      Pilot.ChainS.bodyR67 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, Pilot.ChainS.cstL67,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem r_out4 (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg sAm sA : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F) =
      [Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a),
        Pilot.ChainS.bodyR3 tau h w 0 cs sAm x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun _ a => a),
        Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
          (fun _ a _ _ _ => a),
        Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
          (fun _ _ a _ _ => a),
        Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
          (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
            (fun _ _ _ a _ => a))
          (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
            (fun _ _ _ _ a => a)) (fun a _ => a),
        Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
          (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
            (fun _ _ _ a _ => a))
          (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
            (fun _ _ _ _ a => a)) (fun _ b => b)] := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, Pilot.CheckP.fixR, Pilot.ChainS.bodyR2,
    Pilot.ChainS.bodyR3, Pilot.ChainS.bodyR45, Pilot.ChainS.bodyR67, Pilot.ChainS.chainR2, SplitG.chainR3x_zero,
    Pilot.ChainS.chainR3, Pilot.ChainS.chainV24, Pilot.ChainS.chainR45, Pilot.ChainS.chainR67,
    Pilot.ChainS.flipR, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recR4 {va vb vc vd Na Nb Nc Nd E K E3 E4 K4 E5 E6 tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ}
    {C2 C3 C45 C67 CS6 : List ℕ} {neg sAm sA : Bool} {x : Pilot.Check95.WR}
    (hva : va = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 tau h w cs neg x
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2])
        (Pilot.CheckP.extW lb hs ww nW C2 [f2]) [f2])))
    (hvb : vb = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 tau h w 0 cs sAm x
      (Pilot.CheckP.fldAt E K va) (fun ok f3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [f3]))))
    (hvc : vc = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR45 tau h w cs sA x
      (Pilot.CheckP.fldAt E K va) (fun ok f4 f5 v4l f5h => Pilot.CheckP.recB2 E4 K4
        (ok && Pilot.ChainS.fitW K4 [v4l, f5h]) (Pilot.CheckP.extW lb hs ww nW C45 [f4, f5]) [v4l, f5h])))
    (hvd : vd = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR67 tau h w cs sA
      (Pilot.CheckP.fldAt E K va) (Pilot.CheckP.fldAt E4 K4 vc) (Pilot.CheckP.fldAt E5 K4 vc)
      (fun f6 f7 => Pilot.CheckP.withChk E6 true (Pilot.CheckP.extW lb hs ww nW C67 [f6, f7]))))
    (ka : Pilot.CheckP.ckTop Na va = true) (kb : Pilot.CheckP.ckTop Nb vb = true)
    (kc : Pilot.CheckP.ckTop Nc vc = true) (kd : Pilot.CheckP.ckTop Nd vd = true)
    (hNa : Na = E + K) (hNb : Nb = E3) (hNc : Nc = E4 + 2 * K4) (hNd : Nd = E6) (hE5 : E5 = E4 + 1 * K4)
    (h3w : 3 * ww ≤ 128) (hE : (lb * nW + 256 * hs) * 1 ≤ E) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4) (hE6 : (lb * nW + 256 * hs) * 2 ≤ E6)
    (hC2 : C2 = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC45 : C45 = [CS6.getD 2 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E va) =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 vb =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 1 0)) ∧
    (∃ C, C45.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 vc) =
      NdRecG.recC lb hs ww nW C (C45.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 2 0)) ∧
    (∃ C, C45.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E4 vc) =
      NdRecG.recC lb hs ww nW C (C45.getD 1 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 vd =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 vd =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 5 0)) := by
  subst hC2 hC3 hC45 hC67
  have hOB : SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x
      (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).trans (r_out4 tau h w _ neg sAm sA x)
  have ea := ((hva.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR2_L2 tau h w m2 m3 m4 m5 m6 m7 neg x _)).trans (SplitGX.bodyR2_cps tau h w _ neg x _)
  obtain ⟨rb2, r2⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0) ea ka
    (by rw [hNa, List.length_singleton, Nat.one_mul]) hE h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have rY := rb2 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rY
  rw [rY] at hvb hvc hvd
  have eb := ((hvb.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR3_L3r tau h w m2 m3 m4 m5 m6 m7 sAm x _ _)).trans (SplitGX.bodyR3_cps tau h w 0 _ sAm x _ _)
  have rB := NdRecG.fieldsC
    (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 1) 0) eb
    (by rw [← hNb]; exact kb) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have ec := ((hvc.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR45_L45 tau h w m2 m3 m4 m5 m6 m7 sA x _ _)).trans (SplitGX.bodyR45_cps tau h w _ sA x _ _)
  obtain ⟨rb45, r45⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 2) 0) ec kc
    (hNc.trans rfl) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 2 (by norm_num), htop 3 (by norm_num)])
  have r4 := rb45 0 (by norm_num : 0 < 2)
  have r5 := rb45 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [← hE5, SplitRec.gd1] at r5
  rw [r4, r5] at hvd
  have ed := ((hvd.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR67_L67 tau h w m2 m3 m4 m5 m6 m7 sA _ _ _ _)).trans (bodyR67_cps tau h w _ sA _ _ _ _)
  have rD := NdRecG.fieldsC
    (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 4) 0) ed
    (by rw [← hNd]; exact kd) hE6 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨r2 0 (by norm_num), rB 0 (by norm_num), r45 0 (by norm_num), r45 1 (by norm_num), rD 0 (by norm_num),
    rD 1 (by norm_num)⟩
def vRs (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.combVr cs (Pilot.CheckP.xsgOf true tau g)
    (Pilot.ChainS.bodyPF01 true tau h w cs g re im (fun _ a _ => a))
    (Pilot.ChainS.bodyPF01 true tau h w cs g re im (fun _ _ a => a))
    (Pilot.ChainS.bodyPG01 true tau h w cs g re im (fun _ a _ => a))
    (Pilot.ChainS.bodyPG01 true tau h w cs g re im (fun _ _ a => a)) (fun a => a)
def vIs (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.combViE cs (Pilot.CheckP.xsgOf true tau g)
    (Pilot.ChainS.bodyPF01 true tau h w cs g re im (fun _ a _ => a))
    (Pilot.ChainS.bodyPF2 true tau h w cs g re im (fun _ a => a))
    (Pilot.ChainS.bodyPG01 true tau h w cs g re im (fun _ a _ => a))
    (Pilot.ChainS.bodyPG2 true tau h w cs g re im (fun _ a => a)) (fun a => a)
def c4s (co : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (V I : ℕ) : ℕ :=
  Pilot.ChainS.chainC4c co true tau h cs w V I (fun a => a)
def c5s (co : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (V I : ℕ) : ℕ :=
  Pilot.ChainS.bodyC5c co true tau h w cs g re im (c4s false tau h w cs V I) (c4s true tau h w cs V I) (fun _ a => a)
def cxL (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : List ℕ :=
  [(vRs tau h w cs g re im + cs.ms2) &&& cs.mh2,
    (vIs tau h w cs g re im + cs.ms2) &&& cs.mh2,
    Pilot.ChainS.bodyC3c false true tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (fun _ a => a),
    Pilot.ChainS.bodyC3c true true tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (fun _ a => a),
    c4s false tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im),
    c4s true tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im),
    c5s false tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im),
    c5s true tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im),
    Pilot.ChainS.chainC6 true tau h cs w (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (c4s false tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im))
      (c4s true tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im)) (fun a _ => a),
    Pilot.ChainS.chainC6 true tau h cs w (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (c4s false tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im))
      (c4s true tau h w cs (vRs tau h w cs g re im) (vIs tau h w cs g re im)) (fun _ b => b),
    Pilot.ChainS.chainC7 true tau h cs w (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (c5s false tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im))
      (c5s true tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im)) (fun a _ => a),
    Pilot.ChainS.chainC7 true tau h cs w (vRs tau h w cs g re im) (vIs tau h w cs g re im)
      (c5s false tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im))
      (c5s true tau h w cs g re im (vRs tau h w cs g re im) (vIs tau h w cs g re im)) (fun _ b => b)]
section Out
variable {tau : ℕ} {t0 t1 : ℤ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_vR (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) : SplitRec.vR true tau h w cs g re im = vRs tau h w cs g re im := by
  simp only [SplitRec.vR, vRs, Pilot.ChainS.combV, Pilot.ChainS.combVr, Pilot.ChainS.bodyPF, Pilot.ChainS.bodyPF01,
    Pilot.ChainS.bodyPG, Pilot.ChainS.bodyPG01, Pilot.ChainS.formsW, Pilot.ChainS.formsR, Pilot.ChainS.prodC1,
    Pilot.ChainS.prodC2, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_vI (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) : SplitRec.vI true tau h w cs g re im = vIs tau h w cs g re im := by
  simp only [SplitRec.vI, vIs, Pilot.ChainS.combV, Pilot.ChainS.combViE, Pilot.ChainS.bodyPF,
    Pilot.ChainS.bodyPF01, Pilot.ChainS.bodyPF2, Pilot.ChainS.bodyPG, Pilot.ChainS.bodyPG01, Pilot.ChainS.bodyPG2,
    Pilot.ChainS.formsW, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, Pilot.ChainS.prodC2, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, cond_true]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c3r (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3 true tau h w cs g re im V I (fun _ a _ => a) =
      Pilot.ChainS.bodyC3c false true tau h w cs g re im V I (fun _ a => a) := by
  simp only [Pilot.ChainS.bodyC3, Pilot.ChainS.bodyC3c, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXr, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c3i (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3 true tau h w cs g re im V I (fun _ _ a => a) =
      Pilot.ChainS.bodyC3c true true tau h w cs g re im V I (fun _ a => a) := by
  simp only [Pilot.ChainS.bodyC3, Pilot.ChainS.bodyC3c, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXi, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_true]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c4r (ht : ChainPXS.TwOK true tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I : ℕ) :
    Pilot.ChainS.chainC4 true tau h cs w V I (fun a _ _ _ => a) =
      Pilot.ChainS.chainC4c false true tau h cs w V I (fun a => a) := by
  simp only [Pilot.ChainS.chainC4, Pilot.ChainS.chainC4c, Pilot.ChainPX.karaX, Pilot.ChainS.karaXr,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c4i (ht : ChainPXS.TwOK true tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I : ℕ) :
    Pilot.ChainS.chainC4 true tau h cs w V I (fun _ b _ _ => b) =
      Pilot.ChainS.chainC4c true true tau h cs w V I (fun a => a) := by
  simp only [Pilot.ChainS.chainC4, Pilot.ChainS.chainC4c, Pilot.ChainPX.karaX, Pilot.ChainS.karaXi,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, cond_true]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c5r (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    SplitRec.r5 true tau h w cs g re im V I =
      Pilot.ChainS.bodyC5c false true tau h w cs g re im (Pilot.ChainS.chainC4c false true tau h cs w V I (fun a => a))
        (Pilot.ChainS.chainC4c true true tau h cs w V I (fun a => a)) (fun _ a => a) := by
  simp only [SplitRec.r5, SplitRec.w4r, SplitRec.w4i, Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5,
    Pilot.ChainS.bodyC5c, Pilot.ChainS.chainC4, Pilot.ChainS.chainC4c, Pilot.ChainPX.karaX, Pilot.ChainS.karaXr,
    Pilot.ChainS.karaXi, ChainUW.natStrict_eq, SplitRec.premul_pv ht, ChainCXS.yforms_yv ht, cond_true,
    cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c5i (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    SplitRec.i5 true tau h w cs g re im V I =
      Pilot.ChainS.bodyC5c true true tau h w cs g re im (Pilot.ChainS.chainC4c false true tau h cs w V I (fun a => a))
        (Pilot.ChainS.chainC4c true true tau h cs w V I (fun a => a)) (fun _ a => a) := by
  simp only [SplitRec.i5, SplitRec.w4r, SplitRec.w4i, Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5,
    Pilot.ChainS.bodyC5c, Pilot.ChainS.chainC4, Pilot.ChainS.chainC4c, Pilot.ChainPX.karaX, Pilot.ChainS.karaXr,
    Pilot.ChainS.karaXi, ChainUW.natStrict_eq, SplitRec.premul_pv ht, ChainCXS.yforms_yv ht, cond_true,
    cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem e_c67 (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (V I P Q : ℕ) :
    Pilot.ChainS.chainC67 true tau h cs w V I (SplitRec.w4r true tau h w cs V I) (SplitRec.w4i true tau h w cs V I)
      (P &&& cs.mh7) (Q &&& cs.mh7) (fun F => F) =
      [Pilot.ChainS.chainC6 true tau h cs w V I (Pilot.ChainS.chainC4c false true tau h cs w V I (fun a => a))
          (Pilot.ChainS.chainC4c true true tau h cs w V I (fun a => a)) (fun a _ => a),
        Pilot.ChainS.chainC6 true tau h cs w V I (Pilot.ChainS.chainC4c false true tau h cs w V I (fun a => a))
          (Pilot.ChainS.chainC4c true true tau h cs w V I (fun a => a)) (fun _ b => b),
        Pilot.ChainS.chainC7 true tau h cs w V I P Q (fun a _ => a),
        Pilot.ChainS.chainC7 true tau h cs w V I P Q (fun _ b => b)] := by
  simp only [Pilot.ChainS.chainC67, Pilot.ChainS.chainC6, Pilot.ChainS.chainC7, SplitRec.w4r, SplitRec.w4i,
    Pilot.ChainS.chainC4, Pilot.ChainS.chainC4c, Pilot.ChainPX.karaX, Pilot.ChainS.karaXr, Pilot.ChainS.karaXi,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem cx_split (ht : ChainPXS.TwOK true tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX true tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F) = cxL tau h w cs g re im := by
  unfold cxL c5s c4s
  rw [SplitRec.cx_out ht h w cs g re im, e_vR ht, e_vI ht, e_c3r ht, e_c3i ht, e_c4r ht, e_c4i ht, e_c5r ht,
    e_c5i ht, e_c67 ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem obC_split (ht : ChainPXS.TwOK true tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im =
      cxL tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im :=
  (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX true tau h w cs g re im
    (fun _ F => Pilot.CheckP.bias2 cs F))).trans (cx_split ht h w _ g re im)
end Out
section Cong
variable {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF01_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPF01 eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPF01 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPF01, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF2_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyPF2 eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPF2 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPF2, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG01_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPG01 eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPG01 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPG01, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG2_L2 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyPG2 eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPG2 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPG2, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3c_L3c {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC3c co eis tau h w (Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k =
      Pilot.ChainS.bodyC3c co eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k := by
  simp only [Pilot.ChainS.bodyC3c, Pilot.ChainS.cstL3c, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5c_L45 {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC5c co eis tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k =
      Pilot.ChainS.bodyC5c co eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k := by
  simp only [Pilot.ChainS.bodyC5c, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
end Cong
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem combVr_L2 {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.ChainPX.XSg) (f1 f2 g1 g2 : ℕ) (k : ℕ → α) :
    Pilot.ChainS.combVr (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f2 g1 g2 k =
      Pilot.ChainS.combVr (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f2 g1 g2 k := by
  simp only [Pilot.ChainS.combVr, Pilot.ChainS.cstL2, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem combViE_L2 {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.ChainPX.XSg) (f1 f3 g1 g3 : ℕ) (k : ℕ → α) :
    Pilot.ChainS.combViE (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f3 g1 g3 k =
      Pilot.ChainS.combViE (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f3 g1 g3 k := by
  simp only [Pilot.ChainS.combViE, Pilot.ChainS.cstL2, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4c_L45 {α : Type} (co eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I : ℕ) (k : ℕ → α) :
    Pilot.ChainS.chainC4c co eis tau h (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k =
      Pilot.ChainS.chainC4c co eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k := by
  simp only [Pilot.ChainS.chainC4c, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC6_L47 {α : Type} (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC6 eis tau h (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k =
      Pilot.ChainS.chainC6 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k := by
  simp only [Pilot.ChainS.chainC6, Pilot.ChainS.cstL47, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC7_L67 {α : Type} (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k =
      Pilot.ChainS.chainC7 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k := by
  simp only [Pilot.ChainS.chainC7, Pilot.ChainS.cstL67, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC7_L47 {α : Type} (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k =
      Pilot.ChainS.chainC7 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I a c k := by
  simp only [Pilot.ChainS.chainC7, Pilot.ChainS.cstL47, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4c_cps {α : Type} (co : Bool) {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h : ℕ) (cs : Pilot.ChainH.CS) (w V I : ℕ) (k : ℕ → α) :
    Pilot.ChainS.chainC4c co eis tau h cs w V I k = k (Pilot.ChainS.chainC4c co eis tau h cs w V I (fun a => a)) := by
  simp only [Pilot.ChainS.chainC4c, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC6_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ)
    (cs : Pilot.ChainH.CS) (w V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC6 eis tau h cs w V I a c k =
      k (Pilot.ChainS.chainC6 eis tau h cs w V I a c (fun u _ => u))
        (Pilot.ChainS.chainC6 eis tau h cs w V I a c (fun _ u => u)) := by
  simp only [Pilot.ChainS.chainC6, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC7_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ)
    (cs : Pilot.ChainH.CS) (w V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h cs w V I a c k =
      k (Pilot.ChainS.chainC7 eis tau h cs w V I a c (fun u _ => u))
        (Pilot.ChainS.chainC7 eis tau h cs w V I a c (fun _ u => u)) := by
  simp only [Pilot.ChainS.chainC7, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c7_mask {α : Type} (eis : Bool) (tau h : ℕ) (cs : Pilot.ChainH.CS) (w V I a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h cs w V I (a &&& cs.mh7) (c &&& cs.mh7) k =
      Pilot.ChainS.chainC7 eis tau h cs w V I a c k := by
  simp only [Pilot.ChainS.chainC7, ChainUW.natStrict_eq, Nat.and_assoc, Nat.and_self]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem lev2e {vF1 vF2 vG1 vG2 NF1 NF2 NG1 NG2 EF KF XF EF2 KF2 XF2 EG KG XG EG2 KG2 XG2 aF1 aG1
    h w m2 m3 m4 m5 m6 m7 tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (hF1 : vF1 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF01 true tau h w cs g re im
      (fun ok a1 a2 => Pilot.CheckP.recB2 EF KF (ok && Pilot.ChainS.fitW KF [a1, a2]) XF [a1, a2])))
    (hF2 : vF2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF2 true tau h w cs g re im
      (fun ok a3 => Pilot.CheckP.recB2 EF2 KF2 (ok && Pilot.ChainS.fitW KF2 [a3]) XF2 [a3])))
    (hG1 : vG1 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG01 true tau h w cs g re im
      (fun ok a1 a2 => Pilot.ChainS.combVr cs (Pilot.CheckP.xsgOf true tau g) (Pilot.CheckP.fldAt EF KF vF1)
        (Pilot.CheckP.fldAt aF1 KF vF1) a1 a2
        (fun vr2 => Pilot.CheckP.recB2 EG KG (ok && Pilot.ChainS.fitW KG [vr2, a1]) XG [vr2, a1]))))
    (hG2 : vG2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG2 true tau h w cs g re im
      (fun ok a3 => Pilot.ChainS.combViE cs (Pilot.CheckP.xsgOf true tau g) (Pilot.CheckP.fldAt EF KF vF1)
        (Pilot.CheckP.fldAt EF2 KF2 vF2) (Pilot.CheckP.fldAt aG1 KG vG1) a3
        (fun vi2 => Pilot.CheckP.recB2 EG2 KG2 (ok && Pilot.ChainS.fitW KG2 [vi2]) XG2 [vi2]))))
    (kF1 : Pilot.CheckP.ckTop NF1 vF1 = true) (kF2 : Pilot.CheckP.ckTop NF2 vF2 = true)
    (kG1 : Pilot.CheckP.ckTop NG1 vG1 = true) (kG2 : Pilot.CheckP.ckTop NG2 vG2 = true)
    (nF1 : NF1 = EF + 2 * KF) (nF2 : NF2 = EF2 + 1 * KF2) (nG1 : NG1 = EG + 2 * KG) (nG2 : NG2 = EG2 + 1 * KG2)
    (xF1 : XF < 2^EF) (xF2 : XF2 < 2^EF2) (xG1 : XG < 2^EG) (xG2 : XG2 < 2^EG2)
    (eF1 : aF1 = EF + 1 * KF) (eG1 : aG1 = EG + 1 * KG) :
    Pilot.CheckP.fldAt EG KG vG1 = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im ∧
      Pilot.CheckP.fldAt EG2 KG2 vG2 = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im := by
  have eF := ((hF1.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPF01_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyPF01_cps ht h w _ g re im _)
  have okF := SplitG.ok_of_recB2 kF1 eF (nF1.trans rfl)
  obtain ⟨-, -, rbF, -⟩ := NdRecG.recB2_dec eF kF1 (nF1.trans rfl) xF1
    (SplitG.fitW_lt (ChainCXS.band_split okF).2)
  have rF0 := rbF 0 (by norm_num : 0 < 2)
  have rF1 := rbF 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rF0
  rw [← eF1, SplitRec.gd1] at rF1
  have eF2 := ((hF2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPF2_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyPF2_cps ht h w _ g re im _)
  have okF2 := SplitG.ok_of_recB2 kF2 eF2 (nF2.trans rfl)
  obtain ⟨-, -, rbF2, -⟩ := NdRecG.recB2_dec eF2 kF2 (nF2.trans rfl) xF2
    (SplitG.fitW_lt (ChainCXS.band_split okF2).2)
  have rF2 := rbF2 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rF2
  rw [rF0, rF1] at hG1
  have eG := ((((hG1.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPG01_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyPG01_cps ht h w _ g re im _)).trans
    (combVr_L2 h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _)).trans (SplitGX.combVr_cps _ _ _ _ _ _ _)
  have okG := SplitG.ok_of_recB2 kG1 eG (nG1.trans rfl)
  obtain ⟨-, -, rbG, -⟩ := NdRecG.recB2_dec eG kG1 (nG1.trans rfl) xG1
    (SplitG.fitW_lt (ChainCXS.band_split okG).2)
  have rV0 := rbG 0 (by norm_num : 0 < 2)
  have rG1 := rbG 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rV0
  rw [← eG1, SplitRec.gd1] at rG1
  rw [rF0, rF2, rG1] at hG2
  have eG2 := ((((hG2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPG2_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitGX.bodyPG2_cps ht h w _ g re im _)).trans
    (combViE_L2 h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _)).trans (SplitGX.combViE_cps _ _ _ _ _ _ _)
  have okG2 := SplitG.ok_of_recB2 kG2 eG2 (nG2.trans rfl)
  obtain ⟨-, -, rbG2, -⟩ := NdRecG.recB2_dec eG2 kG2 (nG2.trans rfl) xG2
    (SplitG.fitW_lt (ChainCXS.band_split okG2).2)
  have rV1 := rbG2 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rV1
  exact ⟨rV0, rV1⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC2x {v2 N2 E2x h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau VR VI : ℕ} {C2 CS6 : List ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.withChk E2x true
      (Pilot.CheckP.extW lb hs ww nW C2 (Pilot.CheckP.bias2 cs [VR, VI]))))
    (k2 : Pilot.CheckP.ckTop N2 v2 = true)
    (hVR : VR = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (n2 : N2 = E2x) (h3w : 3 * ww ≤ 128) (hE2 : (lb * nW + 256 * hs) * 2 ≤ E2x)
    (hC2 : C2 = [CS6.getD 0 0, CS6.getD 0 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 0 0)) ∧
    (∃ C, C2.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 1 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 1 0)) := by
  subst hC2
  rw [hVR, hVI] at h2
  have e2 := h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  rw [SplitRec.bias2_two, SplitRec.L2_ms2, SplitRec.L2_mh2] at e2
  have f2 := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD i 0) e2
    (by rw [← n2]; exact k2) hE2 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 0 (by norm_num)).1, (htop 0 (by norm_num)).2])
  exact ⟨f2 0 (by norm_num), f2 1 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC3c {v3r v3i N3r N3i E3 E3' h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau VR VI : ℕ} {C3r C3i CS6 : List ℕ}
    {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (h3r : v3r = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3c false true tau h w cs g
      re im VR VI (fun ok v => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3r [v]))))
    (h3i : v3i = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3c true true tau h w cs g
      re im VR VI (fun ok v => Pilot.CheckP.withChk E3' ok (Pilot.CheckP.extW lb hs ww nW C3i [v]))))
    (k3r : Pilot.CheckP.ckTop N3r v3r = true) (k3i : Pilot.CheckP.ckTop N3i v3i = true)
    (hVR : VR = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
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
  rw [hVR, hVI] at h3r h3i
  have e3r := ((h3r.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3c_L3c false ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC3c_cps false ht h w _ g re im _ _ _)
  have f3r := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 2) 0) e3r
    (by rw [← n3r]; exact k3r) hE3 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).1)
  have e3i := ((h3i.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3c_L3c true ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC3c_cps true ht h w _ g re im _ _ _)
  have f3i := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 3) 0) e3i
    (by rw [← n3i]; exact k3i) hE3' h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).2)
  exact ⟨f3r 0 (by norm_num), f3i 0 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC45 {v4r v4i v5r v5i N4r N4i N5r N5i E4 K4 E4' K4' E5 K5 E5' K5' h w m2 m3 m4 m5 m6 m7 lb hs ww nW
    tau VR VI : ℕ} {C4r C4i C5r C5i CS6 : List ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1)
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (h4r : v4r = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4c false true tau h cs w VR VI
      (fun v => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [v]) (Pilot.CheckP.extW lb hs ww nW C4r [v])
        [v])))
    (h4i : v4i = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4c true true tau h cs w VR VI
      (fun v => Pilot.CheckP.recB2 E4' K4' (true && Pilot.ChainS.fitW K4' [v])
        (Pilot.CheckP.extW lb hs ww nW C4i [v]) [v])))
    (h5r : v5r = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5c false true tau h w cs g
      re im (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4' K4' v4i) (fun ok v =>
        Pilot.natStrict (v &&& cs.mh7) (fun vh => Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [vh])
          (Pilot.CheckP.extW lb hs ww nW C5r [v]) [vh]))))
    (h5i : v5i = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5c true true tau h w cs g
      re im (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4' K4' v4i) (fun ok v =>
        Pilot.natStrict (v &&& cs.mh7) (fun vh => Pilot.CheckP.recB2 E5' K5' (ok && Pilot.ChainS.fitW K5' [vh])
          (Pilot.CheckP.extW lb hs ww nW C5i [v]) [vh]))))
    (k4r : Pilot.CheckP.ckTop N4r v4r = true) (k4i : Pilot.CheckP.ckTop N4i v4i = true)
    (k5r : Pilot.CheckP.ckTop N5r v5r = true) (k5i : Pilot.CheckP.ckTop N5i v5i = true)
    (hVR : VR = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (n4r : N4r = E4 + 1 * K4) (n4i : N4i = E4' + 1 * K4') (n5r : N5r = E5 + 1 * K5) (n5i : N5i = E5' + 1 * K5')
    (h3w : 3 * ww ≤ 128) (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE4' : (lb * nW + 256 * hs) * 1 ≤ E4')
    (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5) (hE5' : (lb * nW + 256 * hs) * 1 ≤ E5')
    (hC4r : C4r = [CS6.getD 2 0]) (hC4i : C4i = [CS6.getD 2 0]) (hC5r : C5r = [CS6.getD 3 0])
    (hC5i : C5i = [CS6.getD 3 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C4r.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4r) =
      NdRecG.recC lb hs ww nW C (C4r.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 4 0)) ∧
    (∃ C, C4i.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4' v4i) =
      NdRecG.recC lb hs ww nW C (C4i.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 5 0)) ∧
    (∃ C, C5r.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5r) =
      NdRecG.recC lb hs ww nW C (C5r.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 6 0)) ∧
    (∃ C, C5i.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5' v5i) =
      NdRecG.recC lb hs ww nW C (C5i.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 7 0)) ∧
    Pilot.CheckP.fldAt E4 K4 v4r = c4s false tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) ∧
    Pilot.CheckP.fldAt E4' K4' v4i = c4s true tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) ∧
    Pilot.CheckP.fldAt E5 K5 v5r = (c5s false tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7) ∧
    Pilot.CheckP.fldAt E5' K5' v5i = (c5s true tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7) := by
  subst hC4r hC4i hC5r hC5i
  rw [hVR, hVI] at h4r h4i
  have e4r := ((h4r.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC4c_L45 false true tau h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (chainC4c_cps false ht h _ w _ _ _)
  obtain ⟨rb4r, f4r⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 4) 0) e4r k4r
    (n4r.trans rfl) hE4 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 2 (by norm_num)).1)
  have r4r := rb4r 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4r
  have e4i := ((h4i.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC4c_L45 true true tau h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (chainC4c_cps true ht h _ w _ _ _)
  obtain ⟨rb4i, f4i⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 5) 0) e4i k4i
    (n4i.trans rfl) hE4' h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 2 (by norm_num)).2)
  have r4i := rb4i 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4i
  rw [r4r, r4i] at h5r h5i
  have e5r := ((h5r.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC5c_L45 false ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC5c_cps false ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, SplitRec.L45_mh7] at e5r
  obtain ⟨rb5r, f5r⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 6) 0) e5r k5r
    (n5r.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 3 (by norm_num)).1)
  have r5r := rb5r 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r5r
  have e5i := ((h5i.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC5c_L45 true ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC5c_cps true ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, SplitRec.L45_mh7] at e5i
  obtain ⟨rb5i, f5i⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 7) 0) e5i k5i
    (n5i.trans rfl) hE5' h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 3 (by norm_num)).2)
  have r5i := rb5i 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r5i
  exact ⟨f4r 0 (by norm_num), f4i 0 (by norm_num), f5r 0 (by norm_num), f5i 0 (by norm_num), r4r, r4i, r5r, r5i⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC6 {v6 N6 E6 E4 K4 E4' K4' v4r v4i h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau VR VI : ℕ}
    {C6 CS6 : List ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (h6 : v6 = Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC6 true tau h cs w VR VI
      (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4' K4' v4i)
      (fun re6 im6 => Pilot.CheckP.withChk E6 true (Pilot.CheckP.extW lb hs ww nW C6 [re6, im6]))))
    (k6 : Pilot.CheckP.ckTop N6 v6 = true)
    (hVR : VR = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (r4r : Pilot.CheckP.fldAt E4 K4 v4r = c4s false tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im))
    (r4i : Pilot.CheckP.fldAt E4' K4' v4i = c4s true tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im))
    (n6 : N6 = E6) (h3w : 3 * ww ≤ 128) (hE6 : (lb * nW + 256 * hs) * 2 ≤ E6)
    (hC6 : C6 = [CS6.getD 4 0, CS6.getD 4 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C6.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v6 =
      NdRecG.recC lb hs ww nW C (C6.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C6.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v6 =
      NdRecG.recC lb hs ww nW C (C6.getD 1 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) := by
  subst hC6
  rw [hVR, hVI, r4r, r4i] at h6
  have e6 := ((h6.trans (SplitG.cstL47_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC6_L47 true tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans (chainC6_cps ht h _ w _ _ _ _ _)
  have f6 := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 8) 0) e6
    (by rw [← n6]; exact k6) hE6 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 4 (by norm_num)).1, (htop 4 (by norm_num)).2])
  exact ⟨f6 0 (by norm_num), f6 1 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recC7 {v7 N7 E7 E5 K5 E5' K5' v5r v5i h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau VR VI : ℕ}
    {C7 CS6 : List ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK true tau t0 t1) {g : Pilot.CheckP.CXSg}
    {re im : Pilot.Check95.WR}
    (h7 : v7 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC7 true tau h cs w VR VI
      (Pilot.CheckP.fldAt E5 K5 v5r) (Pilot.CheckP.fldAt E5' K5' v5i)
      (fun re7 im7 => Pilot.CheckP.withChk E7 true (Pilot.CheckP.extW lb hs ww nW C7 [re7, im7]))))
    (k7 : Pilot.CheckP.ckTop N7 v7 = true)
    (hVR : VR = vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (hVI : VI = vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
    (r5r : Pilot.CheckP.fldAt E5 K5 v5r = (c5s false tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      g re im (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7))
    (r5i : Pilot.CheckP.fldAt E5' K5' v5i = (c5s true tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs))
      g re im (vRs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im)
      (vIs tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im) &&&
        (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7))
    (n7 : N7 = E7) (h3w : 3 * ww ≤ 128) (hE7 : (lb * nW + 256 * hs) * 2 ≤ E7)
    (hC7 : C7 = [CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C7.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v7 =
      NdRecG.recC lb hs ww nW C (C7.getD 0 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C7.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v7 =
      NdRecG.recC lb hs ww nW C (C7.getD 1 0) ((SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) := by
  subst hC7
  rw [hVR, hVI, r5r, r5i] at h7
  have e7 := (((h7.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC7_L67 true tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans (c7_mask true tau h _ w _ _ _ _ _)).trans
    (chainC7_cps ht h _ w _ _ _ _ _)
  have f7 := NdRecG.fieldsC (fun i => (SplitRec.obC true tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 10) 0) e7
    (by rw [← n7]; exact k7) hE7 h3w rfl rfl
    (fun i hi => by
      rw [obC_split ht]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 5 (by norm_num)).1, (htop 5 (by norm_num)).2])
  exact ⟨f7 0 (by norm_num), f7 1 (by norm_num)⟩
end CutSound.SplitRecB
end
end
section
noncomputable section
namespace CutSound.ThrQ63
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨46650, 1288987, 107416, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q63_r46650
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th63.c P.N (Pilot.Th63.tlWf (Pilot.Th63.sg k)) (Pilot.Th63.thWf (Pilot.Th63.sg k))
    (gBase P (Pilot.Th63.sg k)) (Pilot.Th63.sA k) (Pilot.Th63.sB k) (Pilot.Th63.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th63.chk0
  · exact Pilot.Th63.chk1
  · exact Pilot.Th63.chk2
  · exact Pilot.Th63.chk3
  · exact Pilot.Th63.chk4
  · exact Pilot.Th63.chk5
  · exact Pilot.Th63.chk6
  · exact Pilot.Th63.chk7
  · exact Pilot.Th63.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q63_r46650 1400499 10917791159313 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th63.c.R (Pilot.Th63.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q63_r46650 (by norm_num) topOk
  show Edge.ideal 46650 1400499 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th63.c.R) 1 (Edge.unit Pilot.Th63.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th63.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th63.c.R) (n := 12) (s := Pilot.Th63.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th63.c.f = Node.fac 63 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 63 = 36 by decide]
  rfl
theorem o2 : O2q 63 P 333 Pilot.Th63.tlWf Pilot.Th63.thWf :=
  ThrGen.o2_gen 63 P Pilot.Th63.c 333 Pilot.Th63.tlWf Pilot.Th63.thWf 9 Pilot.Th63.sg Pilot.Th63.sA Pilot.Th63.sB Pilot.Th63.sp Pilot.Th63.pagesAll Pilot.Th63.s3 Pilot.Th63.jb Pilot.Th63.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th63.jbOk Pilot.Th63.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th63.sp)) chks
end CutSound.ThrQ63
end
end
section
noncomputable section
namespace CutSound.S1G65
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q65.sg) := Pilot.S65.s21 ++ Pilot.S65.s22
theorem ok : segs.all (fun x => Pilot.Q65.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ Pilot.S65.ok21 Pilot.S65.ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q65.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S65.l21 ++ Pilot.S65.l22 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S65.l21 Pilot.S65.l22 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q65.okS x.1 (@sgOf Pilot.Q65.sg x) = true :=
  segbox_flags (sg := Pilot.Q65.sg) (okS := Pilot.Q65.okS) segs ok
theorem cover : Edge.Covers 102000 1 (Edge.unit Pilot.Q65.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 102000 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 102000 by norm_num)
    (show (1 : ℝ) / 102000 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q65.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 102000) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 102000) ≤ ((Pilot.Q65.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q65.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 65 / 2 * 2 + 1 = 65 := by norm_num
theorem hq3 : 3 ≤ 65 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 65).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 10, 9, 7, 6, 4, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 10, 9, 7, 6, 4, 3], (HEdge.mhi Pilot.Q65.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q65.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 10, 9, 7, 6, 4, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q65.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q65.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def uOk : uOkQ 65 29 9 26 Pilot.Q65.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q65.us.length * 127 < 2^16 := by decide +kernel
theorem okU {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 26 1392 x.1 (Pilot.SegP.segRecU 65 Pilot.Q65.seed 1000000001 127880 26 29 9 Pilot.Q65.us x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q65.okS sgOf Pilot.Q65.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16] at h
  exact h
theorem cls {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ segs) {c : ℕ} (hc : c < Pilot.Q65.us.length) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * (29 * c))) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * 29) =
      triW x.1 29 9 (Nat.mod (x.2.2.2.1 - 3 * 127880) 3) (bcnt 65 102000 1000000001 x.1 x.2.2.2.1) (Pilot.Q65.us.getD c 0) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q65.sg
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16]
  exact SegPBatch.batchU_class cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk (okU hx) hc
theorem tslice {x : Pilot.SegBox Pilot.Q65.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * (29 * Pilot.Q65.us.length))) &&&
        Pilot.lowMask ((1 <<< x.1) * 26) = tslW x.1 26 Pilot.Q65.us (bcnt 65 102000 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q65.sg
  rw [CutSound.SegQB.segRecUB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk t16]
  exact SegPBatch.batchU_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap uOk (okU hx)
end CutSound.S1G65
end
end
section
namespace CutSound.LinQGT81
def kd : List ℕ := [0, 0, 3, 2, 3, 2]
def tr : List ℤ := [1, 1, 0, 1, 0, 1]
def ti : List ℤ := [0, 0, 1, 0, 1, 0]
def gs : List ℕ := [1]
def pa : List ℕ := [27, 0, 1, 28, 29, 2, 3, 30, 31, 4, 5, 32, 33, 6, 7, 34, 35, 8, 9, 36, 37, 10, 11, 38, 39, 12, 13, 40, 41, 14, 15, 42, 43, 16, 17, 44, 45, 18, 19, 46, 47, 20, 21, 48, 49, 22, 23, 50, 51, 24, 25, 52, 53, 26]
def pg : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def dp : List ℕ := [53, 0, 1, 22, 15, 2, 23, 12, 7, 16, 3, 32, 47, 24, 13, 10, 45, 8, 17, 36, 19, 4, 33, 38, 41, 48, 25, 52, 21, 14, 11, 6, 31, 46, 9, 44, 35, 18, 37, 40, 51, 20, 5, 30, 43, 34, 39, 50, 29, 42, 49, 28, 27, 26]
def dvd : 81 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t81 81 = true := by decide +kernel
def gen : MulGenT.genBT Pilot.LinT.t81 81 9 kd tr ti gs pa pg dp = true := by decide +kernel
def mul : LaneQT.mulBT Pilot.LinT.t81 81 9 kd tr ti = true := MulGenT.mulBT_of_gen res gen
def kds : ∀ j < Pilot.LinT.t81.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)) := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t81 kd = true := by decide +kernel
end CutSound.LinQGT81
end
