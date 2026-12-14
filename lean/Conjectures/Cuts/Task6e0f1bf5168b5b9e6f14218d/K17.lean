import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd57x3
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
section
noncomputable section
namespace CutSound.Inst95N
theorem C95 : NdG.NdCtx 95 Pilot.Check95.p95 Pilot.LinT.t95 Pilot.Nd95.pP ThrQ95.P 3 2 where
  pq := rfl
  ht := rfl
  hN := by decide +kernel
  J0 := by decide +kernel
  hKc := by norm_num
  hhs := rfl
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
def ws95 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 14, 28, 29]⟩, ⟨0, 0, 16379, 16384, 0, [42, 43, 57, 71]⟩,
   ⟨0, 0, 16379, 16384, 1, [1, 13, 15, 27]⟩, ⟨0, 0, 16379, 16384, 1, [44, 56, 58, 70]⟩,
   ⟨0, 0, 16379, 16384, 2, [3, 17, 26, 31]⟩, ⟨0, 0, 16379, 16384, 2, [40, 45, 54, 68]⟩,
   ⟨0, 0, 16379, 16384, 3, [6, 8, 20, 34]⟩, ⟨0, 0, 16379, 16384, 3, [37, 51, 63, 65]⟩,
   ⟨0, 0, 16379, 16384, 4, [2, 12, 16, 30]⟩, ⟨0, 0, 16379, 16384, 4, [41, 55, 59, 69]⟩,
   ⟨0, 0, 16379, 16384, 5, [4, 10, 24, 33]⟩, ⟨0, 0, 16379, 16384, 5, [38, 47, 61, 67]⟩,
   ⟨0, 0, 16379, 16384, 6, [5, 9, 19, 23]⟩, ⟨0, 0, 16379, 16384, 6, [48, 52, 62, 66]⟩,
   ⟨0, 0, 16379, 16384, 7, [11, 18, 25, 32]⟩, ⟨0, 0, 16379, 16384, 7, [39, 46, 53, 60]⟩,
   ⟨0, 0, 16379, 16384, 8, [7, 21, 22, 35]⟩, ⟨0, 0, 16379, 16384, 8, [36, 49, 50, 64]⟩,
   ⟨0, 16379, 16379, 16384, 0, [0, 14, 28, 29]⟩, ⟨0, 16379, 16379, 16384, 0, [42, 43, 57, 71]⟩,
   ⟨0, 16379, 16379, 16384, 1, [1, 13, 15, 27]⟩, ⟨0, 16379, 16379, 16384, 1, [44, 56, 58, 70]⟩,
   ⟨0, 16379, 16379, 16384, 2, [3, 17, 26, 31]⟩, ⟨0, 16379, 16379, 16384, 2, [40, 45, 54, 68]⟩,
   ⟨0, 16379, 16379, 16384, 3, [6, 8, 20, 34]⟩, ⟨0, 16379, 16379, 16384, 3, [37, 51, 63, 65]⟩,
   ⟨0, 16379, 16379, 16384, 4, [2, 12, 16, 30]⟩, ⟨0, 16379, 16379, 16384, 4, [41, 55, 59, 69]⟩,
   ⟨0, 16379, 16379, 16384, 5, [4, 10, 24, 33]⟩, ⟨0, 16379, 16379, 16384, 5, [38, 47, 61, 67]⟩,
   ⟨0, 16379, 16379, 16384, 6, [5, 9, 19, 23]⟩, ⟨0, 16379, 16379, 16384, 6, [48, 52, 62, 66]⟩,
   ⟨0, 16379, 16379, 16384, 7, [11, 18, 25, 32]⟩, ⟨0, 16379, 16379, 16384, 7, [39, 46, 53, 60]⟩,
   ⟨0, 16379, 16379, 16384, 8, [7, 21, 22, 35]⟩, ⟨0, 16379, 16379, 16384, 8, [36, 49, 50, 64]⟩,
   ⟨0, 32758, 16379, 16384, 0, [0, 14, 28, 29]⟩, ⟨0, 32758, 16379, 16384, 0, [42, 43, 57, 71]⟩,
   ⟨0, 32758, 16379, 16384, 1, [1, 13, 15, 27]⟩, ⟨0, 32758, 16379, 16384, 1, [44, 56, 58, 70]⟩,
   ⟨0, 32758, 16379, 16384, 2, [3, 17, 26, 31]⟩, ⟨0, 32758, 16379, 16384, 2, [40, 45, 54, 68]⟩,
   ⟨0, 32758, 16379, 16384, 3, [6, 8, 20, 34]⟩, ⟨0, 32758, 16379, 16384, 3, [37, 51, 63, 65]⟩,
   ⟨0, 32758, 16379, 16384, 4, [2, 12, 16, 30]⟩, ⟨0, 32758, 16379, 16384, 4, [41, 55, 59, 69]⟩,
   ⟨0, 32758, 16379, 16384, 5, [4, 10, 24, 33]⟩, ⟨0, 32758, 16379, 16384, 5, [38, 47, 61, 67]⟩,
   ⟨0, 32758, 16379, 16384, 6, [5, 9, 19, 23]⟩, ⟨0, 32758, 16379, 16384, 6, [48, 52, 62, 66]⟩,
   ⟨0, 32758, 16379, 16384, 7, [11, 18, 25, 32]⟩, ⟨0, 32758, 16379, 16384, 7, [39, 46, 53, 60]⟩,
   ⟨0, 32758, 16379, 16384, 8, [7, 21, 22, 35]⟩, ⟨0, 32758, 16379, 16384, 8, [36, 49, 50, 64]⟩,
   ⟨0, 49137, 2443, 2448, 0, [0, 14, 28, 29]⟩, ⟨0, 49137, 2443, 2448, 0, [42, 43, 57, 71]⟩,
   ⟨0, 49137, 2443, 2448, 1, [1, 13, 15, 27]⟩, ⟨0, 49137, 2443, 2448, 1, [44, 56, 58, 70]⟩,
   ⟨0, 49137, 2443, 2448, 2, [3, 17, 26, 31]⟩, ⟨0, 49137, 2443, 2448, 2, [40, 45, 54, 68]⟩,
   ⟨0, 49137, 2443, 2448, 3, [6, 8, 20, 34]⟩, ⟨0, 49137, 2443, 2448, 3, [37, 51, 63, 65]⟩,
   ⟨0, 49137, 2443, 2448, 4, [2, 12, 16, 30]⟩, ⟨0, 49137, 2443, 2448, 4, [41, 55, 59, 69]⟩,
   ⟨0, 49137, 2443, 2448, 5, [4, 10, 24, 33]⟩, ⟨0, 49137, 2443, 2448, 5, [38, 47, 61, 67]⟩,
   ⟨0, 49137, 2443, 2448, 6, [5, 9, 19, 23]⟩, ⟨0, 49137, 2443, 2448, 6, [48, 52, 62, 66]⟩,
   ⟨0, 49137, 2443, 2448, 7, [11, 18, 25, 32]⟩, ⟨0, 49137, 2443, 2448, 7, [39, 46, 53, 60]⟩,
   ⟨0, 49137, 2443, 2448, 8, [7, 21, 22, 35]⟩, ⟨0, 49137, 2443, 2448, 8, [36, 49, 50, 64]⟩]
theorem chks95 : ∀ w ∈ ws95, NdG.ChkTrue Pilot.Nd95.pP Pilot.LinT.t95 Pilot.Nd95.XsP Pilot.Nd95.R1P ThrQ95.P
    Pilot.Th95.tlWf Pilot.Th95.thWf w := by
  simp only [ws95, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_1_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_1_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_2_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_3_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_3_37,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_4_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_5_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_5_38,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_6_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_6_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_7_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_7_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_8_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_0_8_36,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_1_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_1_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_2_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_3_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_3_37,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_4_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_5_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_5_38,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_6_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_6_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_7_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_7_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_8_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_1_8_36,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_1_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_1_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_2_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_3_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_3_37,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_4_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_5_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_5_38,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_6_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_6_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_7_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_7_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_8_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_2_8_36,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_0_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_1_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_1_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_2_3,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_2_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_3_6,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_3_37,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_4_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_4_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_5_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_5_38,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_6_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_6_48,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_7_11,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_7_39,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_8_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd95.chk0_3_8_36,
    fun _ h => by simp at h⟩
theorem slots95 : ∀ w ∈ ws95, w.b < Pilot.Check95.p95.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t95.nc ∧ Pilot.Check95.p95.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def coverB : Bool :=
  (List.range Pilot.LinT.t95.nc).all fun x => (List.range ThrQ95.P.G).all fun g => (List.range 4).all fun s =>
    ws95.any fun w => w.xs.any (fun y => y == x) && w.g == g && w.gb == ThrQ95.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ95.P.st * (g + 1)) (ThrQ95.P.N + 1) - (ThrQ95.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover95 : ∀ x < Pilot.LinT.t95.nc, ∀ g < ThrQ95.P.G, ∀ s < (fun _ : ℕ => 4) g, ∃ w ∈ ws95, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ95.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ95.P.st * (g + 1)) (ThrQ95.P.N + 1) - (ThrQ95.P.st * g + 16379 * s)) := by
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
theorem hS95 : ∀ g < ThrQ95.P.G, min (ThrQ95.P.st * (g + 1)) (ThrQ95.P.N + 1) ≤
    ThrQ95.P.st * g + 16379 * (fun _ : ℕ => 4) g := by
  decide +kernel
theorem nodeSound95_of
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t95.J,
        NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
      ∀ j < Pilot.LinT.t95.J,
        NdG.REC1 Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 Pilot.Nd95.pP Pilot.Nd95.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p95 Pilot.Q95.o95 237 :=
  NdG.nodeSound_of C95
    (⟨hrec, hrec1, chks95, slots95, cover95, hS95, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 Pilot.Nd95.pP Pilot.Nd95.XsP Pilot.Nd95.R1P
        ThrQ95.P Pilot.Th95.tlWf Pilot.Th95.thWf ws95 16379 (fun _ : ℕ => 4))
    ThrQ95.o1 ThrQ95.o2
end CutSound.Inst95N
end
end
section
noncomputable section
namespace CutSound.Inst95R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q95.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 1 []).getD 0 0 = (o.getD 7 Pilot.Q95.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 2 []).getD 0 0 = (o.getD 8 Pilot.Q95.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 3 []).getD 0 0 = (o.getD 4 Pilot.Q95.wz).A := rfl
theorem oA4 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 4 []).getD 0 0 = (o.getD 5 Pilot.Q95.wz).A := rfl
theorem oA5 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 5 []).getD 0 0 = (o.getD 6 Pilot.Q95.wz).A := rfl
theorem oA6 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 6 []).getD 0 0 = (o.getD 2 Pilot.Q95.wz).A := rfl
theorem oA7 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p95.outs o).getD 7 []).getD 0 0 = (o.getD 3 Pilot.Q95.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q95.o95.getD e Pilot.Q95.wz).A = (Pilot.Q95.wr e).A := rfl
theorem hJ : Pilot.LinT.t95.J = 8 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 8) : j < Pilot.LinT.t95.J := lt_of_lt_of_eq h hJ.symm
theorem bias1 {j : ℕ} (h : j < 8) (h0 : j ≠ 0) : Pilot.LinT.t95.biasA j = 1 :=
  Inst95N.C95.hbi1 j (jlt h) h0
theorem box0 : Pilot.Nd95.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p95.hs)
    [NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 0,
     NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p95) (o := Pilot.Q95.o95) (t := Pilot.LinT.t95) (R1s := Pilot.Nd95.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd95.x1a.property rfl rfl rfl rfl
    rfl rfl Inst95N.C95.hbi0 rfl ((oA0 Pilot.Q95.o95).trans (wrA 1))
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA1 Pilot.Q95.o95).trans (wrA 7))
theorem box1 : Pilot.Nd95.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p95.hs)
    [NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 2,
     NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p95) (o := Pilot.Q95.o95) (t := Pilot.LinT.t95) (R1s := Pilot.Nd95.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd95.x1b.property rfl rfl rfl rfl
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA2 Pilot.Q95.o95).trans (wrA 8))
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA3 Pilot.Q95.o95).trans (wrA 4))
theorem box2 : Pilot.Nd95.R1P.getD 2 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p95.hs)
    [NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 4,
     NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 5] :=
  NdRec1G.box_of (p := Pilot.Check95.p95) (o := Pilot.Q95.o95) (t := Pilot.LinT.t95) (R1s := Pilot.Nd95.R1P)
    (i := 2) (j1 := 4) (j2 := 5) Pilot.Nd95.x1c.property rfl rfl rfl rfl
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA4 Pilot.Q95.o95).trans (wrA 5))
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA5 Pilot.Q95.o95).trans (wrA 6))
theorem box3 : Pilot.Nd95.R1P.getD 3 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p95.hs)
    [NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 6,
     NdRec1G.RB Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 7] :=
  NdRec1G.box_of (p := Pilot.Check95.p95) (o := Pilot.Q95.o95) (t := Pilot.LinT.t95) (R1s := Pilot.Nd95.R1P)
    (i := 3) (j1 := 6) (j2 := 7) Pilot.Nd95.x1d.property rfl rfl rfl rfl
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA6 Pilot.Q95.o95).trans (wrA 2))
    rfl rfl (bias1 (by decide) (by decide)) rfl ((oA7 Pilot.Q95.o95).trans (wrA 3))
theorem hrec1_95 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
    ∀ j < Pilot.LinT.t95.J,
      NdG.REC1 Pilot.Check95.p95 Pilot.Q95.o95 Pilot.LinT.t95 Pilot.Nd95.pP Pilot.Nd95.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair Inst95N.C95 hl (R1s := Pilot.Nd95.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair Inst95N.C95 hl (R1s := Pilot.Nd95.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  have b2 := NdRec1G.rec1_pair Inst95N.C95 hl (R1s := Pilot.Nd95.R1P) (i := 2) (j1 := 4) (j2 := 5)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box2
  have b3 := NdRec1G.rec1_pair Inst95N.C95 hl (R1s := Pilot.Nd95.R1P) (i := 3) (j1 := 6) (j2 := 7)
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
theorem nodeSound95_r
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t95.J,
        NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p95 Pilot.Q95.o95 237 :=
  Inst95N.nodeSound95_of hrec hrec1_95
end CutSound.Inst95R1
end
end
section
namespace CutSound.Period
open Finset Word
theorem small_mod {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
def cumulative (f : ℕ → ℕ) (i : ℕ) := total f (i+1)
theorem telescope (w n : ℕ) (f : ℕ → ℕ) :
    packed w n (cumulative f)*(2^w-1) + packed w n f = (2^w)^n * total f n := by
  induction n with
  | zero => simp [packed,word,total]
  | succ n ih =>
    have hb : 2^w = (2^w-1)+1 := by have := Nat.two_pow_pos w; omega
    have hz : cumulative f n = total f n + f n := by simp [cumulative,total,sum_range_succ]
    simp only [packed,word,sum_range_succ,Nat.add_mul] at ih ⊢
    change _ = (2^w)^(n+1) * cumulative f n
    rw [pow_succ]
    calc
      _ = (∑ j ∈ range n, cumulative f j*(2^w)^j)*(2^w-1) +
          (∑ j ∈ range n, f j*(2^w)^j) + cumulative f n*(2^w)^n*(2^w-1) + f n*(2^w)^n := by ring
      _ = (2^w)^n * cumulative f n + cumulative f n*(2^w)^n*(2^w-1) := by rw [ih,hz]; ring
      _ = (2^w)^n * 2^w * cumulative f n := by
        obtain ⟨m, hm⟩ : ∃ m, 2^w = m+1 := ⟨2^w-1, hb⟩
        rw [hm, Nat.add_sub_cancel]; ring
def prefixW (w n x : ℕ) :=
  (((Nat.mod x ((1 <<< w)-1)) <<< (w*n)) - x) / ((1 <<< w)-1)
theorem prefix_eq {w : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (n : ℕ) (small : total f n < 2^w-1) :
    prefixW w n (packed w n f) = packed w n (cumulative f) := by
  have mod := word_mod w n f
  change Nat.mod _ _ = Nat.mod _ _ at mod
  rw [small_mod small] at mod
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  rw [prefixW,Nat.one_shiftLeft,mod,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (total f n),← telescope,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ pos]
theorem total_cap {f : ℕ → ℕ} {n L : ℕ} (h : ∀ i < n, f i ≤ L) : total f n ≤ n*L := by
  exact (sum_le_sum (g:=fun _ => L) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)
theorem tagged_le {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i<n, f i < 2^(w-1)) (hg : ∀ i<n, g i < 2^(w-1))
    (ok : ((ones w n * 2^(w-1) + packed w n g - packed w n f) &&& (ones w n * 2^(w-1))) =
      ones w n * 2^(w-1)) {i : ℕ} (hi : i<n) : f i ≤ g i := by
  have pow2 : 2^w = 2^(w-1)+2^(w-1) := by
    conv_lhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
  have large (j : ℕ) (hj : j<n) : f j ≤ 2^(w-1)+g j := by have := hf j hj; omega
  let diff := fun j => 2^(w-1)+g j-f j
  have fit : Fits w n diff := by intro j hj; dsimp [diff]; have := hg j hj; omega
  have mid : 2^(w-1) < 2^w := by have := Nat.two_pow_pos (w-1); omega
  rw [constant_eq _ _ _ hw,pack_add,pack_sub _ _ _ _ large] at ok
  change (packed w n diff &&& packed w n (fun _ => 2^(w-1))) = packed w n (fun _ => 2^(w-1)) at ok
  have bit := congrArg (fun v : ℕ => v.testBit (w*i+(w-1))) ok
  have hj : w-1<w := by omega
  rw [Nat.testBit_and,word_testBit diff fit hi hj,word_testBit (fun _ => 2^(w-1)) (fun _ _ => mid) hi hj] at bit
  simp only [Nat.testBit_two_pow,decide_true,eq_self,Bool.and_true] at bit
  by_contra! bad
  have small : diff i < 2^(w-1) := by dsimp [diff]; omega
  rw [Nat.testBit_lt_two_pow small] at bit
  contradiction
def mark (w V p : ℕ) := ones (w*p) (V/p) <<< (w*(p-1))
def multiple (p i : ℕ) : ℕ := if p ∣ i+1 then 1 else 0
def flag (v i : ℕ) : ℕ := if (i+1).Coprime v then 1 else 0
def prefixCount (v n : ℕ) := total (flag v) n
private theorem mark_blocks (w p k : ℕ) (wp : 0 < w) (hp : 0 < p) :
    packed w (k*p) (multiple p) = packed (w*p) k (fun _ => 1) * (2^w)^(p-1) := by
  induction k with
  | zero => simp [packed,word]
  | succ k ih =>
    have tail : word (2^w) p (fun j => multiple p (k*p+j)) = (2^w)^(p-1) := by
      unfold word
      rw [sum_eq_single_of_mem (p-1) (mem_range.mpr (by omega) : p-1 ∈ range p)]
      · have h : p ∣ k*p+(p-1)+1 := by
          rw [show k*p+(p-1)+1 = (k+1)*p by rw [Nat.succ_mul]; omega]
          exact dvd_mul_left _ _
        simp [multiple,h]
      · intro i hi hne
        have lt := mem_range.mp hi
        have h : ¬ p ∣ k*p+i+1 := by
          intro h
          rw [Nat.add_assoc] at h
          have hd : p ∣ i+1 := (Nat.dvd_add_iff_right (dvd_mul_left p k)).mpr h
          have ge := Nat.le_of_dvd (Nat.succ_pos i) hd
          omega
        simp [multiple,h]
    rw [Nat.succ_mul]
    change word (2^w) (k*p+p) (multiple p) = _
    rw [Word.word_split,tail]
    change packed w (k*p) (multiple p) + _ = _
    rw [ih]
    have add_one : packed (w*p) (k+1) (fun _ => 1) =
        packed (w*p) k (fun _ => 1) + (2^(w*p))^k := by simp [packed,word,sum_range_succ]
    rw [add_one,Nat.add_mul,← pow_mul,← pow_mul,show w*(k*p) = (w*p)*k by ring]
    rw [pow_mul 2 (w*p) k]
theorem mark_eq {w V p : ℕ} (wp : 0 < w) (hp : 0 < p) (hd : p ∣ V) :
    mark w V p = packed w V (multiple p) := by
  rw [mark,ones_eq _ _ (Nat.mul_pos wp hp),Nat.shiftLeft_eq,pow_mul]
  rw [← mark_blocks w p (V/p) wp hp,Nat.div_mul_cancel hd]
def sieve (w V : ℕ) : List ℕ → ℕ
  | [] => ones w V
  | p::ps => sieve w V ps &&& (ones w V - mark w V p)
theorem sieve_eq {w V : ℕ} (hw : 0 < w) (ps : List ℕ) (pr : ∀ p ∈ ps, Nat.Prime p)
    (divs : ∀ p ∈ ps, p ∣ V) : sieve w V ps = packed w V (flag ps.prod) := by
  have onefit : 1 < 2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  induction ps with
  | nil =>
    rw [sieve,ones_eq _ _ hw]
    apply pack_congr
    intro i _
    simp [flag]
  | cons p ps ih =>
    have hp := pr p List.mem_cons_self
    have hm (i : ℕ) (_ : i < V) : multiple p i ≤ 1 := by unfold multiple; split <;> decide
    rw [sieve,ih (fun t ht => pr t (List.mem_cons_of_mem _ ht))
        (fun t ht => divs t (List.mem_cons_of_mem _ ht)),
      ones_eq _ _ hw,mark_eq hw hp.pos (divs _ List.mem_cons_self),pack_sub _ _ _ _ hm]
    rw [word_and hw _ _ (fun i _ => by unfold flag; split <;> omega)
      (fun i _ => by have := Nat.sub_le 1 (multiple p i); omega)]
    apply pack_congr
    intro i _
    have hcop : (i+1).Coprime p ↔ ¬p ∣ i+1 := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ i+1 <;> by_cases hc : (i+1).Coprime ps.prod <;>
      simp [flag,multiple,hd,hc,hcop,Nat.coprime_mul_iff_right] <;> split <;> decide
def test (V ph A B : ℕ) (ps : List ℕ) : Bool :=
  let one := ones 48 V
  let x := sieve 48 V ps
  let p := V*prefixW 48 V x
  let k := ph*prefixW 48 V one
  let t := one*2^47
  (Nat.mod x (2^48-1) == ph) &&
    (((t+(one*A+p)-k) &&& t) == t) &&
    (((t+(one*B+k)-p) &&& t) == t)
structure Bounds (V ph A B : ℕ) : Prop where
  full : prefixCount V V = ph
  lower : ∀ n, ph*n ≤ V*prefixCount V n + A
  upper : ∀ n, V*prefixCount V n ≤ ph*n + B
theorem prefix_le (v n : ℕ) : prefixCount v n ≤ n := by
  have h (i : ℕ) (_ : i<n) : flag v i ≤ 1 := by unfold flag; split <;> decide
  simpa [prefixCount] using total_cap h
theorem prefix_period (V n : ℕ) : prefixCount V (V+n) = prefixCount V V + prefixCount V n := by
  have shift (j : ℕ) : flag V (V+j) = flag V j := by
    have c : (V+j+1).Coprime V ↔ (j+1).Coprime V := by
      rw [show V+j+1=(j+1)+V by omega]
      simp only [Nat.Coprime,Nat.gcd_add_self_left]
    simp only [flag,c]
  simp only [prefixCount,total,sum_range_add,shift]
theorem prefix_cycles (V k r : ℕ) :
    prefixCount V (k*V+r) = k*prefixCount V V+prefixCount V r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k+1)*V+r=V+(k*V+r) by ring,prefix_period,ih]; ring
theorem test_sound {V ph A B : ℕ} {ps : List ℕ} (hV : 0 < V) (eqn : ps.prod=V)
    (primes : ∀ p ∈ ps, p.Prime) (divs : ∀ p ∈ ps, p ∣ V)
    (cap : V < 2^48-1) (smallA : V*V+A < 2^47) (smallB : V*V+B < 2^47)
    (ok : test V ph A B ps = true) : Bounds V ph A B := by
  have sx : sieve 48 V ps = packed 48 V (flag V) := by simpa only [eqn] using sieve_eq (by decide) ps primes divs
  have fit : total (flag V) V < 2^48-1 := (prefix_le V V).trans_lt cap
  have rs : Nat.mod (packed 48 V (flag V)) (2^48-1) = total (flag V) V :=
    (show Nat.mod _ _ = Nat.mod _ _ from word_mod 48 V (flag V)).trans (Nat.mod_eq_of_lt fit)
  simp only [test,Bool.and_eq_true_iff,beq_iff_eq,sx,rs] at ok
  have full : prefixCount V V = ph := ok.1.1
  have phV : ph ≤ V := full ▸ prefix_le V V
  have rank : V*prefixW 48 V (packed 48 V (flag V)) = packed 48 V (fun j => V*prefixCount V (j+1)) := by
    rw [prefix_eq (by decide) _ _ fit,scale_pack]; rfl
  have indices : ph*prefixW 48 V (ones 48 V) = packed 48 V (fun j => ph*(j+1)) := by
    rw [ones_eq _ _ (by decide),prefix_eq (by decide) _ _ (by simpa [total] using cap),scale_pack]
    simp [cumulative,total]
  have smallC (j : ℕ) (hj : j < V) : V*prefixCount V (j+1) ≤ V*V :=
    Nat.mul_le_mul_left _ ((prefix_le V _).trans (by omega))
  have smallT (j : ℕ) (hj : j < V) : ph*(j+1) ≤ V*V := Nat.mul_le_mul phV (by omega)
  have loc : ∀ n ≤ V, ph*n ≤ V*prefixCount V n + A ∧ V*prefixCount V n ≤ ph*n + B := by
    intro n hn
    cases n with
    | zero => simp [prefixCount,total]
    | succ i =>
      have hi : i<V := by omega
      have low := ok.1.2
      have up := ok.2
      rw [rank,indices,constant_eq 48 V A (by decide),pack_add] at low
      rw [rank,indices,constant_eq 48 V B (by decide),pack_add] at up
      have l := tagged_le (by decide : 0 < 48) (fun j => ph*(j+1)) (fun j => A+V*prefixCount V (j+1))
        (fun j hj => (smallT j hj).trans_lt (by omega))
        (fun j hj => by have := smallC j hj; omega) low hi
      have u := tagged_le (by decide : 0 < 48) (fun j => V*prefixCount V (j+1)) (fun j => B+ph*(j+1))
        (fun j hj => (smallC j hj).trans_lt (by omega))
        (fun j hj => by have := smallT j hj; omega) up hi
      exact ⟨by simpa [Nat.add_comm] using l, by simpa [Nat.add_comm] using u⟩
  have alln (n : ℕ) : ph*n ≤ V*prefixCount V n+A ∧ V*prefixCount V n ≤ ph*n+B := by
    let k := n/V
    let r := Nat.mod n V
    have base := loc r (Nat.mod_lt n hV).le
    have splitn : k*V+r=n := Nat.div_add_mod' n V
    have eqc : prefixCount V n = k*ph+prefixCount V r := by
      calc _ = prefixCount V (k*V+r) := congrArg _ splitn.symm
           _ = _ := by rw [prefix_cycles,full]
    rw [eqc]
    have w : ph*n = ph*(k*V+r) := congrArg (ph*·) splitn.symm
    constructor <;> nlinarith only [base.1,base.2,w]
  exact ⟨full,fun n => (alln n).1,fun n => (alln n).2⟩
end CutSound.Period
namespace CutSound.Period
open Finset Density Word
theorem count_translate {q V a s : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (hqv : q.Coprime V) (hs : q*(s+1) ≡ a [MOD V]) (n : ℕ) :
    count q (q*V) a n + prefixCount V s = prefixCount V (s+Rank.rank0 q a n) := by
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e : a=0 := by omega
    subst a
    have : q=1 := by simpa using hc
    omega
  have rem (i : ℕ) : Nat.mod (q*i+a) q = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
  have cop (i : ℕ) : (q*i+a).Coprime (q*V) ↔ (s+i+1).Coprime V := by
    have he : q*i+a ≡ q*(s+i+1) [MOD V] := by
      rw [show q*(s+i+1) = q*i + q*(s+1) by ring]
      exact hs.symm.add_left _
    have hq' : (q*i+a).Coprime q := by
      change Nat.gcd (q*i+a) q = 1
      have red : Nat.gcd (q*i+a) q = Nat.gcd (Nat.mod (q*i+a) q) q :=
        (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      rw [red,rem]
      exact hc
    have hV : (q*i+a).Coprime V ↔ (q*(s+i+1)).Coprime V := by simp only [Nat.Coprime,he.gcd_eq]
    rw [Nat.coprime_mul_iff_right,and_iff_right hq',hV,Nat.coprime_mul_iff_left,and_iff_right hqv]
  let N := Rank.rank0 q a n
  let T := (range N).filter fun i => (s+i+1).Coprime V
  have card : T.card = count q (q*V) a n := by
    change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
    rw [Nat.floor_natCast]
    apply card_bij (fun i _ => q*i+a)
    · intro i hi
      obtain ⟨ri,ci⟩ := mem_filter.mp hi
      have h := mem_range.mp ri
      have le := (Nat.le_div_iff_mul_le hq0).mp (show i+1 ≤ (n+q-a)/q from h)
      rw [Nat.succ_mul,Nat.mul_comm i q] at le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(cop i).2 ci,rem i⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
    · intro m hm
      obtain ⟨⟨_,le⟩,cm,rm⟩ := (by simpa only [mem_filter,mem_Icc] using hm :
        (1 ≤ m ∧ m ≤ n) ∧ m.Coprime (q*V) ∧ Nat.mod m q = a)
      have em : q*(m/q)+a=m := by
        have eqn : q*(m/q)+Nat.mod m q=m := Nat.div_add_mod m q
        rwa [rm] at eqn
      have hc' : (q*(m/q)+a).Coprime (q*V) := by rw [em]; exact cm
      refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_,(cop _).1 hc'⟩,em⟩
      change m/q+1 ≤ (n+q-a)/q
      apply (Nat.le_div_iff_mul_le hq0).2
      rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
      omega
  rw [← card,Nat.add_comm]
  simp only [prefixCount,total,sum_range_add,T,card_filter,flag,N]
theorem scaled_bound {Q V p e s N a C cs cu t A B : ℝ}
    (hQ : 0 < Q) (hV : 0 < V) (hp : 0 ≤ p) (hc : C+cs=cu)
    (hl : p*(s+N) ≤ V*cu+A) (hu : V*cu ≤ p*(s+N)+B)
    (ltime : Q*N-t ≤ Q-a) (utime : t-Q*N ≤ a)
    (lshift : Q*(V*cs+A)+p*a ≤ e+Q*p*s)
    (ushift : Q*(B+p*s)+p*(Q-a) ≤ e+Q*V*cs) :
    |C-(p/(Q*V))*t| ≤ e/(Q*V) := by
  have eqn : C-(p/(Q*V))*t = ((Q*V)*C-p*t)/(Q*V) := by field_simp <;> ring
  rw [eqn,abs_div,abs_of_pos (mul_pos hQ hV)]
  apply div_le_div_of_nonneg_right _ (mul_pos hQ hV).le
  have he := congrArg (fun x : ℝ => Q*V*x) hc
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hQ.le,mul_le_mul_of_nonneg_left utime hp,lshift,he]
  · linarith only [mul_le_mul_of_nonneg_left hu hQ.le,mul_le_mul_of_nonneg_left ltime hp,ushift,he]
def OriginOK (q V ph A B e a s : ℕ) : Prop :=
  q*(V*prefixCount V s+A)+ph*a ≤ e+q*ph*s ∧
  q*(B+ph*s)+ph*(q-a) ≤ e+q*V*prefixCount V s
theorem base_of_bounds {q V ph A B e : ℕ} (hq : 1<q) (hv : 0<V) (hqv : q.Coprime V)
    (bounds : Bounds V ph A B) (origins : ∀ a<q, a.Coprime q →
      ∃ s, (q*(s+1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s) :
    ErrorBound q (q*V) ((ph : ℝ)/((q : ℝ)*V)) ((e : ℝ)/((q : ℝ)*V)) := by
  intro a ha hc t ht
  obtain ⟨s,comp,low,high⟩ := origins a ha hc
  let n := ⌊t⌋₊
  let N := Rank.rank0 q a n
  have qpos : 0<q := by omega
  have nlow : (n : ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n+q-a) q < q := Nat.mod_lt _ qpos
  have eqn : q*N + Nat.mod (n+q-a) q = n+q-a := Nat.div_add_mod _ _
  have lN : q*N+a ≤ n+q := by omega
  have uN : n+1 ≤ q*N+a := by omega
  have same : count q (q*V) a t = count q (q*V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc hqv comp n
  rw [← same] at card
  have cardR : (count q (q*V) a t : ℝ) + prefixCount V s = prefixCount V (s+N) := by exact_mod_cast card
  have lNr : (q : ℝ)*N+a ≤ (n : ℝ)+q := by exact_mod_cast lN
  have uNr : (n : ℝ)+1 ≤ (q : ℝ)*N+a := by exact_mod_cast uN
  have vR : (0 : ℝ)<V := by exact_mod_cast hv
  apply scaled_bound (s:=(s:ℝ)) (N:=(N:ℝ)) (a:=(a:ℝ)) (A:=(A:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast qpos) vR (Nat.cast_nonneg _) cardR
  · exact_mod_cast bounds.lower (s+N)
  · exact_mod_cast bounds.upper (s+N)
  · linarith only [lNr,nlow]
  · linarith only [uNr,nhigh]
  · exact_mod_cast low
  · have qr : (q : ℝ)-a = ((q-a : ℕ) : ℝ) := (Nat.cast_sub ha.le).symm
    rw [qr]
    exact_mod_cast high
end CutSound.Period
namespace CutSound.Period
open Finset Density Word Rank
theorem prefix_rank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 2 V f) (n : ℕ) : prefixCount V n = f 1 n := by
  have hcnt := hf 1 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i+1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T,card_filter,prefixCount,total,flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨hi,cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    have odd : Odd (i+1) := Nat.coprime_two_right.mp (cp.coprime_dvd_right ev)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cp,Nat.odd_iff.mp odd⟩
  · intro i _ j _ eqn
    omega
  · intro a ha
    obtain ⟨⟨lo,up⟩,cp,_⟩ := (by simpa only [mem_filter,mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 2 = 1)
    have eqn : a-1+1=a := by omega
    exact ⟨a-1,mem_filter.mpr ⟨mem_range.mpr (by omega),eqn ▸ cp⟩,eqn⟩
def phase (V z a : ℕ) := Nat.mod (a*z+V-1) V
def originCheck (q V ph A B e z : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    let s := phase V z a
    let c := f 1 s
    decide (Nat.mod (q*(s+1)) V = Nat.mod a V ∧
      q*(V*c+A)+ph*a ≤ e+q*ph*s ∧ q*(B+ph*s)+ph*(q-a) ≤ e+q*V*c)
theorem origins {q V ph A B e z : ℕ} {f : ℕ → ℕ → ℕ}
    (ev : 2 ∣ V) (hf : RankCorrect 2 V f) (ok : originCheck q V ph A B e z f = true) :
    ∀ a<q, a.Coprime q → ∃ s, (q*(s+1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz,low,up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a,hz,?_⟩
  unfold OriginOK
  rw [prefix_rank ev hf]
  exact ⟨low,up⟩
theorem wheel_transfer {q w : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ LogShort.wheel) (dvd2 : LogShort.wheel ∣ w^4) :
    ErrorBound q LogShort.wheel ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right dvd1,fun h => (h.pow_right 4).coprime_dvd_right dvd2⟩
  have sets : points q LogShort.wheel a t = points q w a t := by ext n; simp only [points,mem_filter,cop]
  have cnt := congrArg Finset.card sets
  exact (show count q LogShort.wheel a t = count q w a t from cnt) ▸ prev a ha hc t ht
end CutSound.Period
end
section
namespace CutSound.LongQ27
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
theorem bound : ErrorBound 27 LogShort.wheel (rho 27) ((31662496 : ℝ) / 106743) := by
  have t := base_of_bounds (q:=27) (by decide) (by decide) (by decide) profile
    (origins (e:=979558470) (z:=2754233) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 27 = 18 by decide] at z ⊢
  exact z
def rankq := (step 27 41 2 (step 27 37 19 (step 27 31 7 (step 27 29 14 (step 27 23 20 (step 27 19 10 (step 27 17 8 (step 27 13 25 (step 27 11 5 (step 27 7 4 (step 27 5 11 (step 27 2 14 (rank0 27)))))))))))))
theorem correct : RankCorrect 27 2738252371744890 rankq := by
  have h0 := initial (q:=27) (by decide)
  have h1 := extend (p:=2) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 27 LogShort.wheel (rho 27) 1000000000 (endpointError 27 95656952703783240) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 27 413 := by
  refine ⟨(31662496 : ℝ) / 106743, endpointError 27 95656952703783240, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 27 = 18 by decide]
end CutSound.LongQ27
namespace CutSound.LongQ55
open Density Rank Period
def ps : List ℕ := [2, 3, 7, 13, 19, 41]
set_option maxHeartbeats 0 in
theorem profile : Bounds 425334 103680 1876266 1979946 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 41 1 (step 2 19 1 (step 2 13 1 (step 2 7 1 (step 2 3 1 (rank0 2))))))
theorem rbase : RankCorrect 2 425334 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 55 LogShort.wheel (rho 55) ((161525792 : ℝ) / 779779) := by
  have t := base_of_bounds (q:=55) (by decide) (by decide) (by decide) profile
    (origins (e:=151430430) (z:=201067) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 55 = 40 by decide] at z ⊢
  exact z
def rankq := (step 55 41 51 (step 55 37 3 (step 55 31 16 (step 55 29 19 (step 55 23 12 (step 55 19 29 (step 55 17 13 (step 55 13 17 (step 55 7 8 (step 55 3 37 (step 55 2 28 (rank0 55))))))))))))
theorem correct : RankCorrect 55 304250263527210 rankq := by
  have h0 := initial (q:=55) (by decide)
  have h1 := extend (p:=2) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 55 LogShort.wheel (rho 55) 1000000000 (endpointError 55 343680427829508000) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 55 305 := by
  refine ⟨(161525792 : ℝ) / 779779, endpointError 55 343680427829508000, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 55 = 40 by decide]
end CutSound.LongQ55
namespace CutSound.LongQ95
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
theorem bound : ErrorBound 95 LogShort.wheel (rho 95) ((109835952 : ℝ) / 676039) := by
  have t := base_of_bounds (q:=95) (by decide) (by decide) (by decide) profile
    (origins (e:=2265366510) (z:=1087655) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 95 = 72 by decide] at z ⊢
  exact z
def rankq := (step 95 41 51 (step 95 37 18 (step 95 31 46 (step 95 29 59 (step 95 23 62 (step 95 17 28 (step 95 13 22 (step 95 11 26 (step 95 7 68 (step 95 3 32 (step 95 2 48 (rank0 95))))))))))))
theorem correct : RankCorrect 95 304250263527210 rankq := by
  have h0 := initial (q:=95) (by decide)
  have h1 := extend (p:=2) (z:=48) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 95 LogShort.wheel (rho 95) 1000000000 (endpointError 95 435200246800149600) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 95 237 := by
  refine ⟨(109835952 : ℝ) / 676039, endpointError 95 435200246800149600, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 95 = 72 by decide]
end CutSound.LongQ95
end
section
noncomputable section
namespace CutSound.Inst95G
def D95 : PDesc.PDesc := ⟨22400, 1400016, 84250, 379952, 232754, 2, 0, 252752, 1392604, 9, 30, 10, 27, 9, 27, 81,
  25, 1971, 502016, 417767, 333518, 249270, 165020, 80772, 502015, 417765, 333515, 249266, 165015, 80766, 486, 540⟩
theorem N95 : PDesc.NumOK D95 where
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
theorem X95 : PDesc.PCtx 95 D95 Pilot.Check95.p95 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF95 : CompG.TabFacts 95 D95.hs CMap95.t LinQG95.kd where
  res := CMap95.res
  mul := CMap95.mul
  kds := CMap95.kds
  chk := CMap95.chk
  orth := CMap95.orth
  dvd := LinQG95.dvd
theorem TC95 : PWordG.TabCtx 95 CMap95.t CMap95.pm CMap95.ck Pilot.Q95.cfg where
  res := CMap95.res
  tabk := CMap95.tab
  cfgk := CMap95.cfgok
  dvd := LinQG95.dvd
  odd := by decide
theorem WC95 : PWordG.WinCtx D95.R D95.M Node.cap D95.a0 D95.n D95.lm D95.p0 D95.rt D95.lo D95.hi where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := PWordT95.e_lo
  ehi := PWordT95.e_hi
  emx := PWordT95.e_mx
theorem FC95 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 95 67200 1000000001 D95.a0 D95.lo D95.hi D95.n 20 Pilot.Q95.cfg S1G95.segs
    (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32) where
  cfgOk := List.all_eq_true.mp S1G95.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G95.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G95.elem hx
    exact PWordSeg.bcnt64 S1G95.cover hj ⟨hb1, hb2⟩ h3 h17 S1G95.hodd S1G95.hq3 S1G95.hqL S1G95.hcap
      (S1G95.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G95.part hx hsp
  hc := PWordQ95.contig95
  hend := PWordQ95.end95
  len := PWordQ95.len95
  ha := by decide
  hS := by decide
  ehl := S1G95.hl
  els := S1G95.lval
theorem T95 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 95 67200 1000000001 D95.ft Pilot.Q95.cfg Pilot.Q95.us S1G95.segs where
  tsl := fun x hx => S1G95.tslice hx
  tOk := S1G95.tOk
theorem W95 : CompG.WordCtx 95 D95 CMap95.t LinQG95.kd CMap95.pm CMap95.ck Pilot.Q95.cfg
    (fun x : Pilot.SegBox Pilot.Q95.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 67200 1000000001 20
    S1G95.segs (Pilot.WordsP.hsOf Pilot.Q95.rs) (Pilot.S95.l31 ++ Pilot.S95.l32) where
  TF := TF95
  TC := TC95
  WC := WC95
  C := FC95
  hR3 := by decide
  hcap := by decide +kernel
  N := N95
theorem JF95 : CompG.JFacts D95 Pilot.Check95.p95 CMap95.t LinQG95.kd where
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
theorem htc95 : CompG.tabC Pilot.Check95.p95 = CMap95.t := by
  have h : Pilot.Check95.p95.slot =
      Pilot.Check95.p95.t.sl.map (fun s => Nat.mod (4 * s) Pilot.Check95.p95.hs) := by
    decide +kernel
  exact CompG.tabC_relab h
theorem hslot95 : ∀ x < Pilot.Check95.p95.t.nc, Pilot.Check95.p95.slot.getD x 0 < Pilot.Check95.p95.hs := by
  decide +kernel
theorem hJ8 : Pilot.Check95.p95.t.J = 8 := by
  decide +kernel
theorem len95 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).length = Pilot.Check95.p95.t.J := by
  have h1 : (Pilot.Check95.p95.outs o).length = 8 := rfl
  rw [h1, hJ8]
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D95.hs D95.wG D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7
      (fun cu => Pilot.CheckP.bodyGT D95.hs D95.wG D95.bG D95.TW D95.wG D95.t2 D95.t3 D95.t4 D95.t5 D95.t6 D95.t7
        cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 1 [] =
    (o.getD 7 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4
      D95.m5 D95.m6 D95.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D95.hs D95.w cs SplitB95.g78
        (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD (1 + 1) [] =
    (o.getD 8 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4
      D95.m5 D95.m6 D95.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D95.hs D95.w cs SplitB95.g78
        (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 3 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7
      (fun cs => Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (o.getD 4 ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs false false F)) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4
      D95.m5 D95.m6 D95.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D95.hs D95.w cs SplitB95.g56
        (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4
      D95.m5 D95.m6 D95.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D95.hs D95.w cs SplitB95.g56
        (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs6 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 6 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7
      (fun cs => Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (o.getD 2 ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs true true F)) := rfl
theorem outs7 (o : List Pilot.Check95.WR) : (Pilot.Check95.p95.outs o).getD 7 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7
      (fun cs => Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (o.getD 3 ⟨0, 0, 0, 0, 0⟩)
        (fun _ F => Pilot.CheckP.fixR cs false false F)) := rfl
theorem eG : Pilot.Q95.o95.getD 1 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.wG D95.fsG D95.n D95.lm D95.p0 D95.rt 0 0 true [Pilot.Fw95.f0.val],
     Pilot.WordsP.wordB D95.hs D95.wG D95.fsG D95.n D95.lm D95.p0 D95.rt 1 0 true [Pilot.Fw95.f0.val],
     Pilot.WordsP.wordB D95.hs D95.wG D95.fsG D95.n D95.lm D95.p0 D95.rt 2 0 true [Pilot.Fw95.f0.val],
     Pilot.WordsP.wordB D95.hs D95.wG D95.fsG D95.n D95.lm D95.p0 D95.rt 3 0 true [Pilot.Fw95.f0.val],
     Pilot.WordsP.wordB D95.hs D95.wG D95.fsG D95.n D95.lm D95.p0 D95.rt 4 0 true [Pilot.Fw95.f0.val]⟩ := rfl
theorem eT : Pilot.Q95.o95.getD 0 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.Words9.kind D95.ft D95.n D95.lm 0 Pilot.Fw95.fT.val, Pilot.Words9.kind D95.ft D95.n D95.lm 1 Pilot.Fw95.fT.val,
     Pilot.Words9.kind D95.ft D95.n D95.lm 2 Pilot.Fw95.fT.val, Pilot.Words9.kind D95.ft D95.n D95.lm 3 Pilot.Fw95.fT.val,
     Pilot.Words9.kind D95.ft D95.n D95.lm 4 Pilot.Fw95.fT.val⟩ := rfl
theorem e7 : Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 SplitB95.g78.P0r [Pilot.Fw95.f6.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 SplitB95.g78.Wr [Pilot.Fw95.f6.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 SplitB95.g78.Rr [Pilot.Fw95.f6.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 SplitB95.g78.Ar [Pilot.Fw95.f6.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 SplitB95.g78.Mr [Pilot.Fw95.f6.val]⟩ :=
  rfl
theorem e8 : Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 SplitB95.g78.P0i [Pilot.Fw95.f7.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 SplitB95.g78.Wi [Pilot.Fw95.f7.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 SplitB95.g78.Ri [Pilot.Fw95.f7.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 SplitB95.g78.Ai [Pilot.Fw95.f7.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 SplitB95.g78.Mi [Pilot.Fw95.f7.val]⟩ :=
  rfl
theorem e5 : Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 SplitB95.g56.P0r [Pilot.Fw95.f4.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 SplitB95.g56.Wr [Pilot.Fw95.f4.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 SplitB95.g56.Rr [Pilot.Fw95.f4.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 SplitB95.g56.Ar [Pilot.Fw95.f4.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 SplitB95.g56.Mr [Pilot.Fw95.f4.val]⟩ :=
  rfl
theorem e6 : Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 SplitB95.g56.P0i [Pilot.Fw95.f5.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 SplitB95.g56.Wi [Pilot.Fw95.f5.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 SplitB95.g56.Ri [Pilot.Fw95.f5.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 SplitB95.g56.Ai [Pilot.Fw95.f5.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 SplitB95.g56.Mi [Pilot.Fw95.f5.val]⟩ :=
  rfl
theorem e4 : Pilot.Q95.o95.getD 4 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 false [Pilot.Fw95.f3.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 false [Pilot.Fw95.f3.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 false [Pilot.Fw95.f3.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 false [Pilot.Fw95.f3.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 false [Pilot.Fw95.f3.val]⟩ := rfl
theorem e2 : Pilot.Q95.o95.getD 2 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 true [Pilot.Fw95.f1.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 true [Pilot.Fw95.f1.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 true [Pilot.Fw95.f1.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 true [Pilot.Fw95.f1.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 true [Pilot.Fw95.f1.val]⟩ := rfl
theorem e3 : Pilot.Q95.o95.getD 3 ⟨0, 0, 0, 0, 0⟩ =
    ⟨Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 0 1 false [Pilot.Fw95.f2.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 1 1 false [Pilot.Fw95.f2.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 2 1 false [Pilot.Fw95.f2.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 3 1 false [Pilot.Fw95.f2.val],
     Pilot.WordsP.wordB D95.hs D95.w D95.fs D95.n D95.lm D95.p0 D95.rt 4 1 false [Pilot.Fw95.f2.val]⟩ := rfl
theorem lit95 : S1I.TLit 81 30 ⟨502015, 417765, 333515, 249266, 165015, 80766⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
theorem link95 : ChainLink.LinkLen ⟨502016, 417767, 333518, 249270, 165020, 80772⟩
    ⟨502015, 417765, 333515, 249266, 165015, 80766⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG : Pilot.ChainH.cstU D95.hs D95.wG D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cu =>
    Pilot.CheckP.bodyGT D95.hs D95.wG D95.bG D95.TW D95.wG D95.t2 D95.t3 D95.t4 D95.t5 D95.t6 D95.t7 cu
      (Pilot.Q95.o95.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q95.o95.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  SplitB95.hG95
theorem k78 : ChainCXS.okOf23 false 0 D95.hs D95.w SplitB95.g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  SplitB95.ok78
theorem kA78 : ChainCXS.okOfA false 0 D95.hs D95.w SplitB95.g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  SplitB95.okA78
theorem k56 : ChainCXS.okOf23 false 0 D95.hs D95.w SplitB95.g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  SplitB95.ok56
theorem kA56 : ChainCXS.okOfA false 0 D95.hs D95.w SplitB95.g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  SplitB95.okA56
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem b78 : Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D95.hs D95.w cs SplitB95.g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 SplitB95.g78
    (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩)).trans k78
theorem bA78 : Pilot.CheckP.bodyCX47 false 0 D95.hs D95.w cs0 SplitB95.g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D95.hs D95.w cs0 SplitB95.g78 (Pilot.Q95.o95.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0).trans kA78
theorem b56 : Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D95.hs D95.w cs SplitB95.g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 SplitB95.g56
    (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩)).trans k56
theorem bA56 : Pilot.CheckP.bodyCX47 false 0 D95.hs D95.w cs0 SplitB95.g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D95.hs D95.w cs0 SplitB95.g56 (Pilot.Q95.o95.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q95.o95.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0).trans kA56
theorem x4 : Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (Pilot.Q95.o95.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 false
    (Pilot.Q95.o95.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans SplitB95.pos4
theorem x2 : Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (Pilot.Q95.o95.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 false
    (Pilot.Q95.o95.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans SplitB95.pos2
theorem x3 : Pilot.ChainH.cstS D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D95.hs D95.w cs false (Pilot.Q95.o95.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D95.hs D95.w D95.m2 D95.m3 D95.m4 D95.m5 D95.m6 D95.m7 false
    (Pilot.Q95.o95.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans SplitB95.pos3
set_option maxHeartbeats 1000000 in
theorem g95 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 0 ∧
    CompG.GInfo 95 D95 CMap95.t LinQG95.kd W95.TF :=
  CompG.g_ok (o := Pilot.Q95.o95) (us := Pilot.Q95.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw95.f0.val)
    (FT := Pilot.Fw95.fT.val) W95 X95 JF95 T95 PWordT95.perm95 (outs0 Pilot.Q95.o95) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw95.f0.property
    (by decide +kernel) Pilot.Fw95.fT.property lit95 link95 hG
set_option maxHeartbeats 1000000 in
theorem p12 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 1 ∧
    CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) (1 + 1) :=
  CompG.pair_ok (o := Pilot.Q95.o95) (j := 1) (e := 7) (e' := 8) (i := 6) (i' := 7) (pre := 1485) (pre' := 1728)
    (F := Pilot.Fw95.f6.val) (F' := Pilot.Fw95.f7.val) (g := SplitB95.g78) W95 X95 JF95 g95.2
    (outs1 Pilot.Q95.o95) (outs2 Pilot.Q95.o95) e7 e8 (by decide +kernel) (le_refl 1) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw95.f6.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw95.f7.property b78 bA78 rfl rfl
set_option maxHeartbeats 1000000 in
theorem p45 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 4 ∧
    CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) (4 + 1) :=
  CompG.pair_ok (o := Pilot.Q95.o95) (j := 4) (e := 5) (e' := 6) (i := 4) (i' := 5) (pre := 999) (pre' := 1242)
    (F := Pilot.Fw95.f4.val) (F' := Pilot.Fw95.f5.val) (g := SplitB95.g56) W95 X95 JF95 g95.2
    (outs4 Pilot.Q95.o95) (outs5 Pilot.Q95.o95) e5 e6 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw95.f4.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw95.f5.property b56 bA56 rfl rfl
set_option maxHeartbeats 1000000 in
theorem r3 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 3 :=
  CompG.real_ok (o := Pilot.Q95.o95) (j := 3) (e := 4) (i := 3) (pre := 756) (F := Pilot.Fw95.f3.val)
    (s0 := false) (sw := false) (sr := false) (sa := false) (sm := false) W95 X95 JF95 g95.2
    (outs3 Pilot.Q95.o95) e4 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw95.f3.property x4 rfl
set_option maxHeartbeats 1000000 in
theorem r6 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 6 :=
  CompG.real_ok (o := Pilot.Q95.o95) (j := 6) (e := 2) (i := 1) (pre := 270) (F := Pilot.Fw95.f1.val)
    (s0 := true) (sw := true) (sr := true) (sa := true) (sm := true) W95 X95 JF95 g95.2
    (outs6 Pilot.Q95.o95) e2 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw95.f1.property x2 rfl
set_option maxHeartbeats 1000000 in
theorem r7 : CompG.CompOK Pilot.Check95.p95 Pilot.Q95.o95 (CompG.dT 95 D95 CMap95.t LinQG95.kd W95.TF) 7 :=
  CompG.real_ok (o := Pilot.Q95.o95) (j := 7) (e := 3) (i := 2) (pre := 513) (F := Pilot.Fw95.f2.val)
    (s0 := false) (sw := false) (sr := false) (sa := false) (sm := false) W95 X95 JF95 g95.2
    (outs7 Pilot.Q95.o95) e3 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw95.f2.property x3 rfl
theorem lowCert95_of (hN : BridgeP.NodeSoundP Pilot.Check95.p95 Pilot.Q95.o95 237) : LowCert 95 := by
  refine CompG.lowCert_of X95 N95 W95.TF htc95 WC95 (by decide) LongQ95.longCert hN hslot95
    (len95 Pilot.Q95.o95) ?_
  intro j hj
  rw [hJ8] at hj
  interval_cases j
  · exact g95.1
  · exact p12.1
  · exact p12.2
  · exact r3
  · exact p45.1
  · exact p45.2
  · exact r6
  · exact r7
theorem lowCert95
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p95 (Pilot.Check95.p95.outs Pilot.Q95.o95) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t95.J,
        NdG.RecP Pilot.Check95.p95 Pilot.Q95.o95 Pilot.Nd95.pP Pilot.Nd95.XsP k j) :
    LowCert 95 :=
  lowCert95_of (Inst95R1.nodeSound95_r hrec)
end CutSound.Inst95G
end
end
section
noncomputable section
namespace CutSound.SplitRec
theorem getD_rep (a : ℕ) : ∀ i : ℕ, (List.replicate (i + 1) a).getD i 0 = a
  | 0 => rfl
  | i + 1 => by
    show (a :: List.replicate (i + 1) a).getD (i + 1) 0 = a
    rw [List.getD_cons_succ]
    exact getD_rep a i
theorem gd0 (a : ℕ) (l : List ℕ) : (a :: l).getD 0 0 = a := rfl
theorem gd1 (a b : ℕ) (l : List ℕ) : (a :: b :: l).getD 1 0 = b := rfl
theorem gd2 (a b c : ℕ) (l : List ℕ) : (a :: b :: c :: l).getD 2 0 = c := rfl
theorem xo_cons {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {j A : ℕ} {L : List ℕ}
    (h : (p.outs o).getD j [] = A :: L) (i : ℕ) : NdG.Xo p o j (i + 2) = L.getD i 0 := by
  unfold NdG.Xo
  rw [h, show i + 2 - 1 = i + 1 by omega, List.getD_cons_succ]
theorem xo_even {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {j A : ℕ} {OB : List ℕ}
    (h : (p.outs o).getD j [] = A :: Pilot.NodesPK.evenL OB) (i : ℕ) :
    OB.getD (2 * i) 0 = NdG.Xo p o j (i + 2) := by
  rw [xo_cons h i, NdRecG.evenL_getD]
theorem xo_odd {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {j A : ℕ} {OB : List ℕ}
    (h : (p.outs o).getD j [] = A :: Pilot.NodesPK.oddL OB) (i : ℕ) :
    OB.getD (2 * i + 1) 0 = NdG.Xo p o j (i + 2) := by
  rw [xo_cons h i, NdRecG.oddL_getD]
theorem top_pair {OB : List ℕ} {B : ℕ → ℕ}
    (hre : ∀ i < 6, (Pilot.NodesPK.evenL OB).getD i 0 < B i)
    (him : ∀ i < 6, (Pilot.NodesPK.oddL OB).getD i 0 < B i) :
    ∀ i < 6, OB.getD (2 * i) 0 < B i ∧ OB.getD (2 * i + 1) 0 < B i := by
  intro i hi
  have h1 := hre i hi
  have h2 := him i hi
  rw [NdRecG.evenL_getD] at h1
  rw [NdRecG.oddL_getD] at h2
  exact ⟨h1, h2⟩
theorem fieldsB {v E K E3 lb hs w nW n : ℕ} {ok : Bool} {CS L vs : List ℕ} (Xf : ℕ → ℕ)
    (hv : v = Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K vs) (Pilot.CheckP.extW lb hs w nW CS L) vs)
    (hT : Pilot.CheckP.ckTop E3 v = true) (hE3 : E3 = E + vs.length * K)
    (hE : (lb * nW + 256 * hs) * n ≤ E) (h3w : 3 * w ≤ 128) (hCS : CS.length = n) (hL : L.length = n)
    (hX : ∀ i < n, L.getD i 0 = Xf i) (htop : ∀ i < n, Xf i < 2^(lb * (CS.getD i 0 + nW))) :
    (∀ i < vs.length, Pilot.CheckP.fldAt (E + i * K) K v = vs.getD i 0) ∧
    ∀ i < n, ∃ C, CS.getD i 0 ≤ C ∧
      Pilot.NodesU.fld (lb * nW + 256 * hs) i (Pilot.CheckP.fldAt 0 E v) =
        NdRecG.recC lb hs w nW C (CS.getD i 0) (Xf i) := by
  have hok := SplitG.ok_of_recB2 hT hv hE3
  have hvs : ∀ u ∈ vs, u < 2^K := SplitG.fitW_lt (ChainCXS.band_split hok).2
  have hb := NdRecG.hb_of hCS hL hX htop
  have hx : Pilot.CheckP.extW lb hs w nW CS L < 2^E := by
    refine lt_of_lt_of_le (NdRecG.extW_lt h3w hb) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hCS, hL, Nat.min_self]
    exact hE
  obtain ⟨-, hlow, hst, -⟩ := NdRecG.recB2_dec hv hT hE3 hx hvs
  exact ⟨hst, NdRecG.fieldsX Xf h3w hCS hL (fun i _ => by rw [hlow]) hX htop⟩
def pv (eis : Bool) (tau sh p c d : ℕ) : ℕ × ℕ × ℕ :=
  Pilot.ChainPX.premul eis tau sh p c d (fun a b x => (a, b, x))
theorem premul_pv {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (sh p c d : ℕ) (k : ℕ → ℕ → ℕ → α) :
    Pilot.ChainPX.premul eis tau sh p c d k =
      k (pv eis tau sh p c d).1 (pv eis tau sh p c d).2.1 (pv eis tau sh p c d).2.2 := by
  unfold pv
  cases eis <;> rcases ht with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    simp only [Pilot.ChainPX.premul, ChainUW.natStrict_eq, cond_true, cond_false]
def obR (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg sAm sA : Bool) (x : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F))
def obG (h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 : ℕ) (G T : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F))
def obC (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    List ℕ :=
  Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
    Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem r_out (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg sAm sA : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F) =
      Pilot.ChainS.bodyRa tau h w 0 cs neg sAm x (fun _ a _ _ => a) ::
      Pilot.ChainS.bodyRa tau h w 0 cs neg sAm x (fun _ _ a _ => a) ::
      Pilot.ChainS.bodyRb tau h w cs sA x (Pilot.ChainS.bodyRa tau h w 0 cs neg sAm x (fun _ _ _ a => a))
        (fun _ F => F) := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, Pilot.CheckP.fixR, Pilot.ChainS.bodyRa,
    Pilot.ChainS.bodyRb, Pilot.ChainS.chainR2, SplitG.chainR3x_zero, Pilot.ChainS.chainR3,
    Pilot.ChainS.chainR45, Pilot.ChainS.chainR67, Pilot.ChainS.flipR, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyRa_L3 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg sAm : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyRa tau h w 0 (Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg sAm x k =
      Pilot.ChainS.bodyRa tau h w 0 (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg sAm x k := by
  simp only [Pilot.ChainS.bodyRa, Pilot.ChainS.chainR2, SplitG.chainR3x_zero, Pilot.ChainS.chainR3,
    Pilot.ChainS.cstL3, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyRb_L47 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → List ℕ → α) :
    Pilot.ChainS.bodyRb tau h w (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k =
      Pilot.ChainS.bodyRb tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k := by
  simp only [Pilot.ChainS.bodyRb, Pilot.ChainS.chainR45, Pilot.ChainS.chainR67, Pilot.ChainS.cstL47,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem lenRb (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ) :
    (Pilot.ChainS.bodyRb tau h w cs sA x y (fun _ F => F)).length = 4 := by
  simp only [Pilot.ChainS.bodyRb, Pilot.ChainS.chainR45, Pilot.ChainS.chainR67, ChainUW.natStrict_eq,
    List.length_cons, List.length_nil]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem recR {va vb Na Nb E K E2 tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {CSa CSb CS6 : List ℕ}
    {neg sAm sA : Bool} {x : Pilot.Check95.WR}
    (hva : va = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyRa tau h w 0 cs neg sAm x
      (fun ok f2 f3 v24 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [v24])
        (Pilot.CheckP.extW lb hs ww nW CSa [f2, f3]) [v24])))
    (hvb : vb = Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyRb tau h w cs sA x
      (Pilot.CheckP.fldAt E K va) (fun ok F => Pilot.CheckP.withChk E2 ok (Pilot.CheckP.extW lb hs ww nW CSb F))))
    (ka : Pilot.CheckP.ckTop Na va = true) (kb : Pilot.CheckP.ckTop Nb vb = true)
    (hNa : Na = E + K) (hNb : Nb = E2) (h3w : 3 * ww ≤ 128)
    (hE : (lb * nW + 256 * hs) * 2 ≤ E) (hE2 : (lb * nW + 256 * hs) * 4 ≤ E2)
    (hCa : CSa = [CS6.getD 0 0, CS6.getD 1 0])
    (hCb : CSb = [CS6.getD 2 0, CS6.getD 3 0, CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, CSa.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E va) =
      NdRecG.recC lb hs ww nW C (CSa.getD 0 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 0 0)) ∧
    (∃ C, CSa.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E va) =
      NdRecG.recC lb hs ww nW C (CSa.getD 1 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 1 0)) ∧
    (∃ C, CSb.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 vb =
      NdRecG.recC lb hs ww nW C (CSb.getD 0 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 2 0)) ∧
    (∃ C, CSb.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 vb =
      NdRecG.recC lb hs ww nW C (CSb.getD 1 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 3 0)) ∧
    (∃ C, CSb.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 vb =
      NdRecG.recC lb hs ww nW C (CSb.getD 2 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 4 0)) ∧
    (∃ C, CSb.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 vb =
      NdRecG.recC lb hs ww nW C (CSb.getD 3 0) ((obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 5 0)) := by
  subst hCa hCb
  have hOB : obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x
      (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).trans (r_out tau h w _ neg sAm sA x)
  have ea := ((hva.trans (SplitG.cstL3_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyRa_L3 tau h w m2 m3 m4 m5 m6 m7 neg sAm x _)).trans (SplitG.bodyRa_cps tau h w _ neg sAm x _)
  obtain ⟨rbA, rA⟩ := fieldsB (fun i => (obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0) ea ka
    (by rw [hNa, List.length_singleton, Nat.one_mul]) hE h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 0 (by norm_num), htop 1 (by norm_num)])
  have rY := rbA 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, gd0] at rY
  rw [rY] at hvb
  have eb := ((hvb.trans (SplitG.cstL47_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyRb_L47 tau h w m2 m3 m4 m5 m6 m7 sA x _ _)).trans (SplitG.bodyRb_cps tau h w _ sA x _ _)
  have rB := NdRecG.fieldsC (fun i => (obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 2) 0) eb
    (by rw [← hNb]; exact kb) hE2 h3w rfl (lenRb tau h w _ sA x _)
    (fun i _ => by
      rw [hOB]
      rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 2 (by norm_num), htop 3 (by norm_num), htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨rA 0 (by norm_num), rA 1 (by norm_num), rB 0 (by norm_num), rB 1 (by norm_num), rB 2 (by norm_num),
    rB 3 (by norm_num)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem g_out (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      SplitG.gaF2 h w b cu G :: SplitG.gaF3 h w b cu G ::
        Pilot.ChainS.bodyGb h w b cu G (SplitG.gaY h w b cu G) (fun _ F => F) := by
  rw [SplitG.bodyGT_out]
  simp only [SplitG.gaF2, SplitG.gaF3, SplitG.gaY, Pilot.ChainS.bodyGa, Pilot.ChainS.bodyGb,
    Pilot.ChainS.chainG2, SplitG.chainG3x_zero, Pilot.ChainS.chainG3, Pilot.ChainS.chainG45,
    Pilot.ChainS.chainG67, Pilot.ChainH.chainG, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem lenGb (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ) :
    (Pilot.ChainS.bodyGb h w b cu G y (fun _ F => F)).length = 4 := by
  simp only [Pilot.ChainS.bodyGb, Pilot.ChainS.chainG45, Pilot.ChainS.chainG67, ChainUW.natStrict_eq,
    List.length_cons, List.length_nil]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem recG {xa xb Na Nb E K E2 h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ}
    {CSa CSb CS6 : List ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyGa h w b 0 cu G
      (fun ok f2 f3 f24 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f24])
        (Pilot.CheckP.extW lb hs ww nW CSa [f2, f3]) [f24])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyGb h w b cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok F => Pilot.CheckP.withChk E2 ok (Pilot.CheckP.extW lb hs ww nW CSb F))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (hlb2 : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hNa : Na = E + K) (hNb : Nb = E2) (h3w : 3 * ww ≤ 128)
    (hE : (lb * nW + 256 * hs) * 2 ≤ E) (hE2 : (lb * nW + 256 * hs) * 4 ≤ E2)
    (hCa : CSa = [CS6.getD 0 0, CS6.getD 1 0])
    (hCb : CSb = [CS6.getD 2 0, CS6.getD 3 0, CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, CSa.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E xa) =
      NdRecG.recC lb hs ww nW C (CSa.getD 0 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 0 0)) ∧
    (∃ C, CSa.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E xa) =
      NdRecG.recC lb hs ww nW C (CSa.getD 1 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 1 0)) ∧
    (∃ C, CSb.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xb =
      NdRecG.recC lb hs ww nW C (CSb.getD 0 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 2 0)) ∧
    (∃ C, CSb.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 xb =
      NdRecG.recC lb hs ww nW C (CSb.getD 1 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 3 0)) ∧
    (∃ C, CSb.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 xb =
      NdRecG.recC lb hs ww nW C (CSb.getD 2 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 4 0)) ∧
    (∃ C, CSb.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 xb =
      NdRecG.recC lb hs ww nW C (CSb.getD 3 0)
        ((obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD 5 0)) := by
  subst hCa hCb
  have hOB : obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T = _ :=
    (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 (fun cu => Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T
      (fun _ F => F)) h3 h4 h5 h6 h7).trans (g_out h w b TW B t2 t3 t4 t5 t6 t7 _ G T)
  have ea := (hxa.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitG.bodyGa_cps h w b _ G _)
  obtain ⟨rbA, rA⟩ := fieldsB (fun i => (obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD i 0) ea ka
    (by rw [hNa, List.length_singleton, Nat.one_mul]) hE h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 0 (by norm_num), htop 1 (by norm_num)])
  have rY := rbA 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, gd0] at rY
  rw [rY] at hxb
  have eb := (hxb.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb2 _ h3 h4 h5 h6 h7)).trans
    (SplitG.bodyGb_cps h w b _ G _ _)
  have rB := NdRecG.fieldsC (fun i => (obG h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7 G T).getD (i + 2) 0) eb
    (by rw [← hNb]; exact kb) hE2 h3w rfl (lenGb h w b _ G _)
    (fun i _ => by
      rw [hOB]
      rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 2 (by norm_num), htop 3 (by norm_num), htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨rA 0 (by norm_num), rA 1 (by norm_num), rB 0 (by norm_num), rB 1 (by norm_num), rB 2 (by norm_num),
    rB 3 (by norm_num)⟩
def vR (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.combV eis cs (Pilot.CheckP.xsgOf eis tau g)
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ a _ _ => a))
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ a _ => a))
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ _ a => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ a _ _ => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ a _ => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ _ a => a)) (fun a _ => a)
def vI (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.combV eis cs (Pilot.CheckP.xsgOf eis tau g)
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ a _ _ => a))
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ a _ => a))
    (Pilot.ChainS.bodyPF eis tau h w cs g re im (fun _ _ _ a => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ a _ _ => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ a _ => a))
    (Pilot.ChainS.bodyPG eis tau h w cs g re im (fun _ _ _ a => a)) (fun _ b => b)
def w4r (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (V I : ℕ) : ℕ :=
  Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ _ c _ => c)
def w4i (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (V I : ℕ) : ℕ :=
  Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ _ _ d => d)
def r5 (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (V I : ℕ) : ℕ :=
  Pilot.ChainS.bodyC5 eis tau h w cs g re im (w4r eis tau h w cs V I) (w4i eis tau h w cs V I) (fun _ a _ => a)
def i5 (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (V I : ℕ) : ℕ :=
  Pilot.ChainS.bodyC5 eis tau h w cs g re im (w4r eis tau h w cs V I) (w4i eis tau h w cs V I) (fun _ _ a => a)
def ok23 (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Bool :=
  Pilot.CheckP.bodyCX23 eis tau h w cs g re im (fun ok _ _ _ _ => ok)
def ok47 (eis : Bool) (tau h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR)
    (V I : ℕ) : Bool :=
  Pilot.CheckP.bodyCX47 eis tau h w cs g re im V I (fun ok _ => ok)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem cx23_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (K : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.CheckP.bodyCX23 eis tau h w cs g re im K =
      K (ok23 eis tau h w cs g re im) (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (Pilot.ChainS.bodyC3 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
          (fun _ a _ => a))
        (Pilot.ChainS.bodyC3 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
          (fun _ _ a => a)) := by
  simp only [ok23, vR, vI, Pilot.CheckP.bodyCX23, Pilot.ChainPX.chainCX23, Pilot.ChainS.combV,
    Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, Pilot.ChainS.bodyPG, Pilot.ChainS.formsR,
    Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX, Pilot.CheckP.xsgOf, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem cx47_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (K : Bool → List ℕ → α) :
    Pilot.CheckP.bodyCX47 eis tau h w cs g re im V I K =
      K (ok47 eis tau h w cs g re im V I)
        (Pilot.ChainS.chainC4 eis tau h cs w V I (fun a _ _ _ => a) ::
          Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ b _ _ => b) ::
          r5 eis tau h w cs g re im V I :: i5 eis tau h w cs g re im V I ::
          Pilot.ChainS.chainC67 eis tau h cs w V I (w4r eis tau h w cs V I) (w4i eis tau h w cs V I)
            (r5 eis tau h w cs g re im V I &&& cs.mh7) (i5 eis tau h w cs g re im V I &&& cs.mh7) (fun F => F)) := by
  simp only [ok47, r5, i5, w4r, w4i, Pilot.CheckP.bodyCX47, Pilot.ChainPX.chainCX47, Pilot.ChainS.chainC4,
    Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainS.chainC67, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cx_out {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ)
    (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F) =
      ((vR eis tau h w cs g re im + cs.ms2) &&& cs.mh2) :: ((vI eis tau h w cs g re im + cs.ms2) &&& cs.mh2) ::
      Pilot.ChainS.bodyC3 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (fun _ a _ => a) ::
      Pilot.ChainS.bodyC3 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (fun _ _ a => a) ::
      Pilot.ChainS.chainC4 eis tau h cs w (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (fun a _ _ _ => a) ::
      Pilot.ChainS.chainC4 eis tau h cs w (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (fun _ b _ _ => b) ::
      r5 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im) ::
      i5 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im) ::
      Pilot.ChainS.chainC67 eis tau h cs w (vR eis tau h w cs g re im) (vI eis tau h w cs g re im)
        (w4r eis tau h w cs (vR eis tau h w cs g re im) (vI eis tau h w cs g re im))
        (w4i eis tau h w cs (vR eis tau h w cs g re im) (vI eis tau h w cs g re im))
        (r5 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im) &&& cs.mh7)
        (i5 eis tau h w cs g re im (vR eis tau h w cs g re im) (vI eis tau h w cs g re im) &&& cs.mh7)
        (fun F => F) := by
  simp only [Pilot.CheckP.bodyCX, cx23_cps ht h w cs g re im, cx47_cps ht h w cs g re im, List.cons_append,
    List.nil_append, Pilot.CheckP.bias2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ)
    (cs : Pilot.ChainH.CS) (w V I : ℕ) (k : ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.chainC4 eis tau h cs w V I k =
      k (Pilot.ChainS.chainC4 eis tau h cs w V I (fun a _ _ _ => a))
        (Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ b _ _ => b))
        (Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ _ c _ => c))
        (Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ _ _ d => d)) := by
  simp only [Pilot.ChainS.chainC4, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC67_cps {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ)
    (cs : Pilot.ChainH.CS) (w V I W X P Q : ℕ) (k : List ℕ → α) :
    Pilot.ChainS.chainC67 eis tau h cs w V I W X P Q k =
      k (Pilot.ChainS.chainC67 eis tau h cs w V I W X P Q (fun F => F)) := by
  simp only [Pilot.ChainS.chainC67, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem len67 {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ)
    (cs : Pilot.ChainH.CS) (w V I W X P Q : ℕ) :
    (Pilot.ChainS.chainC67 eis tau h cs w V I W X P Q (fun F => F)).length = 4 := by
  simp only [Pilot.ChainS.chainC67, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, premul_pv ht, List.length_cons,
    List.length_nil]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF_L2 {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPF eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPF eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPF, Pilot.ChainS.formsW, Pilot.ChainS.prodC2, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG_L2 {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPG eis tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k =
      Pilot.ChainS.bodyPG eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im k := by
  simp only [Pilot.ChainS.bodyPG, Pilot.ChainS.formsR, Pilot.ChainS.prodC2, Pilot.ChainS.cstL2,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem combV_L2 {α : Type} (eis : Bool) (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.ChainPX.XSg)
    (f1 f2 f3 g1 g2 g3 : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.combV eis (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f2 f3 g1 g2 g3 k =
      Pilot.ChainS.combV eis (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g f1 f2 f3 g1 g2 g3 k := by
  simp only [Pilot.ChainS.combV, Pilot.ChainS.cstL2, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem L2_ms2 (h w m2 m3 m4 m5 m6 m7 : ℕ) :
    (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).ms2 =
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).ms2 := by
  simp only [Pilot.ChainS.cstL2, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem L2_mh2 (h w m2 m3 m4 m5 m6 m7 : ℕ) :
    (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh2 =
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh2 := by
  simp only [Pilot.ChainS.cstL2, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem L45_mh7 (h w m2 m3 m4 m5 m6 m7 : ℕ) :
    (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7 =
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)).mh7 := by
  simp only [Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
theorem bias2_two (cs : Pilot.ChainH.CS) (a b : ℕ) :
    Pilot.CheckP.bias2 cs [a, b] = [(a + cs.ms2) &&& cs.mh2, (b + cs.ms2) &&& cs.mh2] := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3_L3 {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ)
    (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyC3 eis tau h w (Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k =
      Pilot.ChainS.bodyC3 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k := by
  simp only [Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainS.cstL3, Pilot.ChainH.cstS,
    ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4_L45 {α : Type} (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I : ℕ)
    (k : ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.chainC4 eis tau h (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k =
      Pilot.ChainS.chainC4 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k := by
  simp only [Pilot.ChainS.chainC4, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5_L45 {α : Type} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    (h w m2 m3 m4 m5 m6 m7 : ℕ) (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (W X : ℕ)
    (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyC5 eis tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im W X k =
      Pilot.ChainS.bodyC5 eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im W X k := by
  simp only [Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainS.cstL45, Pilot.ChainH.cstS,
    ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC67_L67 {α : Type} (eis : Bool) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (V I W X P Q : ℕ)
    (k : List ℕ → α) :
    Pilot.ChainS.chainC67 eis tau h (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I W X P Q k =
      Pilot.ChainS.chainC67 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I W X P Q k := by
  simp only [Pilot.ChainS.chainC67, Pilot.ChainS.cstL67, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recCX {vPF vPG v2 v3 v4 v5 v67 NPF NPG N2 N3 N4 N5 N67 E0 KF XF aF0 aF1 aF2 E1 KV XV aV0 aV1
    E2x E3 E4 K4 b40 b41 E5 K5 b50 b51 E67 h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau : ℕ}
    {C2 C3 C4 C5 C67 CS6 : List ℕ} {eis : Bool} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hPF : vPF = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.CheckP.recB2 E0 KF (ok && Pilot.ChainS.fitW KF [a1, a2, a3]) XF [a1, a2, a3])))
    (hPG : vPG = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.ChainS.combV eis cs (Pilot.CheckP.xsgOf eis tau g)
        (Pilot.CheckP.fldAt aF0 KF vPF) (Pilot.CheckP.fldAt aF1 KF vPF) (Pilot.CheckP.fldAt aF2 KF vPF) a1 a2 a3
        (fun vr2 vi2 => Pilot.CheckP.recB2 E1 KV (ok && Pilot.ChainS.fitW KV [vr2, vi2]) XV [vr2, vi2]))))
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.withChk E2x true
      (Pilot.CheckP.extW lb hs ww nW C2 (Pilot.CheckP.bias2 cs [Pilot.CheckP.fldAt aV0 KV vPG,
        Pilot.CheckP.fldAt aV1 KV vPG]))))
    (h3 : v3 = Pilot.ChainS.cstL3 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3 eis tau h w cs g re im
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun ok re3 im3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [re3, im3]))))
    (h4 : v4 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4 eis tau h cs w
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun re4 im4 wr4 wi4 => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [wr4, wi4])
        (Pilot.CheckP.extW lb hs ww nW C4 [re4, im4]) [wr4, wi4])))
    (h5 : v5 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5 eis tau h w cs g re im
      (Pilot.CheckP.fldAt b40 K4 v4) (Pilot.CheckP.fldAt b41 K4 v4)
      (fun ok re5 im5 => Pilot.natStrict (re5 &&& cs.mh7) (fun r5h => Pilot.natStrict (im5 &&& cs.mh7) (fun i5h =>
        Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [r5h, i5h])
          (Pilot.CheckP.extW lb hs ww nW C5 [re5, im5]) [r5h, i5h])))))
    (h67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC67 eis tau h cs w
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG) (Pilot.CheckP.fldAt b40 K4 v4)
      (Pilot.CheckP.fldAt b41 K4 v4) (Pilot.CheckP.fldAt b50 K5 v5) (Pilot.CheckP.fldAt b51 K5 v5)
      (fun F => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 F))))
    (kPF : Pilot.CheckP.ckTop NPF vPF = true) (kPG : Pilot.CheckP.ckTop NPG vPG = true)
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (k3 : Pilot.CheckP.ckTop N3 v3 = true)
    (k4 : Pilot.CheckP.ckTop N4 v4 = true) (k5 : Pilot.CheckP.ckTop N5 v5 = true)
    (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (nPF : NPF = E0 + 3 * KF) (xF : XF < 2^E0) (eF0 : aF0 = E0 + 0 * KF) (eF1 : aF1 = E0 + 1 * KF)
    (eF2 : aF2 = E0 + 2 * KF) (nPG : NPG = E1 + 2 * KV) (xV : XV < 2^E1) (eV0 : aV0 = E1 + 0 * KV)
    (eV1 : aV1 = E1 + 1 * KV) (n2 : N2 = E2x) (n3 : N3 = E3) (n4 : N4 = E4 + 2 * K4) (e40 : b40 = E4 + 0 * K4)
    (e41 : b41 = E4 + 1 * K4) (n5 : N5 = E5 + 2 * K5) (e50 : b50 = E5 + 0 * K5) (e51 : b51 = E5 + 1 * K5)
    (n67 : N67 = E67) (h3w : 3 * ww ≤ 128) (hE2 : (lb * nW + 256 * hs) * 2 ≤ E2x)
    (hE3 : (lb * nW + 256 * hs) * 2 ≤ E3) (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4)
    (hE5 : (lb * nW + 256 * hs) * 2 ≤ E5) (hE67 : (lb * nW + 256 * hs) * 4 ≤ E67)
    (hC2 : C2 = [CS6.getD 0 0, CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0, CS6.getD 1 0])
    (hC4 : C4 = [CS6.getD 2 0, CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 4 0, CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 < 2^(lb * (CS6.getD i 0 + nW)) ∧
      (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 0 0)) ∧
    (∃ C, C2.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 1 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 1 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 2 0)) ∧
    (∃ C, C3.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 1 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 3 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 4 0)) ∧
    (∃ C, C4.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 1 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 5 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 6 0)) ∧
    (∃ C, C5.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 1 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 7 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) ∧
    (∃ C, C67.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 2 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C67.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 3 0) ((obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) := by
  subst hC2 hC3 hC4 hC5 hC67
  have hOB : obC eis tau h w m2 m3 m4 m5 m6 m7 g re im = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im
      (fun _ F => Pilot.CheckP.bias2 cs F))).trans (cx_out ht h w _ g re im)
  have eF := ((hPF.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPF_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitG.bodyPF_cps ht h w _ g re im _)
  have okF := SplitG.ok_of_recB2 kPF eF (nPF.trans rfl)
  obtain ⟨-, -, rbF, -⟩ := NdRecG.recB2_dec eF kPF (nPF.trans rfl) xF
    (SplitG.fitW_lt (ChainCXS.band_split okF).2)
  have rF0 := rbF 0 (by norm_num : 0 < 3)
  have rF1 := rbF 1 (by norm_num : 1 < 3)
  have rF2 := rbF 2 (by norm_num : 2 < 3)
  rw [← eF0, gd0] at rF0
  rw [← eF1, gd1] at rF1
  rw [← eF2, gd2] at rF2
  rw [rF0, rF1, rF2] at hPG
  have eG := ((((hPG.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyPG_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitG.bodyPG_cps ht h w _ g re im _)).trans
    (combV_L2 eis h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _ _ _)).trans (SplitG.combV_cps eis _ _ _ _ _ _ _ _ _)
  have okG := SplitG.ok_of_recB2 kPG eG (nPG.trans rfl)
  obtain ⟨-, -, rbG, -⟩ := NdRecG.recB2_dec eG kPG (nPG.trans rfl) xV
    (SplitG.fitW_lt (ChainCXS.band_split okG).2)
  have rV0 := rbG 0 (by norm_num : 0 < 2)
  have rV1 := rbG 1 (by norm_num : 1 < 2)
  rw [← eV0, gd0] at rV0
  rw [← eV1, gd1] at rV1
  rw [rV0, rV1] at h2
  have e2 := h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  rw [bias2_two, L2_ms2, L2_mh2] at e2
  have f2 := NdRecG.fieldsC (fun i => (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD i 0) e2
    (by rw [← n2]; exact k2) hE2 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 0 (by norm_num)).1, (htop 0 (by norm_num)).2])
  rw [rV0, rV1] at h3
  have e3 := ((h3.trans (SplitG.cstL3_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3_L3 ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans (SplitG.bodyC3_cps ht h w _ g re im _ _ _)
  have f3 := NdRecG.fieldsC (fun i => (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 2) 0) e3
    (by rw [← n3]; exact k3) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 1 (by norm_num)).1, (htop 1 (by norm_num)).2])
  rw [rV0, rV1] at h4
  have e4 := ((h4.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC4_L45 eis tau h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (chainC4_cps ht h _ w _ _ _)
  obtain ⟨rb4, f4⟩ := fieldsB (fun i => (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 4) 0) e4 k4
    (n4.trans rfl) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 2 (by norm_num)).1, (htop 2 (by norm_num)).2])
  have rW0 := rb4 0 (by norm_num : 0 < 2)
  have rW1 := rb4 1 (by norm_num : 1 < 2)
  rw [← e40, gd0] at rW0
  rw [← e41, gd1] at rW1
  rw [rW0, rW1] at h5
  have e5 := ((h5.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC5_L45 ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans (SplitG.bodyC5_cps ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, L45_mh7] at e5
  obtain ⟨rb5, f5⟩ := fieldsB (fun i => (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 6) 0) e5 k5
    (n5.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 3 (by norm_num)).1, (htop 3 (by norm_num)).2])
  have rR0 := rb5 0 (by norm_num : 0 < 2)
  have rR1 := rb5 1 (by norm_num : 1 < 2)
  rw [← e50, gd0] at rR0
  rw [← e51, gd1] at rR1
  rw [rV0, rV1, rW0, rW1, rR0, rR1] at h67
  have e67 := ((h67.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC67_L67 eis tau h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _ _)).trans (chainC67_cps ht h _ w _ _ _ _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 8) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl (len67 ht h _ w _ _ _ _ _ _)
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
end CutSound.SplitRec
end
end
section
noncomputable section
namespace CutSound.S1G55
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q55.sg) := Pilot.S55.s18 ++ Pilot.S55.s19
theorem ok : segs.all (fun x => Pilot.Q55.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ Pilot.S55.ok18 Pilot.S55.ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q55.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S55.l18 ++ Pilot.S55.l19 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S55.l18 Pilot.S55.l19 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q55.okS x.1 (@sgOf Pilot.Q55.sg x) = true :=
  segbox_flags (sg := Pilot.Q55.sg) (okS := Pilot.Q55.okS) segs ok
theorem cover : Edge.Covers 125700 1 (Edge.unit Pilot.Q55.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 125700 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 125700 by norm_num)
    (show (1 : ℝ) / 125700 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q55.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 125700) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 125700) ≤ ((Pilot.Q55.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q55.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 55 / 2 * 2 + 1 = 55 := by norm_num
theorem hq3 : 3 ≤ 55 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 55).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 11, 8, 4, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 11, 8, 4, 3], (HEdge.mhi Pilot.Q55.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q55.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 11, 8, 4, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q55.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q55.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q55.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 55 Pilot.Q55.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 55 27 Pilot.Q55.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q55.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q55.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q55.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 1090 x.1 (Pilot.SegP.segRecP 55 Pilot.Q55.seed 1000000001 157594 27 Pilot.Q55.us Pilot.Q55.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q55.okS sgOf Pilot.Q55.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q55.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q55.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 157594) 3) (bcnt 55 125700 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q55.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q55.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q55.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q55.us (bcnt 55 125700 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q55.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G55
end
end
section
namespace CutSound.CMap55
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t55
def res : ClassQ.resB t 55 = true := LinQG55.res
def mul : ClassQ.mulB t 55 5 LinQG55.kd = true := LinQG55.mul
def pm : List (List ℕ) := [[0], [6], [7], [3], [4], [5], [1], [2]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5], [6], [7]]
def wix : List ℕ := [1, 7, 8, 4, 5, 6, 2, 3]
def jx : List ℕ := [8, 0, 6, 7, 3, 4, 5, 1, 2]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (28, 4, 1), (1, 2, 1), (29, 3, 1), (30, 1, 1), (3, 3, 1), (31, 2, 1), (4, 4, 1), (33, 0, 1), (6, 4, 1), (34, 2, 1), (35, 1, 1), (8, 1, 1), (36, 3, 1), (9, 2, 1), (10, 0, 1), (11, 0, 1), (39, 4, 1), (40, 3, 1), (13, 1, 1), (41, 1, 1), (14, 3, 1), (15, 4, 1), (43, 0, 1), (44, 0, 1), (45, 2, 1), (18, 3, 1), (46, 1, 1), (19, 1, 1), (20, 2, 1), (48, 4, 1), (21, 0, 1), (50, 4, 1), (23, 2, 1), (51, 3, 1), (24, 1, 1), (25, 3, 1), (53, 2, 1), (26, 4, 1), (54, 0, 1)],
   [(0, 0, 1), (28, 4, 0), (1, 2, 0), (29, 3, -1), (30, 1, -1), (3, 3, 0), (31, 2, 0), (4, 4, -1), (33, 0, 0), (6, 4, 0), (34, 2, -1), (35, 1, 1), (8, 1, 0), (36, 3, 0), (9, 2, 1), (10, 0, -1), (11, 0, 0), (39, 4, 1), (40, 3, 1), (13, 1, 0), (41, 1, 0), (14, 3, 1), (15, 4, 1), (43, 0, 0), (44, 0, -1), (45, 2, 1), (18, 3, 0), (46, 1, 0), (19, 1, 1), (20, 2, -1), (48, 4, 0), (21, 0, 0), (50, 4, -1), (23, 2, 0), (51, 3, 0), (24, 1, -1), (25, 3, -1), (53, 2, 0), (26, 4, 0), (54, 0, 1)],
   [(0, 0, 0), (28, 4, -1), (1, 2, -1), (29, 3, 0), (30, 1, 0), (3, 3, -1), (31, 2, 1), (4, 4, 0), (33, 0, 1), (6, 4, 1), (34, 2, 0), (35, 1, 0), (8, 1, -1), (36, 3, 1), (9, 2, 0), (10, 0, 0), (11, 0, -1), (39, 4, 0), (40, 3, 0), (13, 1, 1), (41, 1, 1), (14, 3, 0), (15, 4, 0), (43, 0, -1), (44, 0, 0), (45, 2, 0), (18, 3, 1), (46, 1, -1), (19, 1, 0), (20, 2, 0), (48, 4, 1), (21, 0, 1), (50, 4, 0), (23, 2, 1), (51, 3, -1), (24, 1, 0), (25, 3, 0), (53, 2, -1), (26, 4, -1), (54, 0, 0)],
   [(0, 0, 1), (28, 4, 1), (1, 2, -1), (29, 3, 1), (30, 1, -1), (3, 3, 1), (31, 2, 1), (4, 4, 1), (33, 0, -1), (6, 4, 1), (34, 2, 1), (35, 1, 1), (8, 1, 1), (36, 3, 1), (9, 2, -1), (10, 0, -1), (11, 0, -1), (39, 4, -1), (40, 3, 1), (13, 1, -1), (41, 1, 1), (14, 3, -1), (15, 4, 1), (43, 0, 1), (44, 0, 1), (45, 2, 1), (18, 3, -1), (46, 1, -1), (19, 1, -1), (20, 2, -1), (48, 4, -1), (21, 0, 1), (50, 4, -1), (23, 2, -1), (51, 3, -1), (24, 1, 1), (25, 3, -1), (53, 2, 1), (26, 4, -1), (54, 0, -1)],
   [(0, 0, 1), (28, 4, 0), (1, 2, 0), (29, 3, -1), (30, 1, 1), (3, 3, 0), (31, 2, 0), (4, 4, -1), (33, 0, 0), (6, 4, 0), (34, 2, -1), (35, 1, 1), (8, 1, 0), (36, 3, 0), (9, 2, -1), (10, 0, 1), (11, 0, 0), (39, 4, -1), (40, 3, 1), (13, 1, 0), (41, 1, 0), (14, 3, -1), (15, 4, 1), (43, 0, 0), (44, 0, -1), (45, 2, 1), (18, 3, 0), (46, 1, 0), (19, 1, -1), (20, 2, 1), (48, 4, 0), (21, 0, 0), (50, 4, 1), (23, 2, 0), (51, 3, 0), (24, 1, -1), (25, 3, 1), (53, 2, 0), (26, 4, 0), (54, 0, -1)],
   [(0, 0, 0), (28, 4, 1), (1, 2, -1), (29, 3, 0), (30, 1, 0), (3, 3, 1), (31, 2, -1), (4, 4, 0), (33, 0, 1), (6, 4, -1), (34, 2, 0), (35, 1, 0), (8, 1, 1), (36, 3, -1), (9, 2, 0), (10, 0, 0), (11, 0, -1), (39, 4, 0), (40, 3, 0), (13, 1, 1), (41, 1, -1), (14, 3, 0), (15, 4, 0), (43, 0, 1), (44, 0, 0), (45, 2, 0), (18, 3, 1), (46, 1, -1), (19, 1, 0), (20, 2, 0), (48, 4, 1), (21, 0, -1), (50, 4, 0), (23, 2, 1), (51, 3, -1), (24, 1, 0), (25, 3, 0), (53, 2, 1), (26, 4, -1), (54, 0, 0)],
   [(0, 0, 1), (28, 4, -1), (1, 2, -1), (29, 3, 1), (30, 1, 1), (3, 3, -1), (31, 2, -1), (4, 4, 1), (33, 0, -1), (6, 4, -1), (34, 2, 1), (35, 1, 1), (8, 1, -1), (36, 3, -1), (9, 2, 1), (10, 0, 1), (11, 0, -1), (39, 4, 1), (40, 3, 1), (13, 1, -1), (41, 1, -1), (14, 3, 1), (15, 4, 1), (43, 0, -1), (44, 0, 1), (45, 2, 1), (18, 3, -1), (46, 1, -1), (19, 1, 1), (20, 2, 1), (48, 4, -1), (21, 0, -1), (50, 4, 1), (23, 2, -1), (51, 3, -1), (24, 1, 1), (25, 3, 1), (53, 2, -1), (26, 4, -1), (54, 0, 1)],
   [(0, 0, 1), (28, 4, -1), (1, 2, 1), (29, 3, 1), (30, 1, -1), (3, 3, -1), (31, 2, -1), (4, 4, 1), (33, 0, 1), (6, 4, -1), (34, 2, 1), (35, 1, 1), (8, 1, -1), (36, 3, -1), (9, 2, -1), (10, 0, -1), (11, 0, 1), (39, 4, -1), (40, 3, 1), (13, 1, 1), (41, 1, -1), (14, 3, -1), (15, 4, 1), (43, 0, -1), (44, 0, 1), (45, 2, 1), (18, 3, 1), (46, 1, 1), (19, 1, -1), (20, 2, -1), (48, 4, 1), (21, 0, -1), (50, 4, -1), (23, 2, 1), (51, 3, 1), (24, 1, 1), (25, 3, -1), (53, 2, -1), (26, 4, 1), (54, 0, -1)]]
theorem hJ : t.J = 8 := by decide +kernel
def tab : S1DigQ.tabB t 55 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q55.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 8, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 8, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 9, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 8) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q55.cfg hb (SegQ.bcnt 55 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 55 5 LinQG55.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 55) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 55 5 LinQG55.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG55.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap55
end
section
noncomputable section
namespace CutSound.Glue55
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig55 : contig (fun x : Pilot.SegBox Pilot.Q55.sg => x.1) (fun x => x.2.2.2.1) 472782 S1G55.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end55 : endJ (fun x : Pilot.SegBox Pilot.Q55.sg => x.1) 472782 S1G55.segs = 2604915 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len55 : S1G55.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo55w : Edge.edgeOk Pilot.Q55.seed 472782 43 = true := by
  decide +kernel
theorem hi55w : Edge.edgeOk Pilot.Q55.seed 2604915 1000003853 = true := by
  decide +kernel
theorem mx55w : Edge.edgeOk Pilot.Q55.seed 1778906 1400020 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 41900) 472782 ≤ 43 := by
  rw [show (3:ℕ) * 41900 = 125700 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G55.cover (by norm_num) lo55w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 41900) 2604915 := by
  rw [show (3:ℕ) * 41900 = 125700 by norm_num, ← Edge.edgeOk_sound S1G55.cover (by norm_num) hi55w]
  decide
theorem e_mx : 1400020 = Edge.ideal (3 * 41900) (3 * (157594 + 435374) + 2) := by
  rw [show (3:ℕ) * 41900 = 125700 by norm_num, show 3 * (157594 + 435374) + 2 = 1778906 by norm_num]
  exact Edge.edgeOk_sound S1G55.cover (by norm_num) mx55w
theorem WC55 : PWordG.WinCtx 41900 1400020 Node.cap 157594 710711 435374 0 2 472782 2604915 where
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
theorem perm55 : ((List.range CMap55.t.nc).map
    (fun x => S1DigQ.rowI 55 (CMap55.t.res.getD x 0))).Perm Pilot.Q55.us := by
  decide +kernel
theorem FC55 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q55.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 55 125700 1000000001 157594 472782 2604915 710711 20 Pilot.Q55.cfg S1G55.segs
    (Pilot.WordsP.hsOf Pilot.Q55.rs) (Pilot.S55.l18 ++ Pilot.S55.l19) where
  cfgOk := List.all_eq_true.mp S1G55.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G55.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G55.elem hx
    exact PWordSeg.bcnt64 S1G55.cover hj ⟨hb1, hb2⟩ h3 h17 S1G55.hodd S1G55.hq3 S1G55.hqL S1G55.hcap
      (S1G55.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G55.part hx hsp
  hc := contig55
  hend := end55
  len := len55
  ha := by decide
  hS := by decide
  ehl := S1G55.hl
  els := S1G55.lval
theorem T55 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q55.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 55 125700 1000000001 27 Pilot.Q55.cfg Pilot.Q55.us S1G55.segs where
  tsl := fun x hx => S1G55.tslice hx
  tOk := S1G55.tOk
end CutSound.Glue55
end
end
section
namespace Pilot.Nd57
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL2 : {v : Nat // v = Pilot.NodesPK.reGs 348 324 6 29 106616 17 1 (fldAt 0 37103904 xGL2.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL3 : {v : Nat // v = Pilot.NodesPK.reGs 348 324 6 29 106616 17 1 xGL3.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL45 : {v : Nat // v = Pilot.NodesPK.reGs 348 324 6 29 106616 17 2 (fldAt 0 74207808 xGL45.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrL67 : {v : Nat // v = Pilot.NodesPK.reGs 348 324 6 29 106616 17 2 xGL67.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2v : {v : Nat // v = fldAt 0 34545120 xR1L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45v : {v : Nat // v = fldAt 0 69090240 xR1L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4rv : {v : Nat // v = fldAt 0 34545120 xC2L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L4iv : {v : Nat // v = fldAt 0 34545120 xC2L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5rv : {v : Nat // v = fldAt 0 34545120 xC2L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC2L5iv : {v : Nat // v = fldAt 0 34545120 xC2L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4rv : {v : Nat // v = fldAt 0 34545120 xC3L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L4iv : {v : Nat // v = fldAt 0 34545120 xC3L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5rv : {v : Nat // v = fldAt 0 34545120 xC3L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC3L5iv : {v : Nat // v = fldAt 0 34545120 xC3L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 1536
      [Pilot.NodesPK.rec1 348 6 29 785345 0 true (Pilot.Q57.wr 1).A,
       Pilot.NodesPK.rec1 324 6 27 785345 1 true (Pilot.Q57.wr 2).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 1536
      [Pilot.NodesPK.rec1 324 6 27 785345 1 false (Pilot.Q57.wr 3).A,
       Pilot.NodesPK.rec1 324 6 27 785345 1 true (Pilot.Q57.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 1536
      [Pilot.NodesPK.rec1 324 6 27 785345 1 false (Pilot.Q57.wr 5).A,
       Pilot.NodesPK.rec1 324 6 27 785345 1 false (Pilot.Q57.wr 6).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGrL2.val, xGrL3.val, xGrL45.val, xGrL67.val, xR1L2v.val, xR1L3.val, xR1L45v.val, xR1L67.val, xC2L2x.val, xC2L3rs.val, xC2L3is.val, xC2L4rv.val, xC2L4iv.val, xC2L5rv.val, xC2L5iv.val, xC2L67.val, xC3L2x.val, xC3L3rs.val, xC3L3is.val, xC3L4rv.val, xC3L4iv.val, xC3L5rv.val, xC3L5iv.val, xC3L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 324, S := 96, hs := 6, h := 14, nW := 106616, E1 := 34545120, beta := 67108864, n1 := 785345,
    a0 := 174143, Wb0 := 1279312,
    bs := [348285, 522427, 696569, 870710, 1044853, 1218994],
    cs := [931027, 756885, 582743, 408602, 234459, 60318],
    lay := [(0, 29), (162, 27), (162, 27), (162, 27), (162, 27), (162, 27)],
    src := [[(0, 0), (4, 0), (8, 0), (8, 1), (16, 0), (16, 1)], [(1, 0), (5, 0), (9, 0), (10, 0), (17, 0), (18, 0)], [(2, 0), (6, 0), (11, 0), (12, 0), (19, 0), (20, 0)], [(2, 1), (6, 1), (13, 0), (14, 0), (21, 0), (22, 0)], [(3, 0), (7, 0), (15, 0), (15, 1), (23, 0), (23, 1)], [(3, 1), (7, 1), (15, 2), (15, 3), (23, 2), (23, 3)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] }
end Pilot.Nd57
end
