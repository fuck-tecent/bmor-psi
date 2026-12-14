import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Gate
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Grid
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneCheck
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdPages

/-! Each phase compares rows at every fourth grid point. The first
upper and last lower bounds are not needed by any adjacent cell. -/

namespace QuadAP.LaneBridge

open QuadAP.Grid PrimePowerAP.WordOps PrimePowerAP.NodeMoments

def Covered (q a : ℕ) : Prop :=
  ∀ i < Count q, ∀ u : Bool, (if u then 0 < i else i+1 < Count q) →
    CoversSide q a (J0 q + i) u

theorem Covered.cell {q a : ℕ} (h : Covered q a) {i : ℕ} (hi : i+1 < Count q) :
    CoversSide q a (J0 q + i) false ∧ CoversSide q a (J0 q + (i+1)) true :=
  ⟨h i (by omega) false hi, h (i+1) hi true (Nat.succ_pos _)⟩

theorem covered {q w n a : ℕ} (hw : 96 ≤ w) (hn : Count q = 4*n)
    {thr : ℕ → Bool → ℕ} (hv : ThresholdPages.Certified q w thr)
    {rows : ℕ → Bool → Bool → ℕ} (s : ℕ → Bool → Bool → ℕ → ℕ)
    (he : ∀ p < 4, ∀ u m : Bool, rows p u m = packed w n (s p u m))
    (hb : ∀ p < 4, ∀ i < n, ∀ u m : Bool, s p u m i ≤ 1408 * rowCap)
    (hs : ∀ p < 4, ∀ u : Bool, ∀ i < n,
      (s p u false i : ℤ) - s p u true i =
        Strict.side (Even4AP.rate q) q 1000000000 a (J0 q + p + 4*i) u)
    (ok : LaneCheck.batch w n thr rows = true) : Covered q a := by
  intro j hj u ht
  obtain ⟨p,hp,i,hi,rfl⟩ : ∃ p < 4, ∃ i < n, j = p + 4*i :=
    ⟨j % 4, Nat.mod_lt _ (by decide), j / 4, by omega, (Nat.mod_add_div j 4).symm⟩
  obtain ⟨T, hpack, hfit, hgate⟩ := hv p hp u
  rw [show Count q / 4 = n by omega] at hpack hfit hgate
  have hle := LaneCheck.run_sound hw (he p hp u false) (he p hp u true) hpack
    (fun t h => hb p hp t h u false) (fun t h => hb p hp t h u true) hfit
    (LaneCheck.batch_ok ok hp u) hi
  rw [hs p hp u i hi] at hle
  rw [← Nat.add_assoc]
  exact ⟨_, hgate i hi ht, hle⟩

end QuadAP.LaneBridge
