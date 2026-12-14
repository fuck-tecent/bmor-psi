import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.VaughanBridge
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PrimeWindowCore
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.DeepDirichlet
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ScaledMain
import Mathlib.Tactic.Linarith

open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
open scoped Interval
namespace SignedArcs

theorem logPrimePhase_partial (x t : ℝ) :
    (∑ k ∈ Icc 0 ⌊t⌋₊, logPrimePhase x k) = logPrimeExpSum t x := by
  unfold logPrimeExpSum logPrimePhase
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [Nat.mem_primesLE]

theorem logPrimeScale_range {X P : ℝ} {q : ℕ} (hX : 0 < X) (hP : 0 < P)
    (hlo : P ≤ (q : ℝ)) (hhi : (q : ℝ) ≤ X/P) :
    vaughanPrimeScale X q ≤ 2*X/Real.sqrt P + X^(4/5 : ℝ) := by
  have hq := hP.trans_le hlo
  have hs := Real.sqrt_pos.mpr hP
  have h1 : X*(q : ℝ)^(-(1/2 : ℝ)) ≤ X/Real.sqrt P := by
    rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hX.le hs (Real.sqrt_le_sqrt hlo)
  have h3 : X^(1/2 : ℝ)*(q : ℝ)^(1/2 : ℝ) ≤ X/Real.sqrt P := by
    apply (le_div_iff₀ hs).mpr
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul hq.le]
    have hh := (le_div_iff₀ hP).mp hhi
    calc _ ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _)
         _ = _ := Real.mul_self_sqrt hX.le
  unfold vaughanPrimeScale
  rw [mul_div_assoc]
  linarith only [h1,h3]

theorem deep_arc_weighted_vaughan (w : ℝ → ℂ) {X P x A B : ℝ}
    (hX : 2 ≤ X) (hP : 0 < P) (hPX : P ≤ X)
    (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hw' : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖deriv w u‖ ≤ A)
    (hwB : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖w u‖ ≤ B)
    (hout : ∀ q : ℚ, (q.den : ℝ) ≤ P →
      2 * P / ((q.den : ℝ) * X) < |x - (q : ℝ)|) :
    ‖windowLogPrimeSum w X x‖ ≤
      10016 * (2*X/Real.sqrt P + X^(4/5 : ℝ)) * (Real.log X)^4 * A := by
  have hXp : 0 < X := by linarith
  obtain ⟨q,hqlo,hqhi,happrox⟩ := rat_deep_arc_dirichlet_floor x X P hP hPX hout
  have happ : |x - (q.num : ℝ)/(q.den : ℝ)| ≤ 1/(q.den : ℝ)^2 := by
    simpa only [Rat.cast_def] using happrox
  let E := 10016 * (2*X/Real.sqrt P + X^(4/5 : ℝ)) * (Real.log X)^4
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : ∀ t ∈ Set.Icc (0:ℝ) X, ‖∑ k ∈ Icc 0 ⌊t⌋₊, logPrimePhase x k‖ ≤ E := by
    intro t ht
    rw [logPrimePhase_partial]
    by_cases ht2 : 2 ≤ t
    · have hu := logPrimeExpSum_vaughan_bound ht2 q.pos q.reduced happ
      apply hu.trans
      have hs := (vaughanPrimeScale_mono ht.1 ht.2 q.den).trans
        (logPrimeScale_range hXp hP hqlo.le hqhi)
      have hlog := Real.log_le_log (show 0 < t by linarith) ht.2
      have hlog0 := Real.log_nonneg (show 1 ≤ t by linarith)
      have hs0 : 0 ≤ vaughanPrimeScale t q.den := by unfold vaughanPrimeScale; positivity
      dsimp [E]
      gcongr
    · have hf : Nat.primesLE ⌊t⌋₊ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hple,hprime⟩ := Nat.mem_primesLE.mp hp
        have hf := Nat.floor_le ht.1
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
        have hpt : (p : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hple
        exact ht2 (hp2.trans (hpt.trans hf))
      simpa [logPrimeExpSum,hf] using hE
  have H := WeightedTwists.scaled_linear_principal_weighted_error (logPrimePhase x)
    w 0 (v := 0) hXp hE hw h0 h1 hw' hwB (by simpa using hc)
  simpa [windowLogPrimeSum, WeightedTwists.scaledTwist, WeightedTwists.expTwist] using H

end SignedArcs
