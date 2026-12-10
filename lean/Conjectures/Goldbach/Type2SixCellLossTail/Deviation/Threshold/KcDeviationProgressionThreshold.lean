import Mathlib
import Main
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.MomentAndThreshold
/-
Source module: Conjectures.Goldbach.KcDeviationProgressionThreshold
Published main commit: 89752ab307bd3451d71108d846c2b5a29343bb46
Original SHA256: 3ed6f2b84b96f3ec63b9bd9ac64c3639e1e91497c271a33034add2e66000dabc
Change: task-private module imports and LF delivery only. Original declarations and attribution are retained.
-/

theorem Conjectures.Goldbach.KcDeviationProgressionThreshold : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C : ℝ, 0 < C ∧ ∀ (N ϑ : ℝ), 3 ≤ N → 0 < ϑ → ϑ ≤ 1 → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → ((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card ≤ C * (1 / ϑ ^ 2) * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by
  exact KcDeviation.kc_deviation_progression_threshold_under_grh
    (fun d _ ψ _ s h0 h1 hz => LFunction_eq_zero_re d ψ s h0 h1 hz)
