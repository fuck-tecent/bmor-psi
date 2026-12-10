import Mathlib
import Conjectures.Goldbach.KcDeviationProgressionSqrtSavingV2.ProgSqrtSaving

theorem Conjectures.Goldbach.KcDeviationProgressionSqrtSavingV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (γ δ : ℝ), 0 < γ → γ < 1/2 → 0 < δ → ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧ ∀ (N : ℝ) (a d : ℤ) (m : ℕ), 3 ≤ N → d ≠ 0 → (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) → Real.log (m : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * N))) ^ (2 + δ)) → ∀ ϑ : ℝ, (1 / 2 : ℝ) * Real.exp (-(Real.log (m : ℝ)) ^ γ) ≤ ϑ → ((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card < Real.sqrt (m : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))))) := by
  exact KcProgSqrtV2.prog_sqrt_saving_main
