import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.PrimeFactorCount

/-
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/External/RobinOmega/PrimeFactorCount.lean
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound :
    ∀ N : ℕ, 3 ≤ N → (N.primeFactors.card : ℝ) < (13841 / 10000 : ℝ) * Real.log N / Real.log (Real.log N) := by
  intro N hN
  simpa only [show (1.3841 : ℝ) = 13841 / 10000 by norm_num] using
    (BuchstabSwitching.External.robinOmegaBound_holds N hN)
