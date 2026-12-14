import Mathlib
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack099
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack044
import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack053
import Conjectures.TwinPrimes.RefinedChenCount1715218.IntegrationPack022
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.TwinPrimes.PrimeSquareMinusTwoUpperSieve

/-
Fourier and spectral estimates include adaptations of Erdos287,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
The dispersion argument here treats auxiliary primes and shift minus two.
-/

theorem Conjectures.TwinPrimes.RefinedChenCount1715218 : (letI := Classical.propDecidable;
let C₂ : ℝ := ∏' ℓ : Nat.Primes, if 2 < ℓ.1 then 1 - 1 / ((ℓ.1 : ℝ) - 1)^2 else 1;
let M : ℕ → ℝ := fun X => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2;
∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
  (9 : ℝ) / 250 * M X < (((Finset.range (X + 1)).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      p + 2 = r * q ∧ r^500000 ≤ q^357609).card : ℝ)) := by
  apply Chen1715.Join.target_of_signal
  apply Chen1715.Normal.signal_lower
  exact ⟨1, one_pos, fun _ hu =>
    Chen1715.Weight.eventually_AP_of_typeII hu.1 (Chen1715.refined_typeII hu.1)⟩
