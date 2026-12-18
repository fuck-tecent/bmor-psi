import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBalaGoodPrimeFactor
import Conjectures.EmberEdisonNumberTheory.OeisBalaFractionalFactorCount.FactorCount

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md#2-primes-not-dividing-d
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaFractionalFactorCount : (∀ (p e : ℕ) (f : ℚ) (K : ℕ), p.Prime → (¬ p ∣ f.den) →
      ∃ a : ℕ, a < p ^ e ∧ (p : ℤ) ^ e ∣ (a : ℤ) * f.den + f.num ∧
        ((Finset.Icc 0 K).filter (fun j : ℕ =>
          ((j : ℚ) + f = 0 ∨ (e : ℤ) ≤ padicValRat p ((j : ℚ) + f)))).card =
          (Int.floor ((K : ℝ) / ((p ^ e : ℕ) : ℝ) - (a : ℝ) / ((p ^ e : ℕ) : ℝ)) +
            Int.floor ((a : ℝ) / ((p ^ e : ℕ) : ℝ)) + 1).toNat) := by
  intro p e f K hp hden
  let a := BalaFractionalFactor.factorResidue p e f hp hden
  refine ⟨a, BalaFractionalFactor.factorResidue_lt p e f hp hden,
    BalaFractionalFactor.factorResidue_dvd p e f hp hden, ?_⟩
  rw [BalaFractionalFactor.valuationFilter_eq_solutionFinset p e f K hp hden]
  exact BalaFractionalFactor.factorSolutionFinset_card p e f K hp hden
