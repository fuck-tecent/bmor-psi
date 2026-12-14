import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.FromDistribution
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1211

theorem Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold : (letI := Classical.propDecidable;
(∀ (x y : ℕ) (a : ℕ → ℕ),
  2 ≤ x → 1 ≤ y →
  (∀ t ∈ Finset.Icc 1 y,
    ∃ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime),
      t % p = (a p) % p) →
  ∃ m ∈ Finset.Icc (x + 1)
      (x + (∏ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime), p)),
    ∀ t ∈ Finset.Icc 1 y, ¬(m + t).Prime) ∧
(∃ (c_cov : ℝ) (X₀ : ℕ),
  0 < c_cov ∧ 30 ≤ X₀ ∧
  ∀ x : ℕ, X₀ ≤ x →
    ∃ a : ℕ → ℕ,
      ∀ t ∈ Finset.Icc 1
          ⌊c_cov * (x : ℝ) * Real.log (x : ℝ) *
            Real.log (Real.log (Real.log (x : ℝ))) /
              Real.log (Real.log (x : ℝ))⌋₊,
        ∃ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime),
          t % p = (a p) % p)) := by
  exact fgkmt_from_prime_distribution FgkmtInput1211.OMA.solution

/- The CRT argument and the final bound in the frozen formulation were written for this submission.
The analytic proof adapts the Erdős 687 FGKMT variant in lefttosolve2/open-math-agents,
revision 43881c5516ba9aaff45c70dd515a356516d83e01. Credits include JamesSlash, carterleffen,
ivillar, Abubakar2105, chris01-dev, NicholasWierenga, Pantelis Papageorgiou, Marcus Buffett,
Jonas Whidden and the contributors of the OpenAI LongGapsBetweenPrimes project.
The local version uses the prime number theorem in Mathlib, separates the hypotheses into
modules, updates the arguments for the pinned version and gives a covering witness.
The original materials and these changes are distributed under Apache-2.0.
A copy of the license is included in the root LICENSE file of this repository.
https://www.apache.org/licenses/LICENSE-2.0
-/
