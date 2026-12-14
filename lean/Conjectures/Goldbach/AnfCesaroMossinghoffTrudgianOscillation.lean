import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Oscillation
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GenerateLambda
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Combine

/-!
# Two-sided oscillation of the summatory Goldbach error

The oscillation problem and phase search draw on M. J. Mossinghoff and T. S. Trudgian,
The size of oscillations in the Goldbach conjecture, arXiv 2006.14742.

A one-sided bound gives a sign condition on the prime Laplace series.
Landau continuation then implies RH inside the contradiction argument.
The Abel limits of the Dirichlet series give positive definite coefficients.
The positive excursion follows by evaluating the resulting Fourier series at
zero. For the other direction a finite certificate uses a simultaneous
approximation found by lattice reduction. The kernel checks both eta
estimates for every interval, the phase inequalities and the disjoint sum.
No assumption on linear independence or tabulated zeros is used.
-/

open CesOsc

theorem Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    (∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      ((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2 > ((2 : ℝ) / 25) * (X : ℝ) ^ ((3 : ℝ) / 2)) ∧
    (∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      ((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2 < -((2 : ℝ) / 25) * (X : ℝ) ^ ((3 : ℝ) / 2))) := by
  classical
  simpa only [lambda_eq, err, goldCount] using
    And.intro positive_excursion (negative_excursion Certificate.contradiction)
