import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbelMoebiusZetaZeroObstruction.Mellin

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a055615_abel_sum_disproof.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAbelMoebiusZetaZeroObstruction : (∀ (f : ℝ → ℂ),
  f = (fun t => (∑' n : ℕ, (n : ℂ) * (ArithmeticFunction.moebius n : ℂ) *
       (Real.exp (-(n : ℝ) * t) : ℂ))) →
  (∀ s : ℂ, 2 < s.re → mellin f s = Complex.Gamma s / riemannZeta (s - 1)) ∧
  (∀ ρ : ℂ, (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0) →
    ¬ ∃ L : ℂ, Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L))) := by
  intro f hf
  have hs : f = OEIS.A055615.moebiusAbelSeries := hf
  subst f
  exact ⟨fun _ hs => OEIS.A055615.mellin_moebiusAbelSeries_eq hs,
    fun _ hρ => OEIS.A055615.no_finite_abel_limit_of_zeta_zero_moebius hρ⟩
