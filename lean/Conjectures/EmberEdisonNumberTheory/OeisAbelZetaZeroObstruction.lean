import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbelMellinHolomorphy.AbelMellin
import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound
import Conjectures.EmberEdisonNumberTheory.OeisAbelZetaZeroObstruction.GammaZetaPole

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a055615_abel_sum_disproof.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAbelZetaZeroObstruction : (∀ (f : ℝ → ℂ) (a : ℝ) (ρ : ℂ),
  MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) →
  0 < a → Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => Real.exp (-a * t)) →
  (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0) →
  (∀ s : ℂ, 2 < s.re → mellin f s = Complex.Gamma s / riemannZeta (s - 1)) →
  ¬ ∃ L : ℂ, Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L)) := by
  intro f a ρ hloc ha htop hρ hidentity hlim
  obtain ⟨L, hL⟩ := hlim
  exact OEIS.A055615.no_finite_abel_limit_of_zeta_zero hloc hL ha htop hρ hidentity
