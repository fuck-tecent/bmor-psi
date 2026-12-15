import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbelMellinHolomorphy.AbelMellin

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a055615_abel_sum_disproof.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAbelMellinHolomorphy : (∀ (f : ℝ → ℂ) (L : ℂ) (a : ℝ),
  MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) →
  Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) →
  0 < a → Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => Real.exp (-a * t)) →
  DifferentiableOn ℂ (mellin f) {s : ℂ | 0 < s.re}) := by
  intro f L a hloc hzero ha htop
  exact OEIS.A055615.mellin_differentiableOn_rightHalfPlane_of_tendsto_exp hloc hzero ha htop
