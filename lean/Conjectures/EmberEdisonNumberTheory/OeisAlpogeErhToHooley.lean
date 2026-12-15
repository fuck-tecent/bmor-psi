import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToDedekindZetaContinuations

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/lean/erh_bridge/ERHBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToHooley : ((∀ (F : Type) [Field F] [NumberField F],
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ s : ℂ, 1 < s.re → W s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → W s = 0 → s.re = 1 / 2)) →
  ∀ (a : ℤ) (k : ℕ), Squarefree k →
    let K := (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField
    letI := NumberField.of_module_finite ℚ K
    ∀ (Z : ℂ → ℂ), DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) →
    (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) := by
  intro h a k hk
  let K := (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField
  exact @Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToDedekindZetaContinuations
    h K inferInstance (NumberField.of_module_finite ℚ K)
