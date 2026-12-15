import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToDedekindZetaContinuations

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/lean/erh_bridge/ERHBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToGreen93 : ((∀ (F : Type) [Field F] [NumberField F],
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ s : ℂ, 1 < s.re → W s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → W s = 0 → s.re = 1 / 2)) →
    let poly := fun (n : ℕ) (a : Fin n → Fin 2) =>
      (Polynomial.X : Polynomial ℤ) ^ n +
        ∑ j : Fin n, Polynomial.C ((a j : ℕ) : ℤ) * Polynomial.X ^ (j : ℕ)
    letI := Classical.propDecidable
    let prob := fun n : ℕ =>
      ((Finset.univ.filter fun a : Fin n → Fin 2 =>
        (poly n a).coeff 0 ≠ 0 ∧ Irreducible (poly n a)).card : ℝ) /
      (Finset.univ.filter fun a : Fin n → Fin 2 => (poly n a).coeff 0 ≠ 0).card
    ((∀ (K : Type) [Field K] [NumberField K] (f : Polynomial ℤ) (a : K),
    f ≠ 0 → (∀ i, f.coeff i = 0 ∨ f.coeff i = 1) → Polynomial.aeval a f = 0 →
    IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ →
    ∀ (Z : ℂ → ℂ), DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) →
    (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → Filter.Tendsto prob Filter.atTop (nhds 1)) →
    Filter.Tendsto prob Filter.atTop (nhds 1)) := by
  intro h
  dsimp only
  intro transfer
  exact transfer (fun K _ _ f a hf hcoeff hroot hgen => Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToDedekindZetaContinuations h K)
