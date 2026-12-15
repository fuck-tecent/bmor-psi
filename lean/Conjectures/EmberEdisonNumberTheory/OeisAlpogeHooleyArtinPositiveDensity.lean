import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToHooley

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/lean/erh_bridge/ERHBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAlpogeHooleyArtinPositiveDensity : ((∀ (F : Type) [Field F] [NumberField F],
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ s : ℂ, 1 < s.re → W s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → W s = 0 → s.re = 1 / 2)) →
  let erh := fun a : ℤ => ∀ k : ℕ, Squarefree k →
    let K := (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField
    letI := NumberField.of_module_finite ℚ K
    ∀ (Z : ℂ → ℂ), DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) →
      (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2
  letI := Classical.propDecidable
  let density := fun (a : ℤ) (d : ℝ) => Filter.Tendsto
    (fun N : ℕ =>
      ((Finset.range N).filter fun p => p.Prime ∧ orderOf (a : ZMod p) = p - 1).card /
        (((Finset.range N).filter Nat.Prime).card : ℝ)) Filter.atTop (nhds d)
  (∀ a : ℤ, ¬IsSquare a → a ≠ -1 → erh a → ∃ d > 0, density a d) →
  ∀ a : ℤ, ¬IsSquare a → a ≠ -1 → ∃ d > 0, density a d) := by
  intro h
  dsimp only
  intro transfer a ha hneg
  exact transfer a ha hneg (Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToHooley h a)
