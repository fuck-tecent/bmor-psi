import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToHooley

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/lean/erh_bridge/ERHBridge.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisAlpogeHooleyArtinConstant : ((∀ (F : Type) [Field F] [NumberField F],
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
  let artin := ∏' p : Nat.Primes,
      (1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)) : ℝ)
  (∀ a a₀ b : ℤ, a = a₀ * b ^ 2 →
    (∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m) →
    Squarefree a₀ → ¬Int.ModEq 4 a₀ 1 → erh a → density a artin) →
  ∀ a a₀ b : ℤ, a = a₀ * b ^ 2 →
    (∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m) →
    Squarefree a₀ → ¬Int.ModEq 4 a₀ 1 → density a artin) := by
  intro h
  dsimp only
  intro transfer a a₀ b ha hpow hsf hmod
  exact transfer a a₀ b ha hpow hsf hmod (Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToHooley h a)
