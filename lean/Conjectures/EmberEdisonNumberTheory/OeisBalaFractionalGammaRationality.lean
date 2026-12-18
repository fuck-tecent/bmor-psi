import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBalaFractionalGammaRationality.GammaPairing

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaFractionalGammaRationality : (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℚ) (b : κ → ℚ) (n : ℕ),
  (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
  (∃ σ : {i : ι // Int.fract (a i * n) ≠ 0} ≃ {j : κ // Int.fract (b j * n) ≠ 0},
    ∀ i, Int.fract (a i.1 * n) = Int.fract (b (σ i).1 * n)) →
  ∃ r : ℚ, 0 < r ∧ (r : ℝ) =
    (∏ i, Real.Gamma (((a i * n : ℚ) : ℝ) + 1)) /
    (∏ j, Real.Gamma (((b j * n : ℚ) : ℝ) + 1))) := by
  intro ι κ _ _ a b n ha hb hpair
  exact ⟨BalaFractional.rationalRatio a b n, BalaFractional.rationalRatio_pos a b n ha hb,
    BalaFractional.gammaRatio_eq_cast_rationalRatio a b n ha hb hpair⟩
