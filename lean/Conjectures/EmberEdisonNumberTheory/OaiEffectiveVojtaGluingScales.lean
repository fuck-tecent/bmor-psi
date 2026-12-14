import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingScales.GluingScales

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingScales : ((∀ B : ℝ, 10 ^ 10 ≤ B → B ^ 3 ≤ Real.exp B) ∧
    (∀ A c B : ℝ, 10 ^ 10 ≤ A → 1 ≤ c → Real.exp (A + c) ≤ B → c ≤ B / 100) ∧
    (∀ B : ℝ, ∀ s : ℕ, 10 ^ 10 ≤ B → (s : ℝ) ≤ B →
      ((s : ℝ) - 1) * B ≤ B ^ 3 / 2) ∧
    (∀ B K : ℝ, 10 ^ 10 ≤ B → 1 ≤ K → K * B ^ 2 + B ≤ B ^ 3 * K / 2) ∧
    (∀ B : ℝ, 10 ^ 10 ≤ B → B ≤ B ^ 3 / 2) ∧
    (∀ B K : ℝ, 10 ^ 10 ≤ B → Real.exp B ≤ K → B ^ 3 + B + K / B ^ 3 ≤ K / B)) := by
  exact ⟨fun _ h => EffectiveVojtaGluingScales.cube_le_exp_of_ten_pow_ten_le h,
    fun _ _ _ hA hc hB => EffectiveVojtaGluingScales.le_div_hundred_of_hundred_mul_le
      ((EffectiveVojtaGluingScales.hundred_mul_le_exp_add_of_ten_pow_ten_le hA hc).trans hB),
    fun _ _ hB hs => EffectiveVojtaGluingScales.sub_one_mul_natCast_le_half_cube hs hB,
    fun _ _ hB hK => EffectiveVojtaGluingScales.mul_sq_add_le_half_cube_mul_of_ten_pow_ten_le hB hK,
    fun _ hB => EffectiveVojtaGluingScales.le_half_cube_of_ten_pow_ten_le hB,
    fun _ _ hB hK => EffectiveVojtaGluingScales.cube_add_self_add_div_cube_le_div_of_exp_le hB hK⟩
