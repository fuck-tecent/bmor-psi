import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiGaussianMoatLattice.GaussianMoat.SignedArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/GaussianMoat/SignedArithmetic.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiGaussianMoatLattice :
    ((∀ (N : ℤ), ({z : GaussianInt | z.norm ≤ N} : Set GaussianInt).Finite) ∧
    (∀ (a z w : GaussianInt), a ∣ z → a ∣ w →
      |z.re * w.im - z.im * w.re| < a.norm → z.re * w.im - z.im * w.re = 0) ∧
    (∀ (a z w : GaussianInt), z ≠ w →
      dist (z : ℂ) (w : ℂ) ^ 2 < (a.norm : ℝ) → ¬ a ∣ z - w)) := by
  exact ⟨OAI.GaussianMoat.finite_norm_le,
    fun _ _ _ => OAI.GaussianMoat.determinant_eq_zero_of_common_factor,
    fun _ _ _ => OAI.GaussianMoat.not_dvd_sub_of_dist_sq_lt⟩
