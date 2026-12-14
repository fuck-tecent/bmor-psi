import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding : (by
  exact
    let S : ℕ := 1000000000000
    (∀ u v : ℕ, 0 < v →
      (((S * u / v : ℕ) : ℚ) / S ≤ (u : ℚ) / v) ∧
      ((u : ℚ) / v ≤ (((S * u + v - 1) / v : ℕ) : ℚ) / S)) ∧
    (∀ x y : ℕ,
      (((x * y / S : ℕ) : ℚ) / S ≤ ((x : ℚ) / S) * ((y : ℚ) / S)) ∧
      (((x : ℚ) / S) * ((y : ℚ) / S) ≤ (((x * y + S - 1) / S : ℕ) : ℚ) / S)) ∧
    ∀ l a₁ a₃ t a₀ a₂ : ℕ,
      ((l + a₁ + a₃ + t - (a₀ + a₂) : ℕ) : ℤ) =
        max 0 ((l : ℤ) + a₁ + a₃ + t - (a₀ + a₂))) := by
  dsimp only
  refine ⟨fun u v hv => ⟨Landau.floorScaled_spec u v hv, Landau.ceilScaled_spec u v hv⟩,
    fun x y => ⟨Landau.mulDown_spec x y, Landau.mulUp_spec x y⟩, ?_⟩
  intro l a₁ a₃ t a₀ a₂
  exact Landau.recursiveCellSavingFromTerms_int_eq_max l a₁ a₃ t a₀ a₂
