import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanModelNormalization.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridGeometry : (by
  exact
    let γ := fun α : ℚ => (5 - 4 * α) / 3
    let τ := fun α : ℚ => (3 / 2 - α) / 2
    (∀ lo α hi : ℚ, lo ≤ α → α ≤ hi →
      Set.Icc (γ lo) (τ hi) ⊆ Set.Icc (γ α) (τ α) ∧
      Set.Icc (γ α) (τ α) ⊆ Set.Icc (γ hi) (τ lo)) ∧
    (∀ residual β p q : ℚ, 0 < β → 0 < q → 0 < p + q →
      (p / q ≤ residual / β - 1 ↔ β ≤ q * residual / (p + q))) ∧
    ∀ s : ℝ, 2 ≤ s → 4 * (s - 2) / s ^ 2 ≤ 2 * Real.log (s - 1) / s) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro lo α hi hlo hhi
    constructor
    · intro x hx
      have h := Set.mem_Icc.mp hx
      exact Set.mem_Icc.mpr ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩
    · intro x hx
      have h := Set.mem_Icc.mp hx
      exact Set.mem_Icc.mpr ⟨by linarith only [h.1, hhi], by linarith only [h.2, hlo]⟩
  · intro residual β p q hβ hq hpq
    rw [le_sub_iff_add_le, le_div_iff₀ hβ, le_div_iff₀ hpq]
    have h : (p / q + 1) * β * q = β * (p + q) := by
      field_simp [ne_of_gt hq] <;> ring
    constructor
    · intro he
      calc
        β * (p + q) = (p / q + 1) * β * q := h.symm
        _ ≤ residual * q := mul_le_mul_of_nonneg_right he hq.le
        _ = q * residual := mul_comm _ _
    · intro he
      refine le_of_mul_le_mul_right ?_ hq
      rw [h]
      simpa only [mul_comm q residual] using he
  · intro s hs
    have hs' : 0 < s := by linarith
    have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hs)
    rw [show s - 2 + 2 = s by ring, show 1 + (s - 2) = s - 1 by ring] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / s by positivity)
    calc
      4 * (s - 2) / s ^ 2 = (2 / s) * (2 * (s - 2) / s) := by
        field_simp <;> ring
      _ ≤ (2 / s) * Real.log (s - 1) := h'
      _ = 2 * Real.log (s - 1) / s := by ring
