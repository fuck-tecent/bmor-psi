import Mathlib

theorem Conjectures.Goldbach.ExploreMontgomeryVaughanHilbertDiagonalDominance : (by
  classical
  exact ∀ (I : Finset ℕ) (w : ℕ → ℝ) (δ₀ T E_off : ℝ), (∀ r ∈ I, 0 ≤ w r) → 0 < δ₀ →
    3 * Real.pi / δ₀ ≤ T → |E_off| ≤ (3 * Real.pi / (2 * δ₀)) * Finset.sum I w →
    |E_off| ≤ (1 / 2) * T * Finset.sum I w ∧
      (1 / 2) * T * Finset.sum I w ≤ T * Finset.sum I w + E_off ∧
      T * Finset.sum I w + E_off ≤ (3 / 2) * T * Finset.sum I w) := by
  intro I w δ₀ T E hw hδ hT hE
  have hS : 0 ≤ Finset.sum I w := Finset.sum_nonneg fun r hr => hw r hr
  have hT' : 3 * Real.pi ≤ T * δ₀ := (div_le_iff₀ hδ).mp hT
  have hA : 3 * Real.pi / (2 * δ₀) ≤ T / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hT', hδ]
  have h2 : |E| ≤ T / 2 * Finset.sum I w :=
    hE.trans (mul_le_mul_of_nonneg_right hA hS)
  have h3 : -|E| ≤ E := neg_abs_le E
  have h4 : E ≤ |E| := le_abs_self E
  refine ⟨?_, ?_, ?_⟩
  · have : (1 / 2) * T * Finset.sum I w = T / 2 * Finset.sum I w := by ring
    rw [this]
    exact h2
  · nlinarith [h2, h3, hS]
  · nlinarith [h2, h4, hS]
