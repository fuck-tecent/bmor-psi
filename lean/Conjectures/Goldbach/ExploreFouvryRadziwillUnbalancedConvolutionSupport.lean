import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.ExploreFouvryRadziwillUnbalancedConvolutionSupport : (letI := Classical.propDecidable;
∀ (X M N α : ℝ),
  16 ≤ X → 1 ≤ M → 1 ≤ N → M * N = X →
  0 < α → α < ((1 : ℝ) / 2) →
  M ≤ X ^ α →
  (X ^ (1 - α) ≤ N) ∧
  (M / N ≤ X ^ (2 * α - 1)) ∧
  (X ^ (2 * α - 1) < 1)) := by
  intro X M N α hX hM hN hMN hα hαhalf hbound
  have hXpos : 0 < X := by linarith
  have hXnonneg : 0 ≤ X := le_of_lt hXpos
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := by linarith
  have hpowpos : 0 < X ^ α := Real.rpow_pos_of_pos hXpos α
  have hpowprod : X ^ α * X ^ (1 - α) = X := by
    rw [← Real.rpow_add hXpos]
    ring_nf
    simp
  have hNbound : X ^ (1 - α) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_right hbound (le_of_lt hNpos)]
  have hsupportpos : 0 < X ^ (1 - α) :=
    Real.rpow_pos_of_pos hXpos (1 - α)
  have hratio : M / N ≤ X ^ α / X ^ (1 - α) := by
    exact div_le_div₀ (le_of_lt hpowpos) hbound hsupportpos hNbound
  have hratioeq : X ^ α / X ^ (1 - α) = X ^ (2 * α - 1) := by
    rw [← Real.rpow_sub hXpos]
    congr 1
    ring
  have hnegative : 2 * α - 1 < 0 := by linarith
  have hsmall : X ^ (2 * α - 1) < 1 := by
    calc
      X ^ (2 * α - 1) < X ^ (0 : ℝ) := by
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) hnegative
      _ = 1 := by simp
  exact ⟨hNbound, hratioeq ▸ hratio, hsmall⟩
