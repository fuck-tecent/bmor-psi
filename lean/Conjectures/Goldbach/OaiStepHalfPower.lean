import Mathlib

theorem Conjectures.Goldbach.OaiStepHalfPower : (by
  classical
  exact
    ∀ ε R K c : ℝ, 0 < ε → 0 < R → 0 < K → R^(1+ε) < c → c < K*R^(1+ε/2) → R < K^((ε/2)⁻¹)) := by
  intro ε R K c hε hR hK h1 h2
  have hlt : R ^ (1 + ε) < K * R ^ (1 + ε / 2) := lt_trans h1 h2
  have hsplit : R ^ (1 + ε) = R ^ (ε / 2) * R ^ (1 + ε / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hpos : 0 < R ^ (1 + ε / 2) := Real.rpow_pos_of_pos hR _
  have hk : R ^ (ε / 2) < K := by
    rw [hsplit] at hlt
    exact lt_of_mul_lt_mul_right hlt hpos.le
  have he : 0 < (ε / 2)⁻¹ := by positivity
  have h3 : (R ^ (ε / 2)) ^ ((ε / 2)⁻¹) < K ^ ((ε / 2)⁻¹) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hR.le _) hk he
  have h4 : (R ^ (ε / 2)) ^ ((ε / 2)⁻¹) = R := by
    rw [← Real.rpow_mul hR.le, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [h4] at h3
  exact h3
