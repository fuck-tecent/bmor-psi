import Mathlib

theorem Conjectures.Goldbach.AlpogeRouteRatiosShiftedLogPowerMaximum : (∀ (γ m u₀ : ℝ), 0 < γ → 0 ≤ m → 0 < u₀ →
      let u := max u₀ (m/γ)
      ∀ x : ℝ, u₀ ≤ x → x^m*Real.exp (-γ*x) ≤ u^m*Real.exp (-γ*u)) := by
  intro γ m u₀ hγ hm hu₀ u x hx
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀ (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le hu₀ hx
  have hlog : Real.log (x / u) ≤ x / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx_pos hu_pos)
  have hmul : m * Real.log (x / u) ≤ m * (x / u - 1) :=
    mul_le_mul_of_nonneg_left hlog hm
  have hlin : m * (x / u - 1) ≤ γ * (x - u) := by
    by_cases hcase : m / γ ≤ u₀
    · have hu_eq : u = u₀ := max_eq_left hcase
      have hmu : m / u ≤ γ := by
        rw [div_le_iff₀ hu_pos]
        have h1 : m ≤ u₀ * γ := (div_le_iff₀ hγ).mp hcase
        rw [hu_eq]
        linarith
      have hxu : 0 ≤ x - u := by rw [hu_eq]; linarith
      have hEq : m * (x / u - 1) = (m / u) * (x - u) := by
        field_simp [hu_pos.ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hmu hxu
    · push Not at hcase
      have hu_eq : u = m / γ := max_eq_right hcase.le
      have hEq : m * (x / u - 1) = γ * (x - u) := by
        rw [hu_eq]
        have hm_pos : 0 < m := by
          have : 0 < m / γ := lt_trans hu₀ hcase
          exact (div_pos_iff_of_pos_right hγ).mp this
        field_simp [hγ.ne', hm_pos.ne']
      rw [hEq]
  have hexp_le : m * Real.log x - γ * x ≤ m * Real.log u - γ * u := by
    rw [Real.log_div hx_pos.ne' hu_pos.ne'] at hmul
    linarith
  have hL : x ^ m * Real.exp (-γ * x) = Real.exp (m * Real.log x - γ * x) := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
    congr 1
    ring
  have hR : u ^ m * Real.exp (-γ * u) = Real.exp (m * Real.log u - γ * u) := by
    rw [Real.rpow_def_of_pos hu_pos, ← Real.exp_add]
    congr 1
    ring
  rw [hL, hR]
  exact Real.exp_le_exp.mpr hexp_le
