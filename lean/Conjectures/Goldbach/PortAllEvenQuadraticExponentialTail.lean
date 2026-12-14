import Mathlib

theorem Conjectures.Goldbach.PortAllEvenQuadraticExponentialTail : (by
  classical
  exact
    ∀ {κ L₀ L : ℝ}, 0 < L₀ → 2 ≤ κ * L₀ → L₀ ≤ L →
      L ^ 2 * Real.exp (-κ * L) ≤ L₀ ^ 2 * Real.exp (-κ * L₀)) := by
  intro κ L₀ L hL0 hκ hL
  have hLpos : 0 < L := lt_of_lt_of_le hL0 hL
  have ht : 0 ≤ L - L₀ := by linarith
  have hratio : 1 + (L - L₀) / L₀ = L / L₀ := by
    field_simp
    ring
  have hstep1 : L / L₀ ≤ Real.exp ((L - L₀) / L₀) := by
    have h := Real.add_one_le_exp ((L - L₀) / L₀)
    linarith [hratio]
  have hnn : 0 ≤ L / L₀ := le_of_lt (div_pos hLpos hL0)
  have hstep2 : (L / L₀) ^ 2 ≤ Real.exp ((L - L₀) / L₀) ^ 2 := by
    nlinarith [hstep1, Real.exp_pos ((L - L₀) / L₀), hnn]
  have hsq : Real.exp ((L - L₀) / L₀) ^ 2 = Real.exp (2 * ((L - L₀) / L₀)) := by
    rw [show 2 * ((L - L₀) / L₀) = (L - L₀) / L₀ + (L - L₀) / L₀ by ring]
    rw [Real.exp_add]
    ring
  have hk : 2 / L₀ ≤ κ := (div_le_iff₀ hL0).mpr (by linarith [hκ])
  have hle : 2 * ((L - L₀) / L₀) ≤ κ * (L - L₀) := by
    rw [show 2 * ((L - L₀) / L₀) = (2 / L₀) * (L - L₀) by ring]
    exact mul_le_mul_of_nonneg_right hk ht
  have hfinal : (L / L₀) ^ 2 ≤ Real.exp (κ * (L - L₀)) := by
    calc
      (L / L₀) ^ 2 ≤ Real.exp ((L - L₀) / L₀) ^ 2 := hstep2
      _ = Real.exp (2 * ((L - L₀) / L₀)) := hsq
      _ ≤ Real.exp (κ * (L - L₀)) := Real.exp_le_exp.mpr hle
  have hsq2 : (L / L₀) ^ 2 = L ^ 2 / L₀ ^ 2 := by
    field_simp
  have hL02 : 0 < L₀ ^ 2 := by positivity
  have hmul : L ^ 2 ≤ L₀ ^ 2 * Real.exp (κ * (L - L₀)) := by
    rw [hsq2] at hfinal
    have h := mul_le_mul_of_nonneg_right hfinal (le_of_lt hL02)
    rw [div_mul_cancel₀] at h
    · simpa [mul_comm] using h
    · exact ne_of_gt hL02
  have hexpL : 0 < Real.exp (-κ * L) := Real.exp_pos _
  have hmul2 : L ^ 2 * Real.exp (-κ * L) ≤
      L₀ ^ 2 * Real.exp (κ * (L - L₀)) * Real.exp (-κ * L) :=
    mul_le_mul_of_nonneg_right hmul (le_of_lt hexpL)
  have hexp_eq : Real.exp (κ * (L - L₀)) * Real.exp (-κ * L) = Real.exp (-κ * L₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    L ^ 2 * Real.exp (-κ * L) ≤
        L₀ ^ 2 * Real.exp (κ * (L - L₀)) * Real.exp (-κ * L) := hmul2
    _ = L₀ ^ 2 * (Real.exp (κ * (L - L₀)) * Real.exp (-κ * L)) := by ring
    _ = L₀ ^ 2 * Real.exp (-κ * L₀) := by rw [hexp_eq]
