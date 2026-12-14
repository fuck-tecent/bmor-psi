import Mathlib

theorem Conjectures.Goldbach.ExplorePageSiegelZeroRepulsionExclusionInterval : (letI := Classical.propDecidable;
∀ (x Q c A β : ℝ), Real.exp 1 < x → 1 < Q → 0 < c → 0 < A → β ≤ 1 - c / Real.log Q → x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) ∧ ((A / c) * Real.log Q * Real.log (Real.log x) ≤ Real.log x → x ^ β ≤ x / (Real.log x) ^ A)) := by
  intro x Q c A β hx hQ hc hA hβ
  have hx1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hL0 : 0 < Real.log x := by linarith
  have hlQ : 0 < Real.log Q := Real.log_pos hQ
  have hcne : c ≠ 0 := hc.ne'
  have h1 : x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) := by
    calc x ^ β ≤ x ^ (1 - c / Real.log Q) := Real.rpow_le_rpow_of_exponent_le hx1.le hβ
      _ = x * Real.exp (-c * Real.log x / Real.log Q) := by
        rw [Real.rpow_def_of_pos hx0]
        have e : Real.log x * (1 - c / Real.log Q) = Real.log x + (-c * Real.log x / Real.log Q) := by
          ring
        rw [e, Real.exp_add, Real.exp_log hx0]
  refine ⟨h1, fun h => ?_⟩
  have hAc : c * (A / c) = A := by field_simp
  have key2 : A * Real.log Q * Real.log (Real.log x) ≤ c * Real.log x := by
    have h' := mul_le_mul_of_nonneg_left h hc.le
    have e2 : c * (A / c * Real.log Q * Real.log (Real.log x)) = (c * (A / c)) * Real.log Q * Real.log (Real.log x) := by
      ring
    rw [e2, hAc] at h'
    exact h'
  have key : -c * Real.log x / Real.log Q ≤ -A * Real.log (Real.log x) := by
    rw [div_le_iff₀ hlQ]
    nlinarith
  have hpow : (Real.log x) ^ A = Real.exp (A * Real.log (Real.log x)) := by
    rw [Real.rpow_def_of_pos hL0, mul_comm]
  calc x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) := h1
    _ ≤ x * Real.exp (-A * Real.log (Real.log x)) := by
        apply mul_le_mul_of_nonneg_left _ hx0.le
        exact Real.exp_le_exp.mpr key
    _ = x / (Real.log x) ^ A := by
        rw [hpow, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
