import Mathlib
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8

/-!
Odd moduli up to 51 with a `log x` margin: the odd-modulus bound with constant 3361
(`Taska9051c7eb801df007d777fa8`, moduli up to 52) leaves room for `log x`, because
x / (3360 log x) - x / (3361 log x) = x / (3360 * 3361 * log x) ≥ log x once
3360 * 3361 * (log x)^2 ≤ x, which holds for x ≥ 10^12.
-/

theorem Conjectures.Cuts.Task26b6cafdb6d41fa76cbd3c17 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) := by
  have log_sq_le : ∀ (x : ℝ), (10 : ℝ) ^ 12 ≤ x →
      3360 * 3361 * Real.log x ^ 2 ≤ x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
    set y : ℝ := x ^ (((8 : ℕ) : ℝ)⁻¹) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
    have hy8 : y ^ 8 = x := Real.rpow_inv_natCast_pow hx0 (by norm_num)
    have hlog : Real.log x ≤ y / ((8 : ℕ) : ℝ)⁻¹ :=
      Real.log_le_rpow_div hx0 (by norm_num)
    have hlog' : Real.log x ≤ 8 * y := by
      have : y / ((8 : ℕ) : ℝ)⁻¹ = 8 * y := by push_cast; field_simp
      linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hy31 : 31 ≤ y := by
      by_contra h
      push Not at h
      have : y ^ 8 < (31 : ℝ) ^ 8 := pow_lt_pow_left₀ h hy0 (by norm_num)
      rw [hy8] at this
      norm_num at this
      linarith
    have hy6 : (31 : ℝ) ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy31 6
    have hsq : Real.log x ^ 2 ≤ 64 * y ^ 2 := by nlinarith
    calc 3360 * 3361 * Real.log x ^ 2 ≤ 3360 * 3361 * (64 * y ^ 2) := by nlinarith
      _ ≤ y ^ 6 * y ^ 2 := by nlinarith
      _ = x := by rw [← hy8]; ring
  intro q a x hq3 hq51 hqo haq hcop hx
  have hb := Conjectures.Cuts.Taska9051c7eb801df007d777fa8 q a x hq3 (by omega) hqo haq hcop hx
  have hxr : (10 : ℝ) ^ 12 ≤ (x : ℝ) := by exact_mod_cast hx
  have hL := log_sq_le (x : ℝ) hxr
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hgap : Real.log (x : ℝ) ≤ (x : ℝ) / (3360 * Real.log x) - (x : ℝ) / (3361 * Real.log x) := by
    have e : (x : ℝ) / (3360 * Real.log x) - (x : ℝ) / (3361 * Real.log x)
        = (x : ℝ) / (3360 * 3361 * Real.log x) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  linarith
