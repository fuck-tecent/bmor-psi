import Mathlib

/-! Analytic identities for the integer interval algorithm.
The interpolation degree is d-1. Even d makes both denominator
corrections one-sided, including at the two endpoints. -/
open Finset MeasureTheory
noncomputable section
namespace Disc35.Integrals

def numerator (d : ℕ) (c x : ℝ) :=
  2 * ∑ i ∈ range d, c^i * (c-2*x)^(d-1-i)

theorem numerator_mul (d : ℕ) (c x : ℝ) :
    numerator d c x * x = c^d - (c-2*x)^d := by
  rw [numerator,← geom_sum₂_mul c (c-2*x) d]
  ring

theorem reciprocal {l h x : ℝ} (hl : 0 < l) (ha : l ≤ x) (hb : x ≤ h)
    {d : ℕ} (he : Even d) (hd : 0 < d) :
    0 ≤ numerator d (h+l) x ∧
    numerator d (h+l) x / (h+l)^d ≤ 1/x ∧
    1/x ≤ numerator d (h+l) x / ((h+l)^d - (h-l)^d) := by
  have hx := hl.trans_le ha
  have hh := hx.trans_le hb
  have ht : 0 < (h+l)^d - (h-l)^d :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith) hd.ne')
  have ha' : |h+l-2*x| ≤ h-l := abs_le.mpr ⟨by linarith,by linarith⟩
  have hu := pow_le_pow_left₀ (abs_nonneg _) ha' d
  rw [he.pow_abs] at hu
  have hn := he.pow_nonneg (h+l-2*x)
  refine ⟨nonneg_of_mul_nonneg_left ?_ hx,?_,?_⟩
  · rw [numerator_mul]
    linarith
  · rw [div_le_div_iff₀ (by positivity) hx,numerator_mul,one_mul]
    linarith
  rw [div_le_div_iff₀ hx ht,numerator_mul,one_mul]
  linarith

def dp (i : ℕ) (x : ℝ) := x^i / i.factorial

theorem dp_succ_deriv (i : ℕ) (x : ℝ) : HasDerivAt (dp (i+1)) (dp i x) x := by
  unfold dp
  convert! ((hasDerivAt_id' x).fun_pow (i+1)).div_const ((i+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have hne : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

theorem dp_integral (i : ℕ) (r : ℝ) : ∫ x in (0:ℝ)..r, dp i x = dp (i+1) r := by
  unfold dp
  rw [intervalIntegral.integral_div,integral_pow,zero_pow (by omega : i+1 ≠ 0),
    sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (↑i + 1 : ℝ),div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem dp_zero (i : ℕ) : dp (i+1) 0 = 0 := by simp [dp]

/-- Convolution of the two active pieces after translating their breaks to zero. -/
theorem dp_convolution (j k : ℕ) (r : ℝ) :
    ∫ x in (0:ℝ)..r, dp j x * dp k (r-x) = dp (j+k+1) r := by
  induction k generalizing j with
  | zero => simpa [dp] using dp_integral j r
  | succ k ih =>
    have hu (x : ℝ) : HasDerivAt (fun y => dp (k+1) (r-y)) (-dp k (r-x)) x := by
      simpa only [Function.comp_def,mul_neg_one] using
        (dp_succ_deriv k (r-x)).comp x ((hasDerivAt_id' x).const_sub r)
    have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=r)
      (u:=fun x => dp (k+1) (r-x)) (u':=fun x => -dp k (r-x))
      (v:=dp (j+1)) (v':=dp j) (fun x _ => hu x) (fun x _ => dp_succ_deriv j x)
      (by unfold dp; exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by unfold dp; exact Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [sub_self,dp_zero,zero_mul,mul_zero,sub_zero,neg_mul,intervalIntegral.integral_neg,
      zero_sub,neg_neg] at he
    simp_rw [mul_comm (dp (k+1) _),mul_comm (dp k _)] at he
    rw [he,ih,show j+1+k+1 = j+(k+1)+1 by omega]

end Disc35.Integrals
end
