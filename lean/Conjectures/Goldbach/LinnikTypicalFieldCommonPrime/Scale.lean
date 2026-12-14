import Mathlib

namespace Sesame7.Typical
open Finset Filter

theorem theta_lower : ∀ᶠ x : ℝ in atTop, x / 4 < Chebyshev.theta x := by
  have sm := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < (1:ℝ)/100 by norm_num)
  filter_upwards [sm,eventually_ge_atTop 8] with x h hx
  have h1 : 1 ≤ x := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have le : Real.log (x+2) ≤ 2 * Real.log x := by
    have hi := Real.log_le_log (show 0 < x+2 by linarith) (show x+2 ≤ x^2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hi
    exact hi
  have mul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have lt := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr h1)
  nlinarith only [hx,hs,mul,lt,h,le,Chebyshev.theta_ge' h1, sq_nonneg (Real.sqrt x - 1)]

theorem theta_id (X : ℕ) :
    Chebyshev.theta (Real.sqrt X) =
      ∑ p ∈ (Icc 2 (Nat.sqrt X)).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_Icc,Real.nat_floor_real_sqrt_eq_nat_sqrt]
  congr 1
  ext p
  simp only [mem_filter,mem_Icc]
  exact ⟨fun ⟨⟨_,h⟩,hp⟩ => ⟨⟨hp.two_le,h⟩,hp⟩,
    fun ⟨⟨_,h⟩,hp⟩ => ⟨⟨Nat.zero_le _,h⟩,hp⟩⟩

theorem logs (n : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^n ≤ c * x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n:ℝ) hs).bound hc,
    eventually_ge_atTop 1] with x h hx
  rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ x by linarith) _)] at h
  exact (le_abs_self _).trans h

theorem enough {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧
      x^(1/8:ℝ) * (C * x^(1/4:ℝ) * (Real.log x)^4) + 3*(Real.log x)^2 <
        Chebyshev.theta (Real.sqrt x) := by
  filter_upwards [logs 4 (show (0:ℝ) < 1/8 by norm_num)
      (show 0 < (1:ℝ)/(8*C) by positivity),
    logs 2 (show (0:ℝ) < 1/2 by norm_num) (show 0 < (1:ℝ)/24 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_sqrt_atTop.eventually theta_lower, eventually_gt_atTop 0]
    with x h4 h2 hl ht hx
  refine ⟨hl,lt_of_le_of_lt ?_ ht⟩
  rw [Real.sqrt_eq_rpow]
  have b : x^(1/8:ℝ) * (C * x^(1/4:ℝ) * (Real.log x)^4) ≤ x^(1/2:ℝ)/8 := by
    calc
      _ ≤ x^(1/8:ℝ) * (C * x^(1/4:ℝ) * (1/(8*C) * x^(1/8:ℝ))) := by gcongr
      _ = (x^(1/8:ℝ)*x^(1/4:ℝ)*x^(1/8:ℝ))/8 := by field_simp
      _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add hx]; norm_num
  linarith only [b,h2]

theorem removed {I : Finset ℕ} {m : ℕ → ℕ} {X : ℕ} (hX : 2 ≤ X)
    (hl : 1 ≤ Real.log X) (hc : (I.card:ℝ) ≤ Real.log X)
    (hm : ∀ i ∈ I, 0 < m i ∧ m i ≤ 2*X) :
    Real.log (↑(2 * ∏ i ∈ I, m i : ℕ) : ℝ) ≤ 3 * (Real.log X)^2 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ X by exact_mod_cast hX)
  have pos : ∀ i ∈ I, 0 < (m i:ℝ) := fun i hi => by exact_mod_cast (hm i hi).1
  push_cast
  rw [Real.log_mul (by norm_num) (prod_pos pos).ne', Real.log_prod (fun i h => (pos i h).ne')]
  have h : (∑ i ∈ I, Real.log (m i)) ≤ (I.card:ℝ) * (2 * Real.log X) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have b := Real.log_le_log (pos i hi) (show (m i:ℝ) ≤ 2*X by exact_mod_cast (hm i hi).2)
    rw [Real.log_mul (by norm_num) hx.ne'] at b
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Real.log X)]

end Sesame7.Typical
