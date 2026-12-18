import Mathlib

/-! Normalization, a rational supporting line for the maximum, the
critical-line majorant for the uncut transform, and the base change. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Real

def W (x : ℝ) := (33/25 : ℝ) * x^(1/5 : ℝ) * (1-x^12)

theorem W_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ W x :=
  mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg hx.1 _))
    (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))

private theorem tangent {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (33/25 : ℝ) * (y-y^61) ≤ 61/50 := by
  have h := one_add_mul_le_pow (a := y*(1000/933)-1) (by linarith) 61
  rw [show 1 + (y*(1000/933)-1) = y*(1000/933) by ring, mul_pow] at h
  norm_num at h
  linarith

theorem W_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : W x ≤ 61/50 := by
  let y := x^(1/5 : ℝ)
  have hy : y^5 = x := by
    dsimp [y]
    rw [← rpow_mul_natCast hx.1]
    norm_num
  have h := tangent (rpow_nonneg hx.1 (1/5 : ℝ)) (rpow_le_one hx.1 hx.2 (by norm_num))
  change 33/25 * y * (1-x^12) ≤ _
  rw [← hy]
  convert h using 1
  dsimp only [y]
  ring

theorem W_sub (x : ℝ) (hx : 0 ≤ x) :
    W x = (33/25 : ℝ) * (x^(1/5 : ℝ) - x^(61/5 : ℝ)) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    norm_num [W, Real.zero_rpow]
  rw [show (61/5 : ℝ) = 1/5 + (12:ℕ) by norm_num, Real.rpow_add h, Real.rpow_natCast]
  unfold W
  ring

theorem W_integral : (∫ x in (0:ℝ)..1, W x) = 1 := by
  have hv (r : ℝ) (hr : 0 < r) : IntervalIntegrable (fun x : ℝ => x^r)
      MeasureTheory.volume 0 1 := (Real.continuous_rpow_const hr.le).intervalIntegrable _ _
  calc
    _ = ∫ x in (0:ℝ)..1, (33/25 : ℝ) * (x^(1/5 : ℝ) - x^(61/5 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      exact W_sub x hx.1
    _ = 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hv _ (by norm_num)) (hv _ (by norm_num)),
        integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow]

/-- The difference of the two elementary Mellin fractions. -/
def mellin (s : ℂ) := (396/25 : ℂ) / ((s+1/5)*(s+61/5))

theorem mellin_sub {s : ℂ} (ha : s+1/5 ≠ 0) (hb : s+61/5 ≠ 0) :
    (33/25 : ℂ) * ((s+1/5)⁻¹ - (s+61/5)⁻¹) = mellin s := by
  unfold mellin
  rw [inv_sub_inv ha hb, ← mul_div_assoc]
  congr 1
  ring

theorem critical_denominator {s : ℂ} (hs : s.re = 1/2) :
    35/4 + s.im^2 ≤ ‖(s+1/5)*(s+61/5)‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply, hs]
  nlinarith [sq_nonneg s.im]

theorem mellin_critical {s : ℂ} (hs : s.re = 1/2) :
    ‖mellin s‖ ≤ (396/25 : ℝ) / (35/4 + s.im^2) := by
  unfold mellin
  rw [norm_div]
  have hn : ‖(396 / 25 : ℂ)‖ = (396 / 25 : ℝ) := by norm_num [norm_div]
  rw [hn]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (critical_denominator hs)

theorem log_cut {n : ℕ} (hn : 442414 < n) : 13 ≤ Real.log (n : ℝ) := by
  have h : (442415 : ℝ) ≤ n := by exact_mod_cast hn
  apply (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr
  rw [show (13:ℝ) = (13:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 13).trans
    (le_trans (by norm_num) h)

/-- Smooth real majorant for the stepwise target coming from the floor log. -/
def required (L : ℝ) := 2 * (Real.log 2 / (1-Real.log 2/L))^2

theorem log_floor_ratio {n : ℕ} (hn : 10000 ≤ n) :
    Real.log (n : ℝ) < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
  have h := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n
  have hr : (n:ℝ) < (2:ℝ)^((Nat.log 2 n).succ) := by exact_mod_cast h
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  simpa only [Real.log_pow, Nat.cast_succ] using Real.log_lt_log h0 hr

theorem convert_mass {n m : ℕ} (hn : 10000 ≤ n) (hL : 13 ≤ Real.log (n : ℝ))
    (h : (n:ℝ) * required (Real.log (n:ℝ)) ≤ m * Real.log (n:ℝ)^2) :
    2*n ≤ m * (Nat.log 2 n)^2 := by
  let L := Real.log (n:ℝ)
  let a := Real.log 2
  let k : ℝ := Nat.log 2 n
  have hL0 : 0 < L := by dsimp [L]; linarith
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : a < 1 := by dsimp [a]; linarith [Real.log_two_lt_d9]
  have hd : 0 < 1 - a/L := sub_pos.mpr ((div_lt_one hL0).mpr (by change 13 ≤ L at hL; linarith))
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hx : L ≤ k*(a/(1-a/L)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_sub, mul_one, mul_div_cancel₀ _ hL0.ne']
    have hy : L < (k+1)*a := log_floor_ratio hn
    linarith
  have hj : (n:ℝ) * (2*(a/(1-a/L))^2) ≤ m * L^2 := h
  have hr : 2*(n:ℝ) * L^2 ≤ (m:ℝ)*k^2*L^2 := by
    calc
      _ ≤ 2*(n:ℝ)*(k*(a/(1-a/L)))^2 := by gcongr
      _ = (n:ℝ)*(2*(a/(1-a/L))^2)*k^2 := by ring
      _ ≤ m*L^2*k^2 := mul_le_mul_of_nonneg_right hj (sq_nonneg k)
      _ = _ := by ring
  have hh := le_of_mul_le_mul_right hr (pow_pos hL0 2)
  dsimp only [k] at hh
  exact_mod_cast hh

end Conjectures.Goldbach.GmxRoughFifthMass
