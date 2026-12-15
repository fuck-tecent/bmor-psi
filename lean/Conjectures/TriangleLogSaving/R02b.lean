import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real

namespace TransitionCos

private theorem numerical : exp 0.598 ≤ 1.8185 ∧ exp (-0.598) ≤ 0.55 := by
  have h := Real.exp_bound (x := 0.598) (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at h
  constructor
  · linarith
  · rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith

private theorem quartic (h : ℝ) (hl : -0.196 ≤ h) (hu : h ≤ 0.804) :
    let t := 3.14159 * (h + 0.196) / 4
    1 - 2*t^2 + (2/3)*t^4 ≤ 0.95301*(1-h/2-h^2/2) := by
  intro t
  have a : h^3 ≤ h^2 := by nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 1-h by linarith)]
  have b : h^4 ≤ h^2 := by
    have : h^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr this)]
  unfold t
  linarith only [a,b,sq_nonneg (h-0.0011),sq_nonneg h]

private theorem cosine (u : ℝ) (hu : 1 ≤ u) (hv : u ≤ 2) :
    let h := u - 1.196
    cos (π*(u-1)/2) ≤ 0.95301*(1-h/2-h^2/2) := by
  intro h
  let t := 3.14159 * (u-1) / 4
  let x := π*(u-1)/4
  have ht : 0 ≤ t := by unfold t; linarith
  have ht1 : t ≤ 1 := by unfold t; linarith
  have htx : t ≤ x := by unfold x t; nlinarith [Real.pi_gt_d6]
  have hx : x ≤ π/2 := by unfold x; nlinarith [Real.pi_pos]
  have hs := (Real.sin_ge_sub_cube ht).trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx htx)
  have hp : 0 ≤ t-t^3/6 := by
    have : t^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this ht]
  have hq := pow_le_pow_left₀ hp hs 2
  have hw := quartic h (by unfold h; linarith) (by unfold h; linarith)
  dsimp only at hw
  rw [show h + 0.196 = u - 1 by unfold h; ring] at hw
  rw [show π*(u-1)/2 = 2*x by unfold x; ring, Real.cos_two_mul]
  change 1 - 2*t^2 + (2/3)*t^4 ≤ _ at hw
  linarith only [Real.sin_sq_add_cos_sq x, hq,hw,sq_nonneg (t^3)]

private theorem weighted (s d a b c : ℝ) (ha : exp s ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hle : c ≤ b * (1-d)) :
    exp ((4:ℕ) * (s+d)) * c^4 ≤ (a*b)^4 := by
  rw [exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le hc)
  calc
    _ ≤ exp (s+d) * (b * exp (-d)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-d)]) hb)
    _ = exp s * b := by
      rw [← mul_assoc, mul_right_comm, ← exp_add, add_neg_cancel_right]
    _ ≤ a*b := mul_le_mul_of_nonneg_right ha hb

private theorem finish (h : ℝ) (hl : -0.196 ≤ h) (hu : h ≤ 0.804) :
    (1.8185*(0.95301*(1-0.45*h^2)))^4 + (0.55*(0.95301*(1-h)))^4 ≤ 91/10 := by
  have h2 : h^2 ≤ 0.65 := by nlinarith
  have a : (1-0.45*h^2)^4 ≤ 1-h^2 := by
    have h4 : h^4 ≤ 0.65*h^2 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg h)]
    have h8 : h^8 ≤ 0.65*h^6 := by nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ h^6)]
    linarith only [h4,h8,sq_nonneg h,show 0 ≤ h^6 by positivity]
  have b : (1-h)^4 ≤ 1-4*h+8*h^2 := by
    nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 2+4*h-h^2 by linarith)]
  rw [← mul_assoc, ← mul_assoc 0.55, mul_pow, mul_pow (0.55*0.95301)]
  linarith only [a,b,sq_nonneg (h+0.018),sq_nonneg h]

end TransitionCos

open TransitionCos
theorem Conjectures.TriangleLogSaving.R02b : (∀ u : ℝ, 1 ≤ u → u ≤ 2 → 2 * Real.cosh (2*u) * (Real.cos (Real.pi*(u-1)/2))^4 ≤ 91/10) := by
  intro u hu hv
  let h := u-1.196
  have hl : -0.196 ≤ h := by unfold h; linarith
  have hr : h ≤ 0.804 := by unfold h; linarith
  have hc : 0 ≤ cos (π*(u-1)/2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [pi_pos]
  have hw := cosine u hu hv
  change cos _ ≤ 0.95301*(1-h/2-h^2/2) at hw
  have h2 : h^2 ≤ 0.65 := by nlinarith
  have p := weighted 0.598 (h/2) _ (0.95301*(1-0.45*h^2)) _ numerical.1
    (by linarith) hc (by nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ h+0.196 by linarith)])
  have q := weighted (-0.598) (-h/2) _ (0.95301*(1-h)) _ numerical.2
    (by linarith) hc (by linarith)
  rw [show (↑(4:ℕ):ℝ)*(0.598 + h/2) = 2*u by unfold h; norm_num; ring] at p
  rw [show (↑(4:ℕ):ℝ)*(-0.598 + -h/2) = -(2*u) by unfold h; norm_num; ring] at q
  rw [Real.cosh_eq]
  linarith only [p,q,finish h hl hr]
