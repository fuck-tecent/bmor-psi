import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Complex
private lemma expand102 (w z : ℝ → ℂ) (A B : ℝ)
    (hw : Continuous w) (hz : Continuous z)
    (ha : ∀ t, ‖w t‖ ≤ A) (hb : ∀ t, ‖z t‖ = B) :
    (∫ t in (0:ℝ)..2*Real.pi, w t * exp (z t)) =
      ∑' k : ℕ, ∫ t in (0:ℝ)..2*Real.pi, w t * (z t ^ k / k.factorial) := by
  symm
  apply HasSum.tsum_eq
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => A * (B ^ k / k.factorial)) (fun k => Continuous.aestronglyMeasurable (by fun_prop))
    (fun k => Filter.Eventually.of_forall fun t _ => ?_)
    (Filter.Eventually.of_forall fun t _ => ?_) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ => ?_)
  · rw [norm_mul, norm_div, norm_pow, hb, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (ha t) (by rw [← hb t]; positivity)
  · exact (NormedSpace.expSeries_div_hasSum_exp B).summable.mul_left A
  · rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z t)).mul_left (w t)

private lemma mode102 (a : ℝ) (n : ℤ) (hn : n ≠ 0) :
    (∫ t in (0:ℝ)..2*Real.pi, exp ((n:ℂ) * (((a-t:ℝ):ℂ)*I))) = 0 := by
  have hc : -(n:ℂ)*I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) I_ne_zero
  have e (t : ℝ) : exp ((n:ℂ) * (((a-t:ℝ):ℂ)*I)) =
      exp ((n:ℂ)*(a*I)) * exp ((-(n:ℂ)*I)*t) := by
    rw [← exp_add, ofReal_sub]
    congr 1
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  have h : -(n:ℂ)*I*((↑(2*Real.pi : ℝ)):ℂ) = ((-n:ℤ):ℂ)*(2*Real.pi*I) := by
    push_cast
    ring
  rw [h, exp_int_mul_two_pi_mul_I]
  simp

private def ph102 (a t : ℝ) : ℂ := ((a-t:ℝ):ℂ)*I

private lemma term102 (a u : ℝ) (k l : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi,
      (exp (ph102 a t)^2 * (((u:ℂ)*exp (ph102 a t))^k / k.factorial)) *
        ((-(u:ℂ)*exp (-ph102 a t))^l / l.factorial)) =
    ((u:ℂ)^k / k.factorial * ((-(u:ℂ))^l / l.factorial)) *
      ∫ t in (0:ℝ)..2*Real.pi, exp ((((k:ℤ)+2-l:ℤ):ℂ)*ph102 a t) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul]
  push_cast
  rw [show ((k:ℂ)+2-l)*ph102 a t =
      2*ph102 a t + k*ph102 a t + l*(-ph102 a t) by ring, exp_add, exp_add]
  ring

private lemma phase102 (x y ε t : ℝ) :
    let a := (x+y)/2
    let u := ε * Real.cos ((x-y)/2)
    exp (I * ((x+y+ε*(Real.sin (x-t)+Real.sin (y-t))-2*t:ℝ):ℂ)) =
      (exp (ph102 a t)^2 * exp (-(u:ℂ)*exp (-ph102 a t))) *
         exp ((u:ℂ)*exp (ph102 a t)) := by
  dsimp only [ph102]
  rw [Real.sin_add_sin, show (x-t+(y-t))/2 = (x+y)/2-t by ring,
      show (x-t-(y-t))/2 = (x-y)/2 by ring,
      ← exp_nat_mul, ← exp_add, ← exp_add]
  push_cast
  rw [Complex.sin, neg_mul]
  congr 1
  ring_nf
  simp [I_sq]
  ring

private lemma coeff102 (a u : ℝ) (k : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ t in (0:ℝ)..2*Real.pi,
        (exp (ph102 a t)^2 * exp (-(u:ℂ)*exp (-ph102 a t))) *
          (((u:ℂ)*exp (ph102 a t))^k / k.factorial)) =
    ((((-1 : ℝ)^k * u^(2*k+2) / ((k.factorial * (k+2).factorial : ℕ):ℝ)):ℝ):ℂ) := by
  simp_rw [mul_right_comm (exp (ph102 a _) ^ 2) (exp _)]
  rw [expand102 _ _ (‖u‖^k / k.factorial) ‖u‖
    (by unfold ph102; fun_prop) (by unfold ph102; fun_prop)
    (by intro t; simp [ph102, norm_exp])
    (by intro t; simp [ph102, exp_neg, norm_exp])]
  simp_rw [term102]
  rw [tsum_eq_single (k+2)]
  · push_cast
    simp only [sub_self, zero_mul, exp_zero, intervalIntegral.integral_const,
      sub_zero, real_smul, mul_one, ofReal_mul, ofReal_ofNat]
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show -(u:ℂ) = (-1:ℂ)*u by ring, mul_pow, pow_add (-1:ℂ),
      show 2*k+2 = k+(k+2) by omega, pow_add (u:ℂ) k (k+2)]
    field_simp
  · intro l hl
    have h : (k:ℤ)+2-l ≠ 0 := by omega
    unfold ph102
    rw [mode102 a _ h, mul_zero]

theorem Conjectures.TriangleLogSaving.R102 :
∀ (x y ε : ℝ),
  let u : ℝ := ε * Real.cos ((x - y) / 2)
  let J2 : ℝ := ∑' k : ℕ, ((-1 : ℝ) ^ k) * (u ^ (2 * k + 2)) / (((Nat.factorial k * Nat.factorial (k + 2)) : ℕ) : ℝ)
  (1 / (2 * (Real.pi : ℂ))) *
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x + y + ε * (Real.sin (x - φ) + Real.sin (y - φ)) - 2 * φ : ℝ) : ℂ)))
    = ((J2 : ℝ) : ℂ) := by
  intro x y ε
  let a := (x+y)/2
  let u := ε * Real.cos ((x-y)/2)
  dsimp only
  simp_rw [phase102, ofReal_tsum]
  rw [expand102 _ _ (Real.exp ‖u‖) ‖u‖
    (by unfold ph102; fun_prop) (by unfold ph102; fun_prop) _
    (by intro t; change ‖(u:ℂ)*exp (ph102 a t)‖ = ‖u‖; rw [norm_mul, norm_real, show ‖exp (ph102 a t)‖ = 1 from norm_exp_ofReal_mul_I _, mul_one])]
  · rw [← tsum_mul_left]
    exact tsum_congr fun k => coeff102 a u k
  · intro t
    change ‖exp (ph102 a t)^2 * exp (-(u:ℂ)*exp (-ph102 a t))‖ ≤ _
    have h : ‖exp (ph102 a t)‖ = 1 := norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_pow, h, one_pow, one_mul, norm_exp, Real.exp_le_exp]
    apply le_trans (re_le_norm _)
    simp [exp_neg, h]

