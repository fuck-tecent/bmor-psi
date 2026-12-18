import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Mass

open Finset MeasureTheory Shift18MV74 Complex
open scoped ComplexConjugate
noncomputable section
namespace Shift18.High

def valid (K : ℕ) (c : ℕ → ℂ) : Prop := ∀ n ∈ Icc 1 K, ‖c n‖ ≤ 1

def P (K : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  dirichletPoly c K ((1/2 : ℂ) + (x:ℂ)*I)

def step (K : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  c n * I * ((1-2*Real.log n / Real.log K:ℝ):ℂ)

theorem valid.step' {K : ℕ} {c : ℕ → ℂ} (hc : valid K c) (hK : 100 ≤ K) :
    valid K (step K c) := by
  intro n hn
  have hL := mass_log hK
  have hLp : 0 < Real.log K := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hnK : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
  have ha := Real.log_le_log (by linarith : 0 < (n:ℝ)) hnK
  have hb := Real.log_nonneg hn1
  rw [step, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hc n hn)
  have hq : 2*Real.log n / Real.log K ≤ 2 := (div_le_iff₀ hLp).mpr (by linarith)
  have h0 : 0 ≤ 2*Real.log n / Real.log K := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem P_deriv {K : ℕ} (hK : 100 ≤ K) (c : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (P K c)
      (((Real.log K / 2 : ℝ):ℂ) * (P K (step K c) x - I * P K c x)) x := by
  have hL : (Real.log K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (show 0 < Real.log K by linarith [mass_log hK]).ne'
  unfold P dirichletPoly
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  apply HasDerivAt.fun_sum
  intro n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hn']
  have hx := (((hasDerivAt_id' x).ofReal_comp.mul_const I).const_add (1/2:ℂ)).neg
  convert ((hx.const_mul (Complex.log (n:ℂ))).cexp.const_mul (c n)) using 1
  simp only [Pi.neg_apply, Complex.ofReal_one, one_mul, step, ofReal_sub, ofReal_mul,
    ofReal_div, ofReal_ofNat]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  field_simp
  ring

theorem P_cont {K : ℕ} (hK : 100 ≤ K) (c : ℕ → ℂ) : Continuous (P K c) :=
  continuous_iff_continuousAt.mpr fun x => (P_deriv hK c x).continuousAt

def pair (K : ℕ) (c d : ℕ → ℂ) (x : ℝ) : ℂ := P K c x * conj (P K d x)

theorem pair_cont {K : ℕ} (hK : 100 ≤ K) (c d : ℕ → ℂ) :
    Continuous (pair K c d) := by
  have h := P_cont hK
  unfold pair
  fun_prop

theorem pair_deriv {K : ℕ} (hK : 100 ≤ K) (c d : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (pair K c d)
      (((Real.log K / 2:ℝ):ℂ)*(pair K (step K c) d x + pair K c (step K d) x)) x := by
  convert (P_deriv hK c x).mul (P_deriv hK d x).star using 1
  · rfl
  simp only [pair, Complex.star_def,
    map_sub, map_mul, conj_I, conj_ofReal]
  ring

theorem pair_mean {K : ℕ} (hK : 100 ≤ K) {c d : ℕ → ℂ} (hc : valid K c)
    (hd : valid K d) (u t : ℝ) :
    ∫ x in u..(u + K), ‖pair K c d (t+x)‖ ≤ massConst * K * Real.log K := by
  have H (w : ℕ → ℂ) (hw : valid K w) :
      ∫ x in u..(u+K), ‖P K w (t+x)‖^2 ≤ massConst * K * Real.log K := by
    have he := weighted_mass hK (u+t) 0 (by simp; positivity) w hw
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show u+t ≤ u+t+K by simp)] at he
    simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at he
    simp_rw [add_comm t]
    rw [intervalIntegral.integral_comp_add_right (fun x => ‖P K w x‖^2) t,
      show u + (K:ℝ) + t = u+t+K by ring]
    exact he
  have hint (w : ℕ → ℂ) : IntervalIntegrable (fun x => ‖P K w (t+x)‖^2)
      volume u (u+K) := ((P_cont hK w).comp (continuous_const.add continuous_id)).norm.pow 2
        |>.intervalIntegrable _ _
  have hu : u ≤ u + K := by simp
  have hcl : Continuous (fun x => ‖pair K c d (t+x)‖) := ((pair_cont hK c d).comp (continuous_const.add continuous_id)).norm
  have h1 : (∫ x in u..(u+K), ‖pair K c d (t+x)‖) ≤
      ∫ x in u..(u+K), (1/2:ℝ) * (‖P K c (t+x)‖^2 + ‖P K d (t+x)‖^2) := by
    apply intervalIntegral.integral_mono_on hu (hcl.intervalIntegrable _ _)
      (((hint c).add (hint d)).const_mul _)
    intro x _
    rw [pair, norm_mul, norm_conj]
    nlinarith [sq_nonneg (‖P K c (t+x)‖ - ‖P K d (t+x)‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint c) (hint d)] at h1
  linarith [H c hc, H d hd]

end Shift18.High
