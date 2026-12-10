import Mathlib

namespace CoprimeDeletion

lemma envelope (x p : ℝ) (hx : 0 < x) (hp : 0 < p) :
    x^p * Real.exp (-83*x) ≤ (p/(83*Real.exp 1))^p := by
  have hy : 0 < 83*x/p := by positivity
  have hl := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul (by norm_num) hx.ne'] at hl
  have hmul := mul_le_mul_of_nonneg_right hl hp.le
  have hc : 83*x/p*p = 83*x := div_mul_cancel₀ _ hp.ne'
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, Real.rpow_def_of_pos (by positivity),
    Real.exp_le_exp, Real.log_div hp.ne' (by positivity),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  nlinarith

lemma power_sqrt (n N j : ℕ) (hn : 0 < n) (hN : 0 < N) :
    let x := (n:ℝ)/(N:ℝ)
    let p := (j:ℝ)+1/2
    x^(j+1)/Real.sqrt n = x^p/Real.sqrt N := by
  intro x p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < x := div_pos hn' hN'
  have hs : Real.sqrt n = Real.sqrt x * Real.sqrt N := by
    rw [← Real.sqrt_mul hx.le, show x*(N:ℝ)=(n:ℝ) from div_mul_cancel₀ _ hN'.ne']
  have hpow : x^(j+1) = x^p * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show p+1/2=((j+1:ℕ):ℝ) by dsimp [p]; push_cast; ring, Real.rpow_natCast]
  rw [hs, hpow]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hN').ne']

lemma term (q N j n : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (η θ : ℝ) (hn : 0 < n) (hN : 0 < N) (hη : η ≤ 1/16) :
    let x := (n:ℝ)/(N:ℝ)
    let p := (j:ℝ)+1/2
    let rate := (84:ℂ)-2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I
    ‖χ (n:ZMod q) * (((ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
       (1-(n:ℝ)^(η-5/2))*x^(j+1):ℝ):ℂ) * Complex.exp (-rate*(x:ℂ))‖ ≤
       ((p/(83*Real.exp 1))^p/Real.sqrt N) *
       (ArithmeticFunction.vonMangoldt n * Real.exp (-x)) := by
  intro x p rate
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < x := div_pos hn' hN'
  have hp : 0 < p := by dsimp [p]; positivity
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hnp : (n:ℝ)^(η-5/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn) (by linarith)
  have h1 : 0 ≤ 1-(n:ℝ)^(η-5/2) := by linarith
  have h2 : 1-(n:ℝ)^(η-5/2) ≤ 1 := by linarith [Real.rpow_nonneg hn'.le (η-5/2)]
  have hrate : (-rate*(x:ℂ)).re = -84*x := by simp [rate, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp, hrate]
  have hsplit : Real.exp (-84*x) = Real.exp (-83*x)*Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc
    _ ≤ 1 * ((ArithmeticFunction.vonMangoldt n / Real.sqrt n) * 1 * x^(j+1)) *
          (Real.exp (-83*x)*Real.exp (-x)) := by
        gcongr
        exact χ.norm_le_one _
    _ = (ArithmeticFunction.vonMangoldt n * Real.exp (-x) / Real.sqrt N) *
          (x^p * Real.exp (-83*x)) := by
        have h := power_sqrt n N j hn hN
        change x^(j+1)/Real.sqrt n = x^p/Real.sqrt N at h
        linear_combination (norm := ring) (ArithmeticFunction.vonMangoldt n * Real.exp (-83*x)*Real.exp (-x)) * h
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (envelope x p hx hp)
          (show 0 ≤ ArithmeticFunction.vonMangoldt n * Real.exp (-x) / Real.sqrt N by positivity)
        convert h using 1 <;> ring

end CoprimeDeletion
