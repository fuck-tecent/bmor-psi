import Mathlib

open Complex Filter MeasureTheory Set
open scoped Topology Interval FourierTransform

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Explicit triangle kernel, nonnegative even weights `g_±`, and gap separation -/

/-- Even continuous triangle function supported on `[-1/40, 1/40]`, strictly positive on `(-1/40, 1/40)`. -/
def bFun (v : ℝ) : ℝ :=
  max 0 (1 - 40 * |v|)

/-- Self-convolution `K = b * b`, supported on `[-1/20, 1/20]`, strictly positive on `(-1/20, 1/20)`. -/
def KFun (v : ℝ) : ℝ :=
  ∫ u : ℝ, bFun u * bFun (v - u)

/-- Inverse Fourier transform of `bFun`, given explicitly by `20(1 - cos(πt/20)) / (π²t²)` for `t ≠ 0`. -/
def kFun (t : ℝ) : ℝ :=
  if t = 0 then (1 : ℝ) / 40
  else 20 * (1 - Real.cos (Real.pi * t / 20)) / (Real.pi ^ 2 * t ^ 2)

/-- Explicit derivative of `kFun` on `ℝ`. -/
def kFunDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0
  else Real.sin (Real.pi * t / 20) / (Real.pi * t ^ 2) -
       40 * (1 - Real.cos (Real.pi * t / 20)) / (Real.pi ^ 2 * t ^ 3)

/-- Odd weight `ℓ(t) = sin(πt/5) k(t)`. -/
def ellFun (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t / 5) * kFun t

/-- Derivative of `ellFun`. -/
def ellFunDeriv (t : ℝ) : ℝ :=
  (Real.pi / 5) * Real.cos (Real.pi * t / 5) * kFun t +
    Real.sin (Real.pi * t / 5) * kFunDeriv t

/-- Fourier transform `H = 𝓕(ℓ²)` supported in `[-1/4, 1/4]`. -/
def HFun (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * KFun v - (1 / 4 : ℝ) * KFun (v - 1 / 5) - (1 / 4 : ℝ) * KFun (v + 1 / 5)

/-- Sign-indexed nonnegative time weight `g_±(t) = ℓ(t)² (1 + sgn * cos(2πht))`. -/
def gFun (h : ℕ) (sgn : ℝ) (t : ℝ) : ℝ :=
  (ellFun t) ^ 2 * (1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t))

/-- Derivative of `gFun`. -/
def gFunDeriv (h : ℕ) (sgn : ℝ) (t : ℝ) : ℝ :=
  2 * ellFun t * ellFunDeriv t * (1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)) -
    (ellFun t) ^ 2 * (sgn * (2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t))

/-- Fourier transform `φ_± = 𝓕(g_±)`. -/
def phiFun (h : ℕ) (sgn : ℝ) (v : ℝ) : ℝ :=
  HFun v + (sgn / 2) * HFun (v - (h : ℝ)) + (sgn / 2) * HFun (v + (h : ℝ))

/-- Positive side-weight `a(u) = H(h/u - h) / 2`. -/
def aWeight (h : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * HFun ((h : ℝ) / u - (h : ℝ))

/-- Upper endpoint `κ_h = 1 + 1/(25h)`. -/
def kappaH (h : ℕ) : ℝ :=
  1 + 1 / (25 * (h : ℝ))

/-! #### Basic properties of `bFun` -/

lemma bFun_nonneg (v : ℝ) : 0 ≤ bFun v := le_max_left _ _

lemma bFun_le_one (v : ℝ) : bFun v ≤ 1 := by
  unfold bFun
  exact max_le (by norm_num) (by linarith [abs_nonneg v])

lemma bFun_even (v : ℝ) : bFun (-v) = bFun v := by
  simp [bFun]

lemma bFun_eq_zero_of_abs_ge {v : ℝ} (hv : (1 : ℝ) / 40 ≤ |v|) : bFun v = 0 := by
  unfold bFun
  exact max_eq_left (by linarith)

lemma bFun_pos_of_abs_lt {v : ℝ} (hv : |v| < (1 : ℝ) / 40) : 0 < bFun v := by
  unfold bFun
  exact lt_max_of_lt_right (by linarith)

lemma continuous_bFun : Continuous bFun := by
  unfold bFun
  fun_prop

lemma bFun_lipschitz (x y : ℝ) : |bFun x - bFun y| ≤ 40 * |x - y| := by
  unfold bFun
  have h1 : |max (0 : ℝ) (1 - 40 * |x|) - max 0 (1 - 40 * |y|)| ≤ |(1 - 40 * |x|) - (1 - 40 * |y|)| := by
    rcases le_total (0 : ℝ) (1 - 40 * |x|) with hx | hx <;>
    rcases le_total (0 : ℝ) (1 - 40 * |y|) with hy | hy
    · simp only [max_eq_right hx, max_eq_right hy]; exact le_rfl
    · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      exact (by linarith : 1 - 40 * |x| ≤ (1 - 40 * |x|) - (1 - 40 * |y|)).trans (le_abs_self _)
    · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      exact (by linarith : 1 - 40 * |y| ≤ -((1 - 40 * |x|) - (1 - 40 * |y|))).trans (neg_le_abs _)
    · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have h2 : |(1 - 40 * |x|) - (1 - 40 * |y|)| = 40 * abs (|y| - |x|) := by
    have : (1 - 40 * |x|) - (1 - 40 * |y|) = 40 * (|y| - |x|) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  have h3 : abs (|y| - |x|) ≤ |x - y| := by
    rw [abs_sub_comm x y]
    exact abs_abs_sub_abs_le_abs_sub y x
  linarith

lemma hasCompactSupport_bFun : HasCompactSupport bFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 40 : ℝ)) (b := 1 / 40)) ?_
  intro v hv
  by_contra hnot
  have habs : (1 : ℝ) / 40 ≤ |v| := by
    rw [Set.mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hv (bFun_eq_zero_of_abs_ge habs)

lemma integrable_bFun : Integrable bFun :=
  continuous_bFun.integrable_of_hasCompactSupport hasCompactSupport_bFun

lemma bFun_eq_zero_notMem_Ioc {v : ℝ} (hv : v ∉ Set.Ioc (-(1 / 40 : ℝ)) (1 / 40)) : bFun v = 0 := by
  apply bFun_eq_zero_of_abs_ge
  rw [Set.mem_Ioc, not_and_or] at hv
  rcases hv with h1 | h2
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma integral_bFun : ∫ v : ℝ, bFun v = 1 / 40 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => bFun_eq_zero_notMem_Ioc hv)]
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 40 : ℝ) ≤ 1 / 40)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_bFun.intervalIntegrable _ _) (continuous_bFun.intervalIntegrable _ _)]
  have hL : ∫ v in (-(1 / 40 : ℝ))..0, bFun v = 1 / 80 := by
    have hcongr : Set.EqOn bFun (fun v => 1 + 40 * v) (Set.uIcc (-(1 / 40 : ℝ)) 0) := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num)] at hv
      unfold bFun
      rw [abs_of_nonpos hv.2, max_eq_right (by linarith [hv.1, hv.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ v ∈ Set.uIcc (-(1 / 40 : ℝ)) 0,
        HasDerivAt (fun x : ℝ => x + 20 * x ^ 2) (1 + 40 * v) v := by
      intro v _
      exact ((hasDerivAt_id v).add ((hasDerivAt_pow 2 v).const_mul (20 : ℝ))).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => 1 + 40 * x).intervalIntegrable _ _)]
    norm_num
  have hR : ∫ v in (0 : ℝ)..(1 / 40), bFun v = 1 / 80 := by
    have hcongr : Set.EqOn bFun (fun v => 1 - 40 * v) (Set.uIcc 0 (1 / 40 : ℝ)) := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num)] at hv
      unfold bFun
      rw [abs_of_nonneg hv.1, max_eq_right (by linarith [hv.1, hv.2])]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) (1 / 40),
        HasDerivAt (fun x : ℝ => x - 20 * x ^ 2) (1 - 40 * v) v := by
      intro v _
      exact ((hasDerivAt_id v).sub ((hasDerivAt_pow 2 v).const_mul (20 : ℝ))).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => 1 - 40 * x).intervalIntegrable _ _)]
    norm_num
  linarith

/-! #### Explicit Fourier transform of `bFun` and properties of `kFun` -/

lemma fourierInv_bFun_eq (t : ℝ) :
    ∫ v : ℝ, (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I) = (kFun t : ℂ) := by
  have hsupp : ∀ v ∉ Set.Ioc (-(1 / 40 : ℝ)) (1 / 40),
      (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I) = 0 := by
    intro v hv; simp [bFun_eq_zero_notMem_Ioc hv]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 40 : ℝ) ≤ 1 / 40)]
  by_cases ht : t = 0
  · subst ht
    simp only [kFun, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 40 : ℝ) ≤ 1 / 40),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => bFun_eq_zero_notMem_Ioc hv),
      integral_bFun]
  · have hcont_int : Continuous (fun v : ℝ => (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I)) :=
      (Complex.continuous_ofReal.comp continuous_bFun).mul
        (Complex.continuous_exp.comp
          ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul continuous_const)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont_int.intervalIntegrable _ _) (hcont_int.intervalIntegrable _ _)]
    set ω : ℂ := 2 * (Real.pi : ℂ) * (t : ℂ) * I
    have hω : ω ≠ 0 := by simp [ω, Real.pi_ne_zero, ht, I_ne_zero]
    have hL : ∫ v in (-(1 / 40 : ℝ))..0, (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I) =
        (1 / ω) - (40 / ω ^ 2) + (40 / ω ^ 2) * Complex.exp (-ω / 40) := by
      have hcongr : Set.EqOn (fun v : ℝ => (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I))
          (fun v : ℝ => ((1 + 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) (Set.uIcc (-(1 / 40 : ℝ)) 0) := by
        intro v hv
        rw [Set.uIcc_of_le (by norm_num)] at hv
        dsimp only
        unfold bFun
        rw [abs_of_nonpos hv.2, max_eq_right (by linarith [hv.1, hv.2])]
        have h1 : (1 - 40 * -v : ℝ) = 1 + 40 * v := by ring
        have h2 : (2 : ℂ) * Real.pi * v * t * I = ω * v := by simp only [ω]; ring
        rw [h1, h2]
      rw [intervalIntegral.integral_congr hcongr]
      let F (v : ℝ) : ℂ := (((1 + 40 * v : ℝ) : ℂ) / ω - 40 / ω ^ 2) * Complex.exp (ω * v)
      have hF : ∀ v ∈ Set.uIcc (-(1 / 40 : ℝ)) 0,
          HasDerivAt F (((1 + 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) v := by
        intro v _
        have h1 : HasDerivAt (fun x : ℝ => (((1 + 40 * x : ℝ) : ℂ) / ω - 40 / ω ^ 2)) ((40 : ℂ) / ω) v := by
          have ha : HasDerivAt (fun x : ℝ => (1 : ℂ) + 40 * (x : ℂ)) 40 v := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (40 : ℂ)).const_add (1 : ℂ)
          have hb : (fun x : ℝ => ((1 + 40 * x : ℝ) : ℂ) / ω - 40 / ω ^ 2) =
              (fun x : ℝ => ((1 : ℂ) + 40 * (x : ℂ)) / ω - 40 / ω ^ 2) := by ext x; push_cast; rfl
          rw [hb]
          exact (ha.div_const ω).sub_const _
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ))) (Complex.exp (ω * (v : ℂ)) * ω) v := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul ω).cexp
          simpa [mul_comm] using this
        exact (h1.mul h2).congr_deriv (by field_simp [hω]; push_cast; ring)
      have hcL : Continuous (fun v : ℝ => ((1 + 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) :=
        (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcL.intervalIntegrable _ _)]
      simp only [F, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one]
      push_cast
      rw [show (1 : ℂ) + 40 * (-(1 / 40 : ℂ)) = 0 by ring, show ω * (-(1 / 40 : ℂ)) = -ω / 40 by ring]
      ring
    have hR : ∫ v in (0 : ℝ)..(1 / 40), (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I) =
        -(1 / ω) - (40 / ω ^ 2) + (40 / ω ^ 2) * Complex.exp (ω / 40) := by
      have hcongr : Set.EqOn (fun v : ℝ => (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I))
          (fun v : ℝ => ((1 - 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) (Set.uIcc (0 : ℝ) (1 / 40)) := by
        intro v hv
        rw [Set.uIcc_of_le (by norm_num)] at hv
        dsimp only
        unfold bFun
        rw [abs_of_nonneg hv.1, max_eq_right (by linarith [hv.1, hv.2])]
        have h2 : (2 : ℂ) * Real.pi * v * t * I = ω * v := by simp only [ω]; ring
        rw [h2]
      rw [intervalIntegral.integral_congr hcongr]
      let F (v : ℝ) : ℂ := (((1 - 40 * v : ℝ) : ℂ) / ω + 40 / ω ^ 2) * Complex.exp (ω * v)
      have hF : ∀ v ∈ Set.uIcc (0 : ℝ) (1 / 40),
          HasDerivAt F (((1 - 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) v := by
        intro v _
        have h1 : HasDerivAt (fun x : ℝ => (((1 - 40 * x : ℝ) : ℂ) / ω + 40 / ω ^ 2)) (-(40 : ℂ) / ω) v := by
          have ha : HasDerivAt (fun x : ℝ => (1 : ℂ) - 40 * (x : ℂ)) (-40) v := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (40 : ℂ)).const_sub (1 : ℂ)
          have hb : (fun x : ℝ => ((1 - 40 * x : ℝ) : ℂ) / ω + 40 / ω ^ 2) =
              (fun x : ℝ => ((1 : ℂ) - 40 * (x : ℂ)) / ω + 40 / ω ^ 2) := by ext x; push_cast; rfl
          rw [hb]
          exact ((ha.div_const ω).add_const (40 / ω ^ 2)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ))) (Complex.exp (ω * (v : ℂ)) * ω) v := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul ω).cexp
          simpa [mul_comm] using this
        exact (h1.mul h2).congr_deriv (by field_simp [hω]; push_cast; ring)
      have hcR : Continuous (fun v : ℝ => ((1 - 40 * v : ℝ) : ℂ) * Complex.exp (ω * v)) :=
        (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcR.intervalIntegrable _ _)]
      simp only [F, Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one]
      push_cast
      rw [show (1 : ℂ) - 40 * ((1 : ℂ) / 40) = 0 by ring, show ω * ((1 : ℂ) / 40) = ω / 40 by ring]
      ring
    rw [hL, hR]
    simp only [kFun, ht, ↓reduceIte]
    have hcos : Complex.exp (ω / 40) + Complex.exp (-ω / 40) = 2 * (Real.cos (Real.pi * t / 20) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : ((Real.pi * t / 20 : ℝ) : ℂ) * I = ω / 40 := by simp only [ω]; push_cast; ring
      have h2 : -((Real.pi * t / 20 : ℝ) : ℂ) * I = -ω / 40 := by simp only [ω]; push_cast; ring
      rw [h1, h2]; ring
    have hω2 : ω ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
      simp only [ω]; ring_nf; rw [I_sq]; ring
    have hsum : (1 / ω - 40 / ω ^ 2 + 40 / ω ^ 2 * Complex.exp (-ω / 40)) +
        (-(1 / ω) - 40 / ω ^ 2 + 40 / ω ^ 2 * Complex.exp (ω / 40)) =
        (40 / ω ^ 2) * (Complex.exp (ω / 40) + Complex.exp (-ω / 40) - 2) := by ring
    rw [hsum, hcos, hω2]
    have hden : (Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2 ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    push_cast
    field_simp [hden]
    ring

lemma kFun_eq_int_cos (u : ℝ) :
    kFun u = ∫ v in (-(1 / 40 : ℝ))..(1 / 40), bFun v * Real.cos (2 * Real.pi * v * u) := by
  have h := congrArg Complex.re (fourierInv_bFun_eq u)
  simp only [Complex.ofReal_re] at h
  rw [← h]
  have hsupp : ∀ v ∉ Set.Ioc (-(1 / 40 : ℝ)) (1 / 40),
      (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * u * I) = 0 := by
    intro v hv; simp [bFun_eq_zero_notMem_Ioc hv]
  have hcont_int : Continuous (fun v : ℝ => (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * u * I)) :=
    (Complex.continuous_ofReal.comp continuous_bFun).mul
      (Complex.continuous_exp.comp
        ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul continuous_const)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 40 : ℝ) ≤ 1 / 40),
    ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hcont_int.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun v _ => ?_
  change ((bFun v : ℂ) * Complex.exp (2 * Real.pi * v * u * I)).re = _
  have hex : (2 * Real.pi * v * u * I : ℂ) = ((2 * Real.pi * v * u : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, mul_one]

lemma kFun_nonneg (t : ℝ) : 0 ≤ kFun t := by
  unfold kFun
  split_ifs with ht
  · norm_num
  · have hcos : Real.cos (Real.pi * t / 20) ≤ 1 := Real.cos_le_one _
    exact div_nonneg (by linarith) (by positivity)

lemma kFun_even (t : ℝ) : kFun (-t) = kFun t := by
  unfold kFun
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht, neg_eq_zero.not.mpr ht, mul_neg, neg_div, Real.cos_neg]

lemma kFun_le_const (t : ℝ) : kFun t ≤ 1 / 40 := by
  have h1 : ‖(kFun t : ℂ)‖ ≤ 1 / 40 := by
    rw [← fourierInv_bFun_eq t]
    calc ‖∫ v : ℝ, (bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I)‖
        ≤ ∫ v : ℝ, ‖(bFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, bFun v := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bFun_nonneg v)]
          have hexp : ‖Complex.exp (2 * Real.pi * v * t * I)‖ = 1 := by
            have : (2 * Real.pi * v * t * I : ℂ) = ((2 * Real.pi * v * t : ℝ) : ℂ) * I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, mul_one]
      _ = 1 / 40 := integral_bFun
  rwa [Complex.norm_real, Real.norm_of_nonneg (kFun_nonneg t)] at h1

lemma kFun_le_inv_sq {t : ℝ} (ht : t ≠ 0) : kFun t ≤ 5 / t ^ 2 := by
  simp only [kFun, ht, ↓reduceIte]
  have hcos : 1 - Real.cos (Real.pi * t / 20) ≤ 2 := by linarith [Real.neg_one_le_cos (Real.pi * t / 20)]
  have hpi2 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [div_le_div_iff₀ (by positivity) ht2]
  nlinarith

lemma kFun_le_min (t : ℝ) : kFun t ≤ 10 / (1 + t ^ 2) := by
  by_cases h1 : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    calc kFun t ≤ 1 / 40 := kFun_le_const t
      _ ≤ 10 / (1 + t ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  · push Not at h1
    have ht0 : t ≠ 0 := by intro e; rw [e, abs_zero] at h1; linarith
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    calc kFun t ≤ 5 / t ^ 2 := kFun_le_inv_sq ht0
      _ ≤ 10 / (1 + t ^ 2) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

lemma hasDerivAt_kFun_int (t : ℝ) :
    HasDerivAt kFun
      (∫ v in (-(1 / 40 : ℝ))..(1 / 40), -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t))) t := by
  have hfn : kFun = fun u => ∫ v in (-(1 / 40 : ℝ))..(1 / 40), bFun v * Real.cos (2 * Real.pi * v * u) :=
    funext kFun_eq_int_cos
  rw [hfn]
  have hcontF : ∀ u : ℝ, Continuous (fun v : ℝ => bFun v * Real.cos (2 * Real.pi * v * u)) := by
    intro u
    exact continuous_bFun.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const))
  have hcontF' : Continuous (fun v : ℝ => -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t))) :=
    (((continuous_const.mul continuous_id).mul continuous_bFun).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const))).neg
  have hbd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (F := fun u v => bFun v * Real.cos (2 * Real.pi * v * u))
    (F' := fun u v => -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * u)))
    (bound := fun _ => (2 * Real.pi)) (x₀ := t) (a := -(1 / 40 : ℝ)) (b := 1 / 40)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (hcontF u).aestronglyMeasurable)
    ((hcontF t).intervalIntegrable _ _)
    hcontF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v hv u _ => by
      rw [Set.uIoc_of_le (by norm_num)] at hv
      have hvabs : |v| ≤ 1 / 40 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_nonneg (bFun_nonneg v)]
      have hsin : |Real.sin (2 * Real.pi * v * u)| ≤ 1 := Real.abs_sin_le_one _
      have hb1 : bFun v ≤ 1 := bFun_le_one v
      have h1 : |v| * bFun v ≤ 1 :=
        (mul_le_mul (show |v| ≤ 1 by linarith) hb1 (bFun_nonneg v) zero_le_one).trans (by norm_num)
      have h2 : |v| * bFun v * |Real.sin (2 * Real.pi * v * u)| ≤ 1 :=
        (mul_le_mul h1 hsin (abs_nonneg _) zero_le_one).trans (by norm_num)
      calc 2 * Real.pi * |v| * bFun v * |Real.sin (2 * Real.pi * v * u)|
          = (2 * Real.pi) * (|v| * bFun v * |Real.sin (2 * Real.pi * v * u)|) := by ring
        _ ≤ (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Real.pi := mul_one _)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun v _ u _ => by
      have h1' : HasDerivAt (fun x : ℝ => 2 * Real.pi * v * x) (2 * Real.pi * v) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * v)
      have h2' := (h1'.cos).const_mul (bFun v)
      convert h2' using 1; ring)
  exact hbd.2

lemma hasDerivAt_kFun (t : ℝ) : HasDerivAt kFun (kFunDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    have h := hasDerivAt_kFun_int 0
    simpa [kFunDeriv] using h
  · have hfe : kFun =ᶠ[𝓝 t] fun u => 20 * (1 - Real.cos (Real.pi * u / 20)) / (Real.pi ^ 2 * u ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      simp [kFun, hu]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfe
    have hnum : HasDerivAt (fun u => 20 * (1 - Real.cos (Real.pi * u / 20)))
        (Real.pi * Real.sin (Real.pi * t / 20)) t := by
      have h1 : HasDerivAt (fun u => Real.pi * u / 20) (Real.pi / 20) t := by
        simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 20
      have h2 := (h1.cos).const_sub 1 |>.const_mul 20
      convert h2 using 1; ring
    have hden : HasDerivAt (fun u => Real.pi ^ 2 * u ^ 2) (2 * Real.pi ^ 2 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (Real.pi ^ 2)
      convert this using 1; ring
    have hq := hnum.div hden (by positivity)
    convert hq using 1
    simp only [kFunDeriv, ht, ↓reduceIte]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, ht]
    ring

lemma continuous_kFun : Continuous kFun :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kFun t).continuousAt

lemma kFunDeriv_eq_int (t : ℝ) :
    kFunDeriv t = ∫ v in (-(1 / 40 : ℝ))..(1 / 40), -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t)) :=
  (hasDerivAt_kFun t).unique (hasDerivAt_kFun_int t)

lemma continuous_kFunDeriv : Continuous kFunDeriv := by
  have hfn : kFunDeriv = fun t => ∫ v in (-(1 / 40 : ℝ))..(1 / 40),
      -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t)) := funext kFunDeriv_eq_int
  rw [hfn]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t v => -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t))) ?_ (-(1 / 40 : ℝ)) (1 / 40)
  have hb : Continuous (fun p : ℝ × ℝ => bFun p.2) := continuous_bFun.comp continuous_snd
  fun_prop

lemma abs_kFunDeriv_le_one (t : ℝ) : |kFunDeriv t| ≤ 1 := by
  rw [kFunDeriv_eq_int t]
  have hnorm : ‖∫ v in (-(1 / 40 : ℝ))..(1 / 40),
      -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t))‖ ≤ (2 * Real.pi / 40) * (1 / 20) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi / 40)
      (a := -(1 / 40 : ℝ)) (b := 1 / 40)
      (f := fun v => -(2 * Real.pi * v * bFun v * Real.sin (2 * Real.pi * v * t)))
      (fun v hv => by
        rw [Set.uIoc_of_le (by norm_num)] at hv
        have hvabs : |v| ≤ 1 / 40 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_nonneg (bFun_nonneg v)]
        have hsin : |Real.sin (2 * Real.pi * v * t)| ≤ 1 := Real.abs_sin_le_one _
        have hb1 : bFun v ≤ 1 := bFun_le_one v
        have h1 : 2 * Real.pi * |v| ≤ 2 * Real.pi / 40 := by nlinarith [Real.pi_pos]
        have h2 : 2 * Real.pi * |v| * bFun v ≤ 2 * Real.pi / 40 := by
          calc 2 * Real.pi * |v| * bFun v ≤ (2 * Real.pi / 40) * 1 :=
                mul_le_mul h1 hb1 (bFun_nonneg v) (by positivity)
            _ = 2 * Real.pi / 40 := mul_one _
        calc 2 * Real.pi * |v| * bFun v * |Real.sin (2 * Real.pi * v * t)|
            ≤ (2 * Real.pi / 40) * 1 := mul_le_mul h2 hsin (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi / 40 := mul_one _)
    have hlen : |(1 / 40 : ℝ) - -(1 / 40 : ℝ)| = 1 / 20 := by norm_num
    rwa [hlen] at hle
  rw [Real.norm_eq_abs] at hnorm
  linarith [Real.pi_lt_four]

lemma abs_kFunDeriv_le (t : ℝ) : |kFunDeriv t| ≤ 25 / (1 + t ^ 2) := by
  by_cases h1 : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    calc |kFunDeriv t| ≤ 1 := abs_kFunDeriv_le_one t
      _ ≤ 25 / (1 + t ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  · push Not at h1
    have ht : t ≠ 0 := by intro e; rw [e, abs_zero] at h1; linarith
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have ht3 : t ^ 2 ≤ |t| ^ 3 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    simp only [kFunDeriv, ht, ↓reduceIte]
    have htri := abs_sub (Real.sin (Real.pi * t / 20) / (Real.pi * t ^ 2))
      (40 * (1 - Real.cos (Real.pi * t / 20)) / (Real.pi ^ 2 * t ^ 3))
    have ha : |Real.sin (Real.pi * t / 20) / (Real.pi * t ^ 2)| ≤ 1 / t ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi * t ^ 2),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.abs_sin_le_one (Real.pi * t / 20), Real.pi_gt_three]
    have hb : |40 * (1 - Real.cos (Real.pi * t / 20)) / (Real.pi ^ 2 * t ^ 3)| ≤ 10 / t ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40),
        abs_of_nonneg (by linarith [Real.cos_le_one (Real.pi * t / 20)]),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 2), abs_pow]
      have hcos2 : 1 - Real.cos (Real.pi * t / 20) ≤ 2 := by
        linarith [Real.neg_one_le_cos (Real.pi * t / 20)]
      have hpi8 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc |Real.sin (Real.pi * t / 20) / (Real.pi * t ^ 2) -
            40 * (1 - Real.cos (Real.pi * t / 20)) / (Real.pi ^ 2 * t ^ 3)|
        ≤ 1 / t ^ 2 + 10 / t ^ 2 := htri.trans (add_le_add ha hb)
      _ = 11 / t ^ 2 := by ring
      _ ≤ 25 / (1 + t ^ 2) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-! #### Properties of `ellFun`, `gFun`, and `gFunDeriv` -/

lemma hasDerivAt_ellFun (t : ℝ) : HasDerivAt ellFun (ellFunDeriv t) t := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x / 5))
      ((Real.pi / 5) * Real.cos (Real.pi * t / 5)) t := by
    have ha : HasDerivAt (fun x : ℝ => Real.pi * x / 5) (Real.pi / 5) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 5
    convert ha.sin using 1; ring
  exact h1.mul (hasDerivAt_kFun t)

lemma continuous_ellFun : Continuous ellFun :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_ellFun t).continuousAt

lemma continuous_ellFunDeriv : Continuous ellFunDeriv := by
  unfold ellFunDeriv
  have hc1 : Continuous (fun t : ℝ => Real.cos (Real.pi * t / 5)) := by fun_prop
  have hc2 : Continuous (fun t : ℝ => Real.sin (Real.pi * t / 5)) := by fun_prop
  exact ((continuous_const.mul hc1).mul continuous_kFun).add (hc2.mul continuous_kFunDeriv)

lemma ellFun_odd (t : ℝ) : ellFun (-t) = -ellFun t := by
  simp [ellFun, kFun_even, mul_neg, neg_div, Real.sin_neg]

lemma abs_ellFun_le_linear (t : ℝ) : |ellFun t| ≤ |t| := by
  unfold ellFun
  rw [abs_mul, abs_of_nonneg (kFun_nonneg t)]
  have hsin : |Real.sin (Real.pi * t / 5)| ≤ |Real.pi * t / 5| := Real.abs_sin_le_abs
  have hpi : |Real.pi * t / 5| = (Real.pi / 5) * |t| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; ring
  rw [hpi] at hsin
  calc |Real.sin (Real.pi * t / 5)| * kFun t
      ≤ ((Real.pi / 5) * |t|) * (1 / 40) :=
        mul_le_mul hsin (kFun_le_const t) (kFun_nonneg t) (by positivity)
    _ ≤ |t| := by nlinarith [Real.pi_lt_four, abs_nonneg t]

lemma abs_ellFun_le_min (t : ℝ) : |ellFun t| ≤ 10 / (1 + t ^ 2) := by
  unfold ellFun
  rw [abs_mul, abs_of_nonneg (kFun_nonneg t)]
  calc |Real.sin (Real.pi * t / 5)| * kFun t ≤ 1 * (10 / (1 + t ^ 2)) :=
        mul_le_mul (Real.abs_sin_le_one _) (kFun_le_min t) (kFun_nonneg t) zero_le_one
    _ = 10 / (1 + t ^ 2) := one_mul _

lemma abs_ellFunDeriv_le_const (t : ℝ) : |ellFunDeriv t| ≤ 2 := by
  unfold ellFunDeriv
  have h1 : |(Real.pi / 5) * Real.cos (Real.pi * t / 5) * kFun t| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 5),
      abs_of_nonneg (kFun_nonneg t)]
    have hc : |Real.cos (Real.pi * t / 5)| ≤ 1 := Real.abs_cos_le_one _
    have hk : kFun t ≤ 1 / 40 := kFun_le_const t
    have h1' : (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| ≤ Real.pi / 5 := by
      nlinarith [Real.pi_pos]
    calc (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| * kFun t
        ≤ (Real.pi / 5) * (1 / 40) := mul_le_mul h1' hk (kFun_nonneg t) (by positivity)
      _ ≤ 1 := by linarith [Real.pi_lt_four]
  have h2 : |Real.sin (Real.pi * t / 5) * kFunDeriv t| ≤ 1 := by
    rw [abs_mul]
    calc |Real.sin (Real.pi * t / 5)| * |kFunDeriv t| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (abs_kFunDeriv_le_one t) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  exact (abs_add_le _ _).trans (by linarith)

lemma abs_ellFunDeriv_le_min (t : ℝ) : |ellFunDeriv t| ≤ 35 / (1 + t ^ 2) := by
  unfold ellFunDeriv
  have h1 : |(Real.pi / 5) * Real.cos (Real.pi * t / 5) * kFun t| ≤ 10 / (1 + t ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 5),
      abs_of_nonneg (kFun_nonneg t)]
    have hpi1 : Real.pi / 5 ≤ 1 := by linarith [Real.pi_lt_four]
    have hc : (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| ≤ 1 := by
      calc (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| ≤ 1 * 1 :=
            mul_le_mul hpi1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    calc (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| * kFun t
        ≤ 1 * (10 / (1 + t ^ 2)) := mul_le_mul hc (kFun_le_min t) (kFun_nonneg t) zero_le_one
      _ = 10 / (1 + t ^ 2) := one_mul _
  have h2 : |Real.sin (Real.pi * t / 5) * kFunDeriv t| ≤ 25 / (1 + t ^ 2) := by
    rw [abs_mul]
    calc |Real.sin (Real.pi * t / 5)| * |kFunDeriv t| ≤ 1 * (25 / (1 + t ^ 2)) :=
          mul_le_mul (Real.abs_sin_le_one _) (abs_kFunDeriv_le t) (abs_nonneg _) zero_le_one
      _ = 25 / (1 + t ^ 2) := one_mul _
  calc |ellFunDeriv t|
      ≤ |(Real.pi / 5) * Real.cos (Real.pi * t / 5) * kFun t| +
          |Real.sin (Real.pi * t / 5) * kFunDeriv t| := abs_add_le _ _
    _ ≤ 10 / (1 + t ^ 2) + 25 / (1 + t ^ 2) := add_le_add h1 h2
    _ = 35 / (1 + t ^ 2) := by ring

lemma gFun_nonneg {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (t : ℝ) : 0 ≤ gFun h sgn t := by
  unfold gFun
  refine mul_nonneg (sq_nonneg _) ?_
  have hc : |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 := by
    rw [abs_mul]
    calc |sgn| * |Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 * 1 :=
          mul_le_mul hsgn (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  linarith [(abs_le.mp hc).1]

lemma gFun_even (h : ℕ) (sgn t : ℝ) : gFun h sgn (-t) = gFun h sgn t := by
  unfold gFun
  rw [ellFun_odd, neg_sq]
  have : 2 * Real.pi * (h : ℝ) * (-t) = -(2 * Real.pi * (h : ℝ) * t) := by ring
  rw [this, Real.cos_neg]

lemma gFun_zero (h : ℕ) (sgn : ℝ) : gFun h sgn 0 = 0 := by
  simp [gFun, ellFun]

lemma hasDerivAt_gFun (h : ℕ) (sgn t : ℝ) : HasDerivAt (gFun h sgn) (gFunDeriv h sgn t) t := by
  have h1 : HasDerivAt (fun x => (ellFun x) ^ 2) (2 * ellFun t * ellFunDeriv t) t := by
    have := (hasDerivAt_ellFun t).pow 2
    convert this using 1; ring
  have h2 : HasDerivAt (fun x => 1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * x))
      (-(sgn * (2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t))) t := by
    have ha : HasDerivAt (fun x => 2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
    have hb := (ha.cos.const_mul sgn).const_add 1
    convert hb using 1; ring
  exact (h1.mul h2).congr_deriv (by unfold gFunDeriv; ring)

lemma continuous_gFun (h : ℕ) (sgn : ℝ) : Continuous (gFun h sgn) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gFun h sgn t).continuousAt

lemma continuous_gFunDeriv (h : ℕ) (sgn : ℝ) : Continuous (gFunDeriv h sgn) := by
  unfold gFunDeriv
  exact ((((continuous_const.mul continuous_ellFun).mul continuous_ellFunDeriv).mul (by fun_prop))).sub
    ((continuous_ellFun.pow 2).mul (by fun_prop))

lemma gFun_le_sq {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (t : ℝ) : gFun h sgn t ≤ 2 * t ^ 2 := by
  unfold gFun
  have h1 : (ellFun t) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs (ellFun t), ← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ellFun_le_linear t) 2
  have h2 : 1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t) ≤ 2 := by
    have hc : |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 := by
      rw [abs_mul]
      calc |sgn| * |Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 * 1 :=
            mul_le_mul hsgn (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    linarith [(abs_le.mp hc).2]
  nlinarith [sq_nonneg (ellFun t)]

lemma gFun_le_quartic {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (t : ℝ) :
    gFun h sgn t ≤ 200 / (1 + t ^ 2) ^ 2 := by
  unfold gFun
  have h1 : (ellFun t) ^ 2 ≤ 100 / (1 + t ^ 2) ^ 2 := by
    rw [← sq_abs (ellFun t)]
    calc |ellFun t| ^ 2 ≤ (10 / (1 + t ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_ellFun_le_min t) 2
      _ = 100 / (1 + t ^ 2) ^ 2 := by rw [div_pow]; norm_num
  have hc : |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 := by
    rw [abs_mul]
    calc |sgn| * |Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 * 1 :=
          mul_le_mul hsgn (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have h2 : 1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t) ≤ 2 := by linarith [(abs_le.mp hc).2]
  have h20 : 0 ≤ 1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t) := by linarith [(abs_le.mp hc).1]
  calc (ellFun t) ^ 2 * (1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t))
      ≤ (100 / (1 + t ^ 2) ^ 2) * 2 := mul_le_mul h1 h2 h20 (by positivity)
    _ = 200 / (1 + t ^ 2) ^ 2 := by ring

lemma abs_gFunDeriv_le_linear {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (t : ℝ) :
    |gFunDeriv h sgn t| ≤ (8 + 2 * Real.pi * (h : ℝ)) * |t| := by
  unfold gFunDeriv
  have h1 : |2 * ellFun t * ellFunDeriv t * (1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t))| ≤ 8 * |t| := by
    have hc : |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 2 := by
      have hm : |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 := by
        rw [abs_mul]
        calc |sgn| * |Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 * 1 :=
              mul_le_mul hsgn (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      calc |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)|
          ≤ |1| + |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| := abs_add_le _ _
        _ ≤ 1 + 1 := by rw [abs_one]; linarith
        _ = 2 := by norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : |ellFun t| * |ellFunDeriv t| ≤ |t| * 2 :=
      mul_le_mul (abs_ellFun_le_linear t) (abs_ellFunDeriv_le_const t) (abs_nonneg _) (abs_nonneg _)
    have hb : 2 * |ellFun t| * |ellFunDeriv t| ≤ 4 * |t| := by linarith
    calc 2 * |ellFun t| * |ellFunDeriv t| * |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)|
        ≤ (4 * |t|) * 2 := mul_le_mul hb hc (abs_nonneg _) (by positivity)
      _ = 8 * |t| := by ring
  have h2 : |(ellFun t) ^ 2 * (sgn * (2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t))| ≤
      2 * Real.pi * (h : ℝ) * |t| := by
    have he0 : |ellFun t| ≤ 1 := by
      unfold ellFun
      rw [abs_mul, abs_of_nonneg (kFun_nonneg t)]
      calc |Real.sin (Real.pi * t / 5)| * kFun t ≤ 1 * (1 / 40) :=
            mul_le_mul (Real.abs_sin_le_one _) (kFun_le_const t) (kFun_nonneg t) zero_le_one
        _ ≤ 1 := by norm_num
    have hsq : (ellFun t) ^ 2 ≤ |t| := by
      rw [← sq_abs (ellFun t), sq]
      calc |ellFun t| * |ellFun t| ≤ 1 * |t| :=
            mul_le_mul he0 (abs_ellFun_le_linear t) (abs_nonneg _) zero_le_one
        _ = |t| := one_mul _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (h : ℝ))]
    have hs : |sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤
        2 * Real.pi * (h : ℝ) := by
      have ha' : |sgn| * (2 * Real.pi * (h : ℝ)) ≤ 2 * Real.pi * (h : ℝ) := by
        calc |sgn| * (2 * Real.pi * (h : ℝ)) ≤ 1 * (2 * Real.pi * (h : ℝ)) :=
              mul_le_mul_of_nonneg_right hsgn (by positivity)
          _ = 2 * Real.pi * (h : ℝ) := one_mul _
      calc |sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)|
          ≤ (2 * Real.pi * (h : ℝ)) * 1 :=
            mul_le_mul ha' (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * (h : ℝ) := mul_one _
    calc (ellFun t) ^ 2 * (|sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)|)
        ≤ |t| * (2 * Real.pi * (h : ℝ)) := mul_le_mul hsq hs (by positivity) (abs_nonneg _)
      _ = 2 * Real.pi * (h : ℝ) * |t| := by ring
  exact (abs_sub _ _).trans (by linarith)

lemma abs_gFunDeriv_le_quartic {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (t : ℝ) :
    |gFunDeriv h sgn t| ≤ (1400 + 200 * Real.pi * (h : ℝ)) / (1 + t ^ 2) ^ 2 := by
  unfold gFunDeriv
  have h1 : |2 * ellFun t * ellFunDeriv t * (1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t))| ≤
      1400 / (1 + t ^ 2) ^ 2 := by
    have hc : |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 2 := by
      have hm : |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 := by
        rw [abs_mul]
        calc |sgn| * |Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 1 * 1 :=
              mul_le_mul hsgn (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      calc |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)|
          ≤ |1| + |sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)| := abs_add_le _ _
        _ ≤ 1 + 1 := by rw [abs_one]; linarith
        _ = 2 := by norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : |ellFun t| * |ellFunDeriv t| ≤ (10 / (1 + t ^ 2)) * (35 / (1 + t ^ 2)) :=
      mul_le_mul (abs_ellFun_le_min t) (abs_ellFunDeriv_le_min t) (abs_nonneg _) (by positivity)
    have hprod : (10 / (1 + t ^ 2)) * (35 / (1 + t ^ 2)) = 350 / (1 + t ^ 2) ^ 2 := by
      rw [div_mul_div_comm, ← sq]; norm_num
    have hb : 2 * |ellFun t| * |ellFunDeriv t| ≤ 700 / (1 + t ^ 2) ^ 2 := by
      calc 2 * |ellFun t| * |ellFunDeriv t| = 2 * (|ellFun t| * |ellFunDeriv t|) := by ring
        _ ≤ 2 * (350 / (1 + t ^ 2) ^ 2) := by linarith
        _ = 700 / (1 + t ^ 2) ^ 2 := by ring
    calc 2 * |ellFun t| * |ellFunDeriv t| * |1 + sgn * Real.cos (2 * Real.pi * (h : ℝ) * t)|
        ≤ (700 / (1 + t ^ 2) ^ 2) * 2 := mul_le_mul hb hc (abs_nonneg _) (by positivity)
      _ = 1400 / (1 + t ^ 2) ^ 2 := by ring
  have h2 : |(ellFun t) ^ 2 * (sgn * (2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t))| ≤
      200 * Real.pi * (h : ℝ) / (1 + t ^ 2) ^ 2 := by
    have hsq : (ellFun t) ^ 2 ≤ 100 / (1 + t ^ 2) ^ 2 := by
      rw [← sq_abs (ellFun t)]
      calc |ellFun t| ^ 2 ≤ (10 / (1 + t ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_ellFun_le_min t) 2
        _ = 100 / (1 + t ^ 2) ^ 2 := by rw [div_pow]; norm_num
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (h : ℝ))]
    have hs : |sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤
        2 * Real.pi * (h : ℝ) := by
      have ha' : |sgn| * (2 * Real.pi * (h : ℝ)) ≤ 2 * Real.pi * (h : ℝ) := by
        calc |sgn| * (2 * Real.pi * (h : ℝ)) ≤ 1 * (2 * Real.pi * (h : ℝ)) :=
              mul_le_mul_of_nonneg_right hsgn (by positivity)
          _ = 2 * Real.pi * (h : ℝ) := one_mul _
      calc |sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)|
          ≤ (2 * Real.pi * (h : ℝ)) * 1 :=
            mul_le_mul ha' (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * (h : ℝ) := mul_one _
    calc (ellFun t) ^ 2 * (|sgn| * (2 * Real.pi * (h : ℝ)) * |Real.sin (2 * Real.pi * (h : ℝ) * t)|)
        ≤ (100 / (1 + t ^ 2) ^ 2) * (2 * Real.pi * (h : ℝ)) :=
          mul_le_mul hsq hs (by positivity) (by positivity)
      _ = 200 * Real.pi * (h : ℝ) / (1 + t ^ 2) ^ 2 := by ring
  calc |gFunDeriv h sgn t|
      ≤ 1400 / (1 + t ^ 2) ^ 2 + 200 * Real.pi * (h : ℝ) / (1 + t ^ 2) ^ 2 :=
        (abs_sub _ _).trans (add_le_add h1 h2)
    _ = (1400 + 200 * Real.pi * (h : ℝ)) / (1 + t ^ 2) ^ 2 := by ring

lemma integrable_inv_one_add_sq_sq : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹ ^ 2) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
  have h2 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)]

lemma integrable_kFun_sq : Integrable (fun t : ℝ => (kFun t) ^ 2) := by
  refine (integrable_inv_one_add_sq_sq.const_mul 100).mono'
    ((continuous_kFun.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (kFun t) ^ 2 ≤ (10 / (1 + t ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (kFun_nonneg t) (kFun_le_min t) 2
    _ = 100 * (1 + t ^ 2)⁻¹ ^ 2 := by ring

lemma integrable_ellFun_sq : Integrable (fun t : ℝ => (ellFun t) ^ 2) := by
  refine (integrable_inv_one_add_sq_sq.const_mul 100).mono'
    ((continuous_ellFun.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [← sq_abs (ellFun t)]
  calc |ellFun t| ^ 2 ≤ (10 / (1 + t ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_ellFun_le_min t) 2
    _ = 100 * (1 + t ^ 2)⁻¹ ^ 2 := by ring

lemma integrable_gFun {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) : Integrable (gFun h sgn) := by
  refine (integrable_inv_one_add_sq_sq.const_mul 200).mono'
    ((continuous_gFun h sgn).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gFun_nonneg hsgn t)]
  simpa [div_eq_mul_inv, inv_pow] using gFun_le_quartic hsgn t

lemma integrable_gFunDeriv {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) : Integrable (gFunDeriv h sgn) := by
  refine (integrable_inv_one_add_sq_sq.const_mul (1400 + 200 * Real.pi * (h : ℝ))).mono'
    ((continuous_gFunDeriv h sgn).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  simpa [div_eq_mul_inv, inv_pow] using abs_gFunDeriv_le_quartic hsgn t

/-! #### Properties of `KFun`, `HFun`, `phiFun`, and Fourier identities -/

lemma KFun_nonneg (v : ℝ) : 0 ≤ KFun v :=
  integral_nonneg fun u => mul_nonneg (bFun_nonneg u) (bFun_nonneg (v - u))

lemma KFun_even (v : ℝ) : KFun (-v) = KFun v := by
  unfold KFun
  rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [bFun_even u, show -v - -u = -(v - u) by ring, bFun_even]

lemma KFun_eq_zero_of_abs_ge {v : ℝ} (hv : (1 : ℝ) / 20 ≤ |v|) : KFun v = 0 := by
  unfold KFun
  have hz : ∀ u : ℝ, bFun u * bFun (v - u) = 0 := by
    intro u
    by_cases hu : (1 : ℝ) / 40 ≤ |u|
    · rw [bFun_eq_zero_of_abs_ge hu, zero_mul]
    · push Not at hu
      have hvu : (1 : ℝ) / 40 ≤ |v - u| := by
        have htri : |v| ≤ |u| + |v - u| := by
          have : v = u + (v - u) := by ring
          calc |v| = |u + (v - u)| := congrArg abs this
            _ ≤ |u| + |v - u| := abs_add_le _ _
        linarith
      rw [bFun_eq_zero_of_abs_ge hvu, mul_zero]
  simp [hz]

lemma KFun_pos_of_abs_lt {v : ℝ} (hv : |v| < (1 : ℝ) / 20) : 0 < KFun v := by
  unfold KFun
  have hint : Integrable (fun u : ℝ => bFun u * bFun (v - u)) := by
    refine integrable_bFun.mono'
      ((continuous_bFun.mul (continuous_bFun.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bFun_nonneg u), abs_of_nonneg (bFun_nonneg _)]
    calc bFun u * bFun (v - u) ≤ bFun u * 1 :=
          mul_le_mul_of_nonneg_left (bFun_le_one _) (bFun_nonneg u)
      _ = bFun u := mul_one _
  have hm : |v / 2| < (1 : ℝ) / 40 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hpos : 0 < bFun (v / 2) * bFun (v - v / 2) := by
    rw [show v - v / 2 = v / 2 by ring]
    exact mul_pos (bFun_pos_of_abs_lt hm) (bFun_pos_of_abs_lt hm)
  exact MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun u => mul_nonneg (bFun_nonneg u) (bFun_nonneg (v - u))) hint |>.mpr
    (IsOpen.measure_pos volume
      ((continuous_bFun.mul (continuous_bFun.comp (continuous_const.sub continuous_id))).isOpen_support)
      ⟨v / 2, ne_of_gt hpos⟩)

lemma KFun_lipschitz (v₁ v₂ : ℝ) : |KFun v₁ - KFun v₂| ≤ |v₁ - v₂| := by
  unfold KFun
  have hint (w : ℝ) : Integrable (fun u : ℝ => bFun u * bFun (w - u)) := by
    refine integrable_bFun.mono'
      ((continuous_bFun.mul (continuous_bFun.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bFun_nonneg u), abs_of_nonneg (bFun_nonneg _)]
    calc bFun u * bFun (w - u) ≤ bFun u * 1 :=
          mul_le_mul_of_nonneg_left (bFun_le_one _) (bFun_nonneg u)
      _ = bFun u := mul_one _
  rw [← integral_sub (hint v₁) (hint v₂)]
  calc |∫ u : ℝ, (bFun u * bFun (v₁ - u) - bFun u * bFun (v₂ - u))|
      ≤ ∫ u : ℝ, |bFun u * bFun (v₁ - u) - bFun u * bFun (v₂ - u)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u : ℝ, bFun u * (40 * |v₁ - v₂|) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_bFun.mul_const _) (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (bFun_nonneg u)]
        have hlip := bFun_lipschitz (v₁ - u) (v₂ - u)
        rw [show (v₁ - u) - (v₂ - u) = v₁ - v₂ by ring] at hlip
        exact mul_le_mul_of_nonneg_left hlip (bFun_nonneg u)
    _ = (∫ u : ℝ, bFun u) * (40 * |v₁ - v₂|) := integral_mul_const _ _
    _ = |v₁ - v₂| := by rw [integral_bFun]; ring

lemma continuous_KFun : Continuous KFun := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [Real.dist_eq] at hw ⊢
  exact (KFun_lipschitz w v).trans_lt hw

lemma hasCompactSupport_KFun : HasCompactSupport KFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 20 : ℝ)) (b := 1 / 20)) ?_
  intro v hv
  by_contra hnot
  have habs : (1 : ℝ) / 20 ≤ |v| := by
    rw [Set.mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hv (KFun_eq_zero_of_abs_ge habs)

lemma integrable_KFun : Integrable KFun :=
  continuous_KFun.integrable_of_hasCompactSupport hasCompactSupport_KFun

/-- Inverse Fourier transform of `KFun` equals `kFun²`. -/
lemma fourierInv_KFun_eq (t : ℝ) :
    ∫ v : ℝ, (KFun v : ℂ) * Complex.exp (2 * Real.pi * v * t * I) = ((kFun t) ^ 2 : ℂ) := by
  have h1 : ((kFun t) ^ 2 : ℂ) =
      (∫ u : ℝ, (bFun u : ℂ) * Complex.exp (2 * Real.pi * u * t * I)) *
      (∫ w : ℝ, (bFun w : ℂ) * Complex.exp (2 * Real.pi * w * t * I)) := by
    rw [fourierInv_bFun_eq t, sq]
  rw [h1]
  have h2 : (∫ u : ℝ, (bFun u : ℂ) * Complex.exp (2 * Real.pi * u * t * I)) *
      (∫ w : ℝ, (bFun w : ℂ) * Complex.exp (2 * Real.pi * w * t * I)) =
      ∫ u : ℝ, ∫ w : ℝ, ((bFun u : ℂ) * Complex.exp (2 * Real.pi * u * t * I)) *
        ((bFun w : ℂ) * Complex.exp (2 * Real.pi * w * t * I)) := by
    simp_rw [integral_const_mul, integral_mul_const]
  rw [h2]
  have h3 : (∫ u : ℝ, ∫ w : ℝ, ((bFun u : ℂ) * Complex.exp (2 * Real.pi * u * t * I)) *
        ((bFun w : ℂ) * Complex.exp (2 * Real.pi * w * t * I))) =
      ∫ u : ℝ, ∫ v : ℝ, (bFun u : ℂ) * (bFun (v - u) : ℂ) * Complex.exp (2 * Real.pi * v * t * I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← MeasureTheory.integral_sub_right_eq_self _ u]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hexp : Complex.exp (2 * Real.pi * u * t * I) * Complex.exp (2 * Real.pi * ((v - u : ℝ) : ℂ) * t * I) =
        Complex.exp (2 * Real.pi * v * t * I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((bFun u : ℂ) * Complex.exp (2 * Real.pi * u * t * I)) *
          ((bFun (v - u) : ℂ) * Complex.exp (2 * Real.pi * ((v - u : ℝ) : ℂ) * t * I))
        = (bFun u : ℂ) * (bFun (v - u) : ℂ) *
          (Complex.exp (2 * Real.pi * u * t * I) * Complex.exp (2 * Real.pi * ((v - u : ℝ) : ℂ) * t * I)) := by ring
      _ = (bFun u : ℂ) * (bFun (v - u) : ℂ) * Complex.exp (2 * Real.pi * v * t * I) := by rw [hexp]
  rw [h3]
  have hint_uv : Integrable (Function.uncurry fun u v : ℝ =>
      (bFun u : ℂ) * (bFun (v - u) : ℂ) * Complex.exp (2 * Real.pi * v * t * I)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun u v : ℝ =>
        (bFun u : ℂ) * (bFun (v - u) : ℂ) * Complex.exp (2 * Real.pi * v * t * I)) (volume.prod volume) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => (bFun p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_bFun.comp continuous_fst)
      have hc2 : Continuous (fun p : ℝ × ℝ => (bFun (p.2 - p.1) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_bFun.comp (continuous_snd.sub continuous_fst))
      have hc3 : Continuous (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * (p.2 : ℂ) * (t : ℂ) * I)) :=
        Complex.continuous_exp.comp
          ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).mul continuous_const))
      exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable
    have hnorm_int : Integrable (Function.uncurry fun u v : ℝ => bFun u * bFun (v - u)) (volume.prod volume) := by
      have hmeasR : AEStronglyMeasurable (Function.uncurry fun u v : ℝ => bFun u * bFun (v - u))
          (volume.prod volume) :=
        ((continuous_bFun.comp continuous_fst).mul
          (continuous_bFun.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
      refine (MeasureTheory.integrable_prod_iff hmeasR).mpr ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun u => ?_
        exact (integrable_bFun.comp_sub_right u).const_mul (bFun u)
      · have heq : (fun u : ℝ => ∫ v : ℝ, ‖bFun u * bFun (v - u)‖) = fun u => (1 / 40 : ℝ) * bFun u := by
          ext u
          have : (fun v : ℝ => ‖bFun u * bFun (v - u)‖) = fun v => bFun u * bFun (v - u) := by
            ext v
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bFun_nonneg _) (bFun_nonneg _))]
          rw [this, integral_const_mul, MeasureTheory.integral_sub_right_eq_self bFun u, integral_bFun]
          ring
        change Integrable (fun u : ℝ => ∫ v : ℝ, ‖bFun u * bFun (v - u)‖) volume
        rw [heq]
        exact integrable_bFun.const_mul _
    refine hnorm_int.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    change ‖(bFun p.1 : ℂ) * (bFun (p.2 - p.1) : ℂ) * Complex.exp (2 * Real.pi * p.2 * t * I)‖ ≤
      bFun p.1 * bFun (p.2 - p.1)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (bFun_nonneg _), Real.norm_of_nonneg (bFun_nonneg _)]
    have hexp : ‖Complex.exp (2 * Real.pi * p.2 * t * I)‖ = 1 := by
      have : (2 * Real.pi * p.2 * t * I : ℂ) = ((2 * Real.pi * p.2 * t : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  rw [MeasureTheory.integral_integral_swap hint_uv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  unfold KFun
  have hcast : ((∫ u : ℝ, bFun u * bFun (v - u) : ℝ) : ℂ) =
      ∫ u : ℝ, ((bFun u * bFun (v - u) : ℝ) : ℂ) :=
    (integral_ofReal (f := fun u : ℝ => bFun u * bFun (v - u))).symm
  rw [hcast]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  push_cast; rfl

/-- Fourier transform of `kFun²` equals `KFun`. -/
lemma fourier_kFun_sq_eq (v : ℝ) :
    ∫ t : ℝ, ((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I) = (KFun v : ℂ) := by
  have hfinv : 𝓕⁻ (fun u : ℝ => (KFun u : ℂ)) = fun t : ℝ => ((kFun t) ^ 2 : ℂ) := by
    ext t
    rw [Real.fourierInv_eq', ← fourierInv_KFun_eq t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  have hKint : Integrable (fun u : ℝ => (KFun u : ℂ)) := integrable_KFun.ofReal
  have hFint : Integrable (𝓕 (fun u : ℝ => (KFun u : ℂ))) := by
    have heq : 𝓕 (fun u : ℝ => (KFun u : ℂ)) = fun t : ℝ => ((kFun t) ^ 2 : ℂ) := by
      ext t
      rw [Real.fourier_eq', ← kFun_even t, ← fourierInv_KFun_eq (-t)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
      congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [heq]
    exact (integrable_kFun_sq.ofReal).congr (Filter.Eventually.of_forall fun t => by push_cast; rfl)
  have hKcont : Continuous (fun u : ℝ => (KFun u : ℂ)) := Complex.continuous_ofReal.comp continuous_KFun
  have hinv := hKcont.fourier_fourierInv_eq hKint hFint
  have hv := congrFun hinv v
  rw [hfinv, Real.fourier_eq'] at hv
  rw [← hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Fourier transform of `ellFun²` equals `HFun`. -/
lemma fourier_ellFun_sq_eq (v : ℝ) :
    ∫ t : ℝ, ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I) = (HFun v : ℂ) := by
  have hterm (w : ℝ) : Integrable (fun t : ℝ => ((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * w * t * I)) := by
    have hexpC : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * w * t * I)) := by fun_prop
    refine integrable_kFun_sq.mono'
      ((((Complex.continuous_ofReal.comp continuous_kFun).pow 2).mul hexpC).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, show ((kFun t) ^ 2 : ℂ) = (((kFun t) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : ‖Complex.exp (-2 * Real.pi * w * t * I)‖ = 1 := by
      have : (-2 * Real.pi * w * t * I : ℂ) = ((-2 * Real.pi * w * t : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hsplit : (fun t : ℝ => ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) =
      fun t : ℝ => (1 / 2 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) -
        (1 / 4 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - 1 / 5 : ℝ) : ℂ) * t * I)) -
        (1 / 4 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v + 1 / 5 : ℝ) : ℂ) * t * I)) := by
    ext t
    have hsin2 : (Complex.sin ((Real.pi : ℂ) * (t : ℂ) / 5)) ^ 2 =
        (1 / 2 : ℂ) - (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * (1 / 5 : ℂ) * t * I) -
          (1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * (1 / 5 : ℂ) * t * I) := by
      rw [Complex.sin]
      have ha : ((Real.pi : ℂ) * (t : ℂ) / 5) * I = (Real.pi : ℂ) * (t : ℂ) * I / 5 := by ring
      have ha' : -((Real.pi : ℂ) * (t : ℂ) / 5) * I = -((Real.pi : ℂ) * (t : ℂ) * I / 5) := by ring
      have he1 : Complex.exp ((Real.pi : ℂ) * (t : ℂ) * I / 5) ^ 2 =
          Complex.exp (2 * Real.pi * (1 / 5 : ℂ) * t * I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he2 : Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * I / 5)) ^ 2 =
          Complex.exp (-2 * Real.pi * (1 / 5 : ℂ) * t * I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he3 : Complex.exp ((Real.pi : ℂ) * (t : ℂ) * I / 5) *
          Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * I / 5)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [ha, ha']
      have hsq : ((Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * I / 5)) -
            Complex.exp ((Real.pi : ℂ) * (t : ℂ) * I / 5)) * I / 2) ^ 2 =
          -(Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * I / 5)) ^ 2 -
            2 * (Complex.exp ((Real.pi : ℂ) * (t : ℂ) * I / 5) *
              Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * I / 5))) +
            Complex.exp ((Real.pi : ℂ) * (t : ℂ) * I / 5) ^ 2) / 4 := by
        ring_nf; rw [I_sq]; ring
      rw [hsq, he1, he2, he3]; ring
    have heA : Complex.exp (2 * Real.pi * (1 / 5 : ℂ) * t * I) * Complex.exp (-2 * Real.pi * v * t * I) =
        Complex.exp (-2 * Real.pi * ((v - 1 / 5 : ℝ) : ℂ) * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have heB : Complex.exp (-2 * Real.pi * (1 / 5 : ℂ) * t * I) * Complex.exp (-2 * Real.pi * v * t * I) =
        Complex.exp (-2 * Real.pi * ((v + 1 / 5 : ℝ) : ℂ) * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hell : (ellFun t : ℂ) = Complex.sin ((Real.pi : ℂ) * (t : ℂ) / 5) * (kFun t : ℂ) := by
      unfold ellFun; push_cast; rfl
    rw [hell, mul_pow, hsin2]
    linear_combination ((1 / 4 : ℂ) * (kFun t : ℂ) ^ 2) * (-heA - heB)
  have h1 : Integrable (fun t : ℝ => (1 / 2 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I))) :=
    (hterm v).const_mul (1 / 2 : ℂ)
  have h2 : Integrable (fun t : ℝ => (1 / 4 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - 1 / 5 : ℝ) : ℂ) * t * I))) :=
    (hterm (v - 1 / 5)).const_mul (1 / 4 : ℂ)
  have h3 : Integrable (fun t : ℝ => (1 / 4 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v + 1 / 5 : ℝ) : ℂ) * t * I))) :=
    (hterm (v + 1 / 5)).const_mul (1 / 4 : ℂ)
  have h12 : Integrable (fun t : ℝ => (1 / 2 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) -
      (1 / 4 : ℂ) * (((kFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - 1 / 5 : ℝ) : ℂ) * t * I))) :=
    h1.sub h2
  rw [hsplit, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    fourier_kFun_sq_eq, fourier_kFun_sq_eq, fourier_kFun_sq_eq]
  unfold HFun; push_cast; ring

/-- Fourier transform of `gFun h sgn` equals `phiFun h sgn`. -/
lemma fourier_gFun_eq (h : ℕ) (sgn v : ℝ) :
    ∫ t : ℝ, (gFun h sgn t : ℂ) * Complex.exp (-2 * Real.pi * v * t * I) = (phiFun h sgn v : ℂ) := by
  have hterm (w : ℝ) : Integrable (fun t : ℝ => ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * w * t * I)) := by
    have hexpC : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * w * t * I)) := by fun_prop
    refine integrable_ellFun_sq.mono'
      ((((Complex.continuous_ofReal.comp continuous_ellFun).pow 2).mul hexpC).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, show ((ellFun t) ^ 2 : ℂ) = (((ellFun t) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : ‖Complex.exp (-2 * Real.pi * w * t * I)‖ = 1 := by
      have : (-2 * Real.pi * w * t * I : ℂ) = ((-2 * Real.pi * w * t : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hsplit : (fun t : ℝ => (gFun h sgn t : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) =
      fun t : ℝ => ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I) +
        ((sgn / 2 : ℝ) : ℂ) * (((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - (h : ℝ) : ℝ) : ℂ) * t * I)) +
        ((sgn / 2 : ℝ) : ℂ) * (((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v + (h : ℝ) : ℝ) : ℂ) * t * I)) := by
    ext t
    have hcos : Complex.cos (2 * (Real.pi : ℂ) * (h : ℂ) * (t : ℂ)) =
        (Complex.exp (2 * Real.pi * (h : ℂ) * t * I) + Complex.exp (-2 * Real.pi * (h : ℂ) * t * I)) / 2 := by
      rw [Complex.cos]
      have ha : -(2 * (Real.pi : ℂ) * (h : ℂ) * (t : ℂ)) * I = -2 * Real.pi * (h : ℂ) * t * I := by ring
      rw [ha]
    have heA : Complex.exp (2 * Real.pi * (h : ℂ) * t * I) * Complex.exp (-2 * Real.pi * v * t * I) =
        Complex.exp (-2 * Real.pi * ((v - (h : ℝ) : ℝ) : ℂ) * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have heB : Complex.exp (-2 * Real.pi * (h : ℂ) * t * I) * Complex.exp (-2 * Real.pi * v * t * I) =
        Complex.exp (-2 * Real.pi * ((v + (h : ℝ) : ℝ) : ℂ) * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hgC : (gFun h sgn t : ℂ) = (ellFun t : ℂ) ^ 2 * (1 + (sgn : ℂ) * Complex.cos (2 * (Real.pi : ℂ) * (h : ℂ) * (t : ℂ))) := by
      unfold gFun; push_cast; rfl
    have hsgn2 : ((sgn / 2 : ℝ) : ℂ) = (sgn : ℂ) / 2 := by push_cast; rfl
    rw [hgC, hcos, hsgn2]
    linear_combination (((sgn : ℂ) / 2) * (ellFun t : ℂ) ^ 2) * (heA + heB)
  have h1 : Integrable (fun t : ℝ => ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) := hterm v
  have h2 : Integrable (fun t : ℝ => ((sgn / 2 : ℝ) : ℂ) * (((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - (h : ℝ) : ℝ) : ℂ) * t * I))) :=
    (hterm (v - (h : ℝ))).const_mul ((sgn / 2 : ℝ) : ℂ)
  have h3 : Integrable (fun t : ℝ => ((sgn / 2 : ℝ) : ℂ) * (((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v + (h : ℝ) : ℝ) : ℂ) * t * I))) :=
    (hterm (v + (h : ℝ))).const_mul ((sgn / 2 : ℝ) : ℂ)
  have h12 : Integrable (fun t : ℝ => ((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * v * t * I) +
      ((sgn / 2 : ℝ) : ℂ) * (((ellFun t) ^ 2 : ℂ) * Complex.exp (-2 * Real.pi * ((v - (h : ℝ) : ℝ) : ℂ) * t * I))) :=
    h1.add h2
  rw [hsplit, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul,
    fourier_ellFun_sq_eq, fourier_ellFun_sq_eq, fourier_ellFun_sq_eq]
  unfold phiFun; push_cast; ring

lemma HFun_even (v : ℝ) : HFun (-v) = HFun v := by
  unfold HFun
  rw [KFun_even v, show -v - 1 / 5 = -(v + 1 / 5) by ring, KFun_even,
    show -v + 1 / 5 = -(v - 1 / 5) by ring, KFun_even]
  ring

lemma HFun_eq_zero_of_abs_ge {v : ℝ} (hv : (1 : ℝ) / 4 ≤ |v|) : HFun v = 0 := by
  unfold HFun
  have h0 : (1 : ℝ) / 20 ≤ |v| := by linarith
  have h1 : (1 : ℝ) / 20 ≤ |v - 1 / 5| := by
    have htri : |v| - 1 / 5 ≤ |v - 1 / 5| := by
      have := abs_sub_abs_le_abs_sub v (1 / 5 : ℝ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith
    linarith
  have h2 : (1 : ℝ) / 20 ≤ |v + 1 / 5| := by
    have htri : |v| - 1 / 5 ≤ |v + 1 / 5| := by
      have := abs_sub_abs_le_abs_sub v (-(1 / 5 : ℝ))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), sub_neg_eq_add] at this; linarith
    linarith
  rw [KFun_eq_zero_of_abs_ge h0, KFun_eq_zero_of_abs_ge h1, KFun_eq_zero_of_abs_ge h2]
  ring

lemma HFun_pos_of_abs_lt {v : ℝ} (hv : |v| < (1 : ℝ) / 20) : 0 < HFun v := by
  unfold HFun
  have h1 : (1 : ℝ) / 20 ≤ |v - 1 / 5| := by
    have := abs_sub_abs_le_abs_sub (1 / 5 : ℝ) v
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_sub_comm] at this; linarith
  have h2 : (1 : ℝ) / 20 ≤ |v + 1 / 5| := by
    have := abs_sub_abs_le_abs_sub (1 / 5 : ℝ) (-v)
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), sub_neg_eq_add, add_comm] at this
    linarith
  rw [KFun_eq_zero_of_abs_ge h1, KFun_eq_zero_of_abs_ge h2]
  linarith [KFun_pos_of_abs_lt hv]

lemma HFun_lipschitz (v₁ v₂ : ℝ) : |HFun v₁ - HFun v₂| ≤ |v₁ - v₂| := by
  unfold HFun
  have h0 := KFun_lipschitz v₁ v₂
  have h1 := KFun_lipschitz (v₁ - 1 / 5) (v₂ - 1 / 5)
  have h2 := KFun_lipschitz (v₁ + 1 / 5) (v₂ + 1 / 5)
  rw [show (v₁ - 1 / 5) - (v₂ - 1 / 5) = v₁ - v₂ by ring] at h1
  rw [show (v₁ + 1 / 5) - (v₂ + 1 / 5) = v₁ - v₂ by ring] at h2
  have hdiff : ((1 / 2 : ℝ) * KFun v₁ - (1 / 4 : ℝ) * KFun (v₁ - 1 / 5) - (1 / 4 : ℝ) * KFun (v₁ + 1 / 5)) -
      ((1 / 2 : ℝ) * KFun v₂ - (1 / 4 : ℝ) * KFun (v₂ - 1 / 5) - (1 / 4 : ℝ) * KFun (v₂ + 1 / 5)) =
      (1 / 2 : ℝ) * (KFun v₁ - KFun v₂) - (1 / 4 : ℝ) * (KFun (v₁ - 1 / 5) - KFun (v₂ - 1 / 5)) -
        (1 / 4 : ℝ) * (KFun (v₁ + 1 / 5) - KFun (v₂ + 1 / 5)) := by ring
  rw [hdiff]
  have ha := abs_sub ((1 / 2 : ℝ) * (KFun v₁ - KFun v₂) - (1 / 4 : ℝ) * (KFun (v₁ - 1 / 5) - KFun (v₂ - 1 / 5)))
    ((1 / 4 : ℝ) * (KFun (v₁ + 1 / 5) - KFun (v₂ + 1 / 5)))
  have hb := abs_sub ((1 / 2 : ℝ) * (KFun v₁ - KFun v₂))
    ((1 / 4 : ℝ) * (KFun (v₁ - 1 / 5) - KFun (v₂ - 1 / 5)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hb
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hb ha
  linarith

lemma continuous_HFun : Continuous HFun := by
  unfold HFun
  exact ((continuous_const.mul continuous_KFun).sub
    (continuous_const.mul (continuous_KFun.comp (continuous_id.sub continuous_const)))).sub
    (continuous_const.mul (continuous_KFun.comp (continuous_id.add continuous_const)))

lemma continuous_phiFun (h : ℕ) (sgn : ℝ) : Continuous (phiFun h sgn) := by
  unfold phiFun
  exact (continuous_HFun.add (continuous_const.mul (continuous_HFun.comp (continuous_id.sub continuous_const)))).add
    (continuous_const.mul (continuous_HFun.comp (continuous_id.add continuous_const)))

lemma phiFun_even (h : ℕ) (sgn v : ℝ) : phiFun h sgn (-v) = phiFun h sgn v := by
  unfold phiFun
  rw [HFun_even v, show -v - (h : ℝ) = -(v + (h : ℝ)) by ring, HFun_even,
    show -v + (h : ℝ) = -(v - (h : ℝ)) by ring, HFun_even]
  ring

lemma phiFun_zero {h : ℕ} (hh : 1 ≤ h) (sgn : ℝ) : phiFun h sgn 0 = HFun 0 := by
  unfold phiFun
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h1 : HFun (0 - (h : ℝ)) = 0 := HFun_eq_zero_of_abs_ge (by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith)
  have h2 : HFun (0 + (h : ℝ)) = 0 := HFun_eq_zero_of_abs_ge (by rw [zero_add, abs_of_pos (by linarith)]; linarith)
  rw [h1, h2]; ring

lemma phiFun_eq_zero_of_abs_ge (h : ℕ) (sgn : ℝ) {v : ℝ} (hv : (h : ℝ) + 1 / 4 ≤ |v|) :
    phiFun h sgn v = 0 := by
  unfold phiFun
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have h0 : (1 : ℝ) / 4 ≤ |v| := by linarith
  have h1 : (1 : ℝ) / 4 ≤ |v - (h : ℝ)| := by
    have := abs_sub_abs_le_abs_sub v (h : ℝ)
    rw [show |(h : ℝ)| = (h : ℝ) from abs_of_nonneg hh0] at this; linarith
  have h2 : (1 : ℝ) / 4 ≤ |v + (h : ℝ)| := by
    have := abs_sub_abs_le_abs_sub v (-(h : ℝ))
    rw [abs_neg, show |(h : ℝ)| = (h : ℝ) from abs_of_nonneg hh0, sub_neg_eq_add] at this; linarith
  rw [HFun_eq_zero_of_abs_ge h0, HFun_eq_zero_of_abs_ge h1, HFun_eq_zero_of_abs_ge h2]
  ring

lemma hasCompactSupport_phiFun (h : ℕ) (sgn : ℝ) : HasCompactSupport (phiFun h sgn) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((h : ℝ) + 1 / 4)) (b := (h : ℝ) + 1 / 4)) ?_
  intro v hv
  by_contra hnot
  have habs : (h : ℝ) + 1 / 4 ≤ |v| := by
    rw [Set.mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) h])]; linarith
    · rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) h])]; linarith
  exact hv (phiFun_eq_zero_of_abs_ge h sgn habs)

lemma integrable_phiFun (h : ℕ) (sgn : ℝ) : Integrable (phiFun h sgn) :=
  (continuous_phiFun h sgn).integrable_of_hasCompactSupport (hasCompactSupport_phiFun h sgn)

lemma integral_Iio_zero_eq_Ioi_neg (f : ℝ → ℝ) :
    ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_neg_eq_self]
  congr 1; ext x
  by_cases hx : (0 : ℝ) < x
  · have hneg : -x < 0 := by linarith
    simp [Set.indicator_of_mem, hx, hneg]
  · have hneg : ¬(-x < 0) := by linarith
    simp [Set.indicator_of_notMem, hx, hneg]

lemma integral_phiFun_eq_zero {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    ∫ v : ℝ, phiFun h sgn v = 0 := by
  have hfg : 𝓕 (fun t : ℝ => (gFun h sgn t : ℂ)) = fun v : ℝ => (phiFun h sgn v : ℂ) := by
    ext v
    rw [Real.fourier_eq', ← fourier_gFun_eq h sgn v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  have hcontG : Continuous (fun t : ℝ => (gFun h sgn t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_gFun h sgn)
  have hinv := hcontG.fourierInv_fourier_eq
    (integrable_gFun (h := h) hsgn).ofReal (by rw [hfg]; exact (integrable_phiFun h sgn).ofReal)
  have h0 := congrFun hinv 0
  rw [hfg, Real.fourierInv_eq'] at h0
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    gFun_zero] at h0
  have hre := congrArg Complex.re h0
  have hphiC : Integrable (fun v : ℝ => (phiFun h sgn v : ℂ)) := (integrable_phiFun h sgn).ofReal
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hphiC] at hre
  simpa using hre

lemma integral_Ioi_phiFun_eq_zero {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    ∫ v in Set.Ioi (0 : ℝ), phiFun h sgn v = 0 := by
  have hint := integrable_phiFun h sgn
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hcompl : ∫ v in (Set.Ioi (0 : ℝ))ᶜ, phiFun h sgn v = ∫ v in Set.Ioi (0 : ℝ), phiFun h sgn v := by
    rw [Set.compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, integral_Iio_zero_eq_Ioi_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    exact phiFun_even h sgn v
  rw [hcompl, integral_phiFun_eq_zero hsgn] at hsplit
  linarith

lemma integral_Ioi_gFun_cos {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) (v : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * Real.cos (2 * Real.pi * v * t) =
      (1 / 2 : ℝ) * phiFun h sgn v := by
  have hintR : Integrable (fun t : ℝ => gFun h sgn t * Real.cos (2 * Real.pi * v * t)) := by
    have hcosC : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * v * t)) := by fun_prop
    refine (integrable_gFun (h := h) hsgn).mono'
      (((continuous_gFun h sgn).mul hcosC).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gFun_nonneg hsgn t)]
    calc gFun h sgn t * |Real.cos (2 * Real.pi * v * t)| ≤ gFun h sgn t * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (gFun_nonneg hsgn t)
      _ = gFun h sgn t := mul_one _
  have hfull : ∫ t : ℝ, gFun h sgn t * Real.cos (2 * Real.pi * v * t) = phiFun h sgn v := by
    have hre := congrArg Complex.re (fourier_gFun_eq h sgn v)
    simp only [Complex.ofReal_re] at hre
    rw [← hre]
    have hintC : Integrable (fun t : ℝ => (gFun h sgn t : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)) := by
      have hexpC : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * v * t * I)) := by fun_prop
      refine (integrable_gFun (h := h) hsgn).mono'
        (((Complex.continuous_ofReal.comp (continuous_gFun h sgn)).mul hexpC).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn t)]
      have hexp : ‖Complex.exp (-2 * Real.pi * v * t * I)‖ = 1 := by
        have : (-2 * Real.pi * v * t * I : ℂ) = ((-2 * Real.pi * v * t : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change _ = ((gFun h sgn t : ℂ) * Complex.exp (-2 * Real.pi * v * t * I)).re
    have hex : (-2 * Real.pi * v * t * I : ℂ) = ((-(2 * Real.pi * v * t) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, Complex.add_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero, mul_one, Real.cos_neg]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hintR
  have hcompl : ∫ t in (Set.Ioi (0 : ℝ))ᶜ, gFun h sgn t * Real.cos (2 * Real.pi * v * t) =
      ∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * Real.cos (2 * Real.pi * v * t) := by
    rw [Set.compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, integral_Iio_zero_eq_Ioi_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [gFun_even, mul_neg, Real.cos_neg]
  rw [hcompl, hfull] at hsplit
  linarith

lemma integral_Ioi_gFun_scaled_cos {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * Real.cos (2 * Real.pi * v * (t / T)) =
      (T / 2) * phiFun h sgn v := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u => gFun h sgn u * Real.cos (2 * Real.pi * v * u)) (0 : ℝ) (inv_pos.mpr hT)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  have heq : (fun t : ℝ => gFun h sgn (t / T) * Real.cos (2 * Real.pi * v * (t / T))) =
      fun t => gFun h sgn (T⁻¹ * t) * Real.cos (2 * Real.pi * v * (T⁻¹ * t)) := by
    ext t; simp [div_eq_inv_mul]
  rw [heq, hsub, integral_Ioi_gFun_cos hsgn v]
  ring

lemma aWeight_pos_of_mem {h : ℕ} (hh : 0 < h) {u : ℝ} (hu1 : 1 < u) (hu2 : u < kappaH h) :
    0 < aWeight h u := by
  unfold aWeight
  refine mul_pos (by norm_num) (HFun_pos_of_abs_lt ?_)
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hu0 : 0 < u := by linarith
  have hneg : (h : ℝ) / u - (h : ℝ) < 0 := by
    rw [sub_lt_zero, div_lt_iff₀ hu0]; nlinarith
  rw [abs_of_neg hneg]
  have h1 : (h : ℝ) - (h : ℝ) / u < (h : ℝ) - (h : ℝ) / kappaH h := by
    have : (h : ℝ) / kappaH h < (h : ℝ) / u :=
      div_lt_div_of_pos_left (by linarith) hu0 hu2
    linarith
  have h2 : (h : ℝ) - (h : ℝ) / kappaH h = (h : ℝ) / (25 * (h : ℝ) + 1) := by
    unfold kappaH
    have hden1 : 25 * (h : ℝ) ≠ 0 := by positivity
    have hden2 : 25 * (h : ℝ) + 1 ≠ 0 := by positivity
    have hden3 : 1 + 1 / (25 * (h : ℝ)) ≠ 0 := by positivity
    field_simp [hden1, hden2, hden3]; ring
  have h3 : (h : ℝ) / (25 * (h : ℝ) + 1) < 1 / 20 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

lemma aWeight_nonneg_of_mem {h : ℕ} (hh : 0 < h) {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ kappaH h) :
    0 ≤ aWeight h u := by
  unfold aWeight
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hu0 : 0 < u := by linarith
  have hle : |(h : ℝ) / u - (h : ℝ)| < 1 / 20 := by
    have hnonpos : (h : ℝ) / u - (h : ℝ) ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hu0]; nlinarith
    rw [abs_of_nonpos hnonpos]
    have h1 : (h : ℝ) - (h : ℝ) / u ≤ (h : ℝ) - (h : ℝ) / kappaH h := by
      have : (h : ℝ) / kappaH h ≤ (h : ℝ) / u :=
        div_le_div_of_nonneg_left (by linarith) hu0 hu2
      linarith
    have h2 : (h : ℝ) - (h : ℝ) / kappaH h = (h : ℝ) / (25 * (h : ℝ) + 1) := by
      unfold kappaH
      have hden1 : 25 * (h : ℝ) ≠ 0 := by positivity
      have hden2 : 25 * (h : ℝ) + 1 ≠ 0 := by positivity
      have hden3 : 1 + 1 / (25 * (h : ℝ)) ≠ 0 := by positivity
      field_simp [hden1, hden2, hden3]; ring
    have h3 : (h : ℝ) / (25 * (h : ℝ) + 1) < 1 / 20 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact mul_nonneg (by norm_num) (HFun_pos_of_abs_lt hle).le

lemma continuousOn_aWeight (h : ℕ) : ContinuousOn (aWeight h) (Set.Ioi 0) := by
  unfold aWeight
  refine continuousOn_const.mul (continuous_HFun.comp_continuousOn ?_)
  exact (continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx)).sub continuousOn_const

/-! #### Lemma 3.1: Gap separation for `I_±(x)` -/

private lemma log_one_add_ge {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 ≤ Real.log (1 + u) := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (1 + u)⁻¹)
  rw [Real.log_inv] at h1
  have h2 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
  rw [h2] at h1
  have h3 : u - u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ (by positivity)]
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
    linarith [show (u - u ^ 2) * (1 + u) = u - u ^ 3 by ring]
  linarith

/-- Support separation: for `x` large and `n, m ∈ (x, κ_h x)` with `n < m`,
`phiFun h sgn (x * log(m/n))` vanishes unless `m = n + h`, where it equals `(sgn/2) * HFun(x * log(1 + h/n) - h)`. -/
lemma phiFun_log_ratio_eq {h : ℕ} (hh : 0 < h) (sgn : ℝ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ n m : ℕ, x < (n : ℝ) → (n : ℝ) < kappaH h * x →
        x < (m : ℝ) → (m : ℝ) < kappaH h * x → n < m →
        phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ))) =
          if m = n + h then (sgn / 2) * HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)) else 0 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  refine ⟨max 2 (100 * ((h : ℝ) + 1) ^ 2), le_max_left _ _, fun x hx n m hn1 hn2 hm1 hm2 hnm => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx100 : 100 * ((h : ℝ) + 1) ^ 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith only [hx2]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hx0, hn1]
  set j : ℕ := m - n
  have hj1 : 1 ≤ j := Nat.sub_pos_of_lt hnm
  have hm_eq : (m : ℝ) = (n : ℝ) + (j : ℝ) := by
    have : m = n + j := (Nat.add_sub_cancel' hnm.le).symm
    exact_mod_cast this
  have hrat : (m : ℝ) / (n : ℝ) = 1 + (j : ℝ) / (n : ℝ) := by
    rw [hm_eq, add_div, div_self hn0.ne']
  set v : ℝ := x * Real.log (1 + (j : ℝ) / (n : ℝ))
  have hv_eq : x * Real.log ((m : ℝ) / (n : ℝ)) = v := by rw [hrat]
  rw [hv_eq]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hlog_ub : Real.log (1 + (j : ℝ) / (n : ℝ)) ≤ (j : ℝ) / (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (j : ℝ) / (n : ℝ))
    linarith only [this]
  have hv_ub : v < (j : ℝ) := by
    calc v ≤ x * ((j : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_ub hx0.le
      _ = (j : ℝ) * (x / (n : ℝ)) := by ring
      _ < (j : ℝ) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hn0).mpr hn1) hj_pos
      _ = (j : ℝ) := mul_one _
  have hv_gt_quarter : (1 : ℝ) / 4 < v := by
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hkh : kappaH h ≤ 2 := by
      unfold kappaH
      have : 1 / (25 * (h : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hhR]
      linarith only [this]
    have hrat_lb : (1 : ℝ) / (2 * x) < (j : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn0]
      nlinarith only [hn2, hkh, hj_ge1, hx0]
    have hlog_mono : Real.log (1 + 1 / (2 * x)) < Real.log (1 + (j : ℝ) / (n : ℝ)) :=
      Real.log_lt_log (by positivity) (by linarith only [hrat_lb])
    have hl1 : 1 / (2 * x) - (1 / (2 * x)) ^ 2 ≤ Real.log (1 + 1 / (2 * x)) :=
      log_one_add_ge (by positivity)
    have hxm : x * (1 / (2 * x) - (1 / (2 * x)) ^ 2) = 1 / 2 - 1 / (4 * x) := by
      field_simp [hx0.ne']; ring
    have h14 : 1 / 4 < 1 / 2 - 1 / (4 * x) := by
      have : 1 / (4 * x) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hx2]
      linarith only [this]
    have hmul := mul_lt_mul_of_pos_left hlog_mono hx0
    have hmul2 := mul_le_mul_of_nonneg_left hl1 hx0.le
    linarith only [hmul, hmul2, hxm, h14]
  have hv_nonneg : 0 ≤ v := by linarith only [hv_gt_quarter]
  have hv_H0 : HFun v = 0 := HFun_eq_zero_of_abs_ge (by rw [abs_of_nonneg hv_nonneg]; linarith only [hv_gt_quarter])
  have hv_Hp : HFun (v + (h : ℝ)) = 0 :=
    HFun_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith only [hv_nonneg, hhR])]; linarith only [hv_gt_quarter, hhR])
  split_ifs with hmh
  · have hjh : j = h := by omega
    subst hjh
    unfold phiFun
    rw [hv_H0, hv_Hp]
    ring
  · unfold phiFun
    rw [hv_H0, hv_Hp]
    have hj_ne : j ≠ h := by omega
    have hHm : HFun (v - (h : ℝ)) = 0 := by
      apply HFun_eq_zero_of_abs_ge
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hjle : (j : ℝ) ≤ (h : ℝ) - 1 := by
          have : j + 1 ≤ h := hlt
          have hcast : (j : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast this
          linarith only [hcast]
        rw [abs_of_neg (by linarith only [hv_ub, hjle])]; linarith only [hv_ub, hjle]
      · have hjge : (h : ℝ) + 1 ≤ (j : ℝ) := by
          have : h + 1 ≤ j := hgt
          exact_mod_cast this
        have hkh_pos : 0 < kappaH h := by unfold kappaH; positivity
        have hrat_lb : ((h : ℝ) + 1) / (kappaH h * x) < (j : ℝ) / (n : ℝ) := by
          have h1 : ((h : ℝ) + 1) / (kappaH h * x) ≤ (j : ℝ) / (kappaH h * x) :=
            div_le_div_of_nonneg_right hjge (mul_pos hkh_pos hx0).le
          have h2 : (j : ℝ) / (kappaH h * x) < (j : ℝ) / (n : ℝ) :=
            div_lt_div_of_pos_left hj_pos hn0 hn2
          linarith only [h1, h2]
        set u0 : ℝ := ((h : ℝ) + 1) / (kappaH h * x)
        have hu0_pos : 0 < u0 := div_pos (by linarith only [hhR]) (mul_pos hkh_pos hx0)
        have hlog_mono : Real.log (1 + u0) < Real.log (1 + (j : ℝ) / (n : ℝ)) :=
          Real.log_lt_log (by linarith only [hu0_pos]) (by linarith only [hrat_lb])
        have hl0 : u0 - u0 ^ 2 ≤ Real.log (1 + u0) := log_one_add_ge hu0_pos.le
        have hxu0 : x * u0 = ((h : ℝ) + 1) / kappaH h := by
          dsimp only [u0]; field_simp [hx0.ne', hkh_pos.ne']
        have hkh_ge1 : 1 ≤ kappaH h := by
          unfold kappaH
          have : 0 ≤ 1 / (25 * (h : ℝ)) := by positivity
          linarith only [this]
        have hxu0_sq : x * u0 ^ 2 ≤ 1 / 100 := by
          have h1 : x * u0 ^ 2 = ((h : ℝ) + 1) ^ 2 / (kappaH h ^ 2 * x) := by
            dsimp only [u0]; field_simp [hx0.ne', hkh_pos.ne']
          rw [h1, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hkh_pos) hx0) (by norm_num)]
          have hkh2 : 1 ≤ kappaH h ^ 2 := by nlinarith only [hkh_ge1]
          nlinarith only [hx100, hkh2, hx0]
        have hgap : (h : ℝ) + 1 / 2 ≤ ((h : ℝ) + 1) / kappaH h := by
          rw [le_div_iff₀ hkh_pos]
          have hprod : ((h : ℝ) + 1 / 2) * kappaH h =
              (h : ℝ) + 1 / 2 + 1 / 25 + 1 / (50 * (h : ℝ)) := by
            unfold kappaH
            have hh0 : (h : ℝ) ≠ 0 := by linarith only [hhR]
            field_simp [hh0]; ring
          rw [hprod]
          have h50 : 1 / (50 * (h : ℝ)) ≤ 1 / 50 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hhR]
          linarith only [h50]
        have hv_lb : (h : ℝ) + 1 / 4 < v := by
          have h1 := mul_lt_mul_of_pos_left hlog_mono hx0
          have h2 := mul_le_mul_of_nonneg_left hl0 hx0.le
          rw [mul_sub, hxu0] at h2
          linarith only [h1, h2, hxu0_sq, hgap]
        rw [abs_of_pos (by linarith only [hv_lb])]; linarith only [hv_lb]
    rw [hHm]; ring

end LeeRatiosPrimeCountEndpoint
