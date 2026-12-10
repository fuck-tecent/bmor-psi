import Mathlib
import Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter.DivisorArithmetic

open Complex MeasureTheory Set Filter Finset
open scoped Interval Topology

noncomputable section

namespace Hardy1916Divisor

private def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private lemma re_wave (x : ℝ) : (wave x).re = Real.cos x := by
  simp [wave, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private lemma hasDerivAt_wave {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => wave (f t)) ((d : ℂ) * Complex.I * wave (f x)) x := by
  simpa only [wave, Function.comp_def, mul_comm (Complex.exp _) _] using
    (Complex.hasDerivAt_exp _).comp x (hf.ofReal_comp.mul_const Complex.I)

private lemma oscillatory_bound
    {a b : ℝ} (hab : a ≤ b) {f f' k k' w : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hk : ∀ x ∈ Icc a b, HasDerivAt k (k' x) x)
    (hf' : ContinuousOn f' (Icc a b)) (hk' : ContinuousOn k' (Icc a b))
    (hk0 : ∀ x ∈ Icc a b, 0 ≤ k x)
    (hk'0 : ∀ x ∈ Icc a b, k' x ≤ 0)
    {σ : ℝ} (hσ : |σ| = 1)
    (hkw : ∀ x ∈ Icc a b, k x * f' x = σ * w x) :
    ‖∫ x in a..b, (w x : ℂ) * wave (f x)‖ ≤ 2 * k a := by
  have hck : ContinuousOn (fun x => (k x : ℂ)) (Icc a b) :=
    fun x hx => (hk x hx).ofReal_comp.continuousAt.continuousWithinAt
  have hcf : ContinuousOn (fun x => wave (f x)) (Icc a b) :=
    fun x hx => (hasDerivAt_wave (hf x hx)).continuousAt.continuousWithinAt
  have hdk : ContinuousOn (fun x => (k' x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hk'
  have hdf : ContinuousOn (fun x => (f' x : ℂ) * Complex.I * wave (f x)) (Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn hf').mul continuousOn_const).mul hcf
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (by simpa only [uIcc_of_le hab] using hck)
    (by simpa only [uIcc_of_le hab] using hcf)
    (fun x hx => (hk x (Ioo_subset_Icc_self (by simpa [min_eq_left hab, max_eq_right hab] using hx))).ofReal_comp)
    (fun x hx => hasDerivAt_wave (hf x (Ioo_subset_Icc_self (by simpa [min_eq_left hab, max_eq_right hab] using hx))))
    (by simpa only [uIcc_of_le hab] using (show IntervalIntegrable (fun x => (k' x : ℂ)) volume a b from
      (by simpa only [uIcc_of_le hab] using hdk : ContinuousOn (fun x => (k' x : ℂ)) [[a, b]]).intervalIntegrable))
    ((by simpa only [uIcc_of_le hab] using hdf :
      ContinuousOn (fun x => (f' x : ℂ) * Complex.I * wave (f x)) [[a, b]]).intervalIntegrable)
  have habs : ∀ x ∈ Icc a b, ‖(k' x : ℂ) * wave (f x)‖ = -(k' x) := by
    intro x hx
    rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hk'0 x hx)]
  have hbound : ‖∫ x in a..b, (k' x : ℂ) * wave (f x)‖ ≤ k a - k b := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact habs),
      intervalIntegral.integral_neg]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := k) (f' := k') (by simpa only [uIcc_of_le hab] using hk)
      ((by simpa only [uIcc_of_le hab] using hk' : ContinuousOn k' [[a, b]]).intervalIntegrable)
    rw [he]
    ring
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have he : ∫ x in a..b, (k x : ℂ) * ((f' x : ℂ) * Complex.I * wave (f x)) =
      (σ : ℂ) * Complex.I * (∫ x in a..b, (w x : ℂ) * wave (f x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    change (k x : ℂ) * ((f' x : ℂ) * Complex.I * wave (f x)) =
      (σ : ℂ) * Complex.I * ((w x : ℂ) * wave (f x))
    have hxc : (k x : ℂ) * (f' x : ℂ) = (σ : ℂ) * (w x : ℂ) := by exact_mod_cast hkw x hx
    linear_combination Complex.I * wave (f x) * hxc
  rw [he] at hparts
  calc
    _ = ‖((σ : ℂ) * Complex.I) * (∫ x in a..b, (w x : ℂ) * wave (f x))‖ := by
      simp [hσ, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(k b : ℂ) * wave (f b) - (k a : ℂ) * wave (f a) -
          ∫ x in a..b, (k' x : ℂ) * wave (f x)‖ := by rw [hparts]
    _ ≤ ‖(k b : ℂ) * wave (f b)‖ + ‖(k a : ℂ) * wave (f a)‖ +
          ‖∫ x in a..b, (k' x : ℂ) * wave (f x)‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 2 * k a := by
      rw [norm_mul, norm_mul, norm_wave, norm_wave, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk0 b hb),
        abs_of_nonneg (hk0 a ha)]
      linarith

private lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

private def quadratic (n : ℝ) (m : ℤ) (x : ℝ) : ℝ :=
  2 * Real.pi * ((m : ℝ) * x ^ 2 / n - 2 * x)

private def quadIntegral (n T : ℝ) (m : ℤ) : ℂ :=
  ∫ x in n..T, ((n / x : ℝ) : ℂ) * wave (quadratic n m x)

private lemma quad_bound {n T : ℝ} (hn : 0 < n) (hnT : n ≤ T) {m : ℤ} (hm : m ≠ 1) :
    ‖quadIntegral n T m‖ ≤ 1 / (2 * Real.pi) := by
  let σ : ℝ := if m ≤ 0 then -1 else 1
  let f := quadratic n m
  let d (x : ℝ) := 4 * Real.pi * ((m : ℝ) * x / n - 1)
  let w (x : ℝ) := n / x
  let D (x : ℝ) := σ * d x
  let D' := σ * (4 * Real.pi * ((m : ℝ) / n))
  let k (x : ℝ) := w x / D x
  let k' (x : ℝ) := (-n / x ^ 2 * D x - w x * D') / (D x) ^ 2
  have hσ : |σ| = 1 := by dsimp [σ]; split <;> norm_num
  have hσsq : σ * σ = 1 := by dsimp [σ]; split <;> norm_num
  have hD' : 0 ≤ D' := by
    dsimp [D', σ]
    split_ifs with h
    · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast h
      have hp : 0 ≤ (4 : ℝ) * Real.pi := by positivity
      linarith only [mul_nonpos_of_nonneg_of_nonpos hp (div_nonpos_of_nonpos_of_nonneg hm' hn.le)]
    · have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast (not_le.mp h).le
      positivity
  have hD (x : ℝ) (hx : x ∈ Icc n T) : 4 * Real.pi ≤ D x := by
    have hxx : 0 < x := hn.trans_le hx.1
    have hxn : 1 ≤ x / n := (one_le_div hn).2 hx.1
    dsimp [D, d, σ]
    split_ifs with h
    · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast h
      have hmd : (m : ℝ) * x / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm' hxx.le) hn.le
      have hp : 0 ≤ (4 : ℝ) * Real.pi := by positivity
      linarith only [mul_nonpos_of_nonneg_of_nonpos hp hmd]
    · have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
      have hmx : 2 ≤ (m : ℝ) * x / n := by
        rw [mul_div_assoc]
        nlinarith only [hxn, hm', mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hxn)]
      have hp : 0 ≤ (4 : ℝ) * Real.pi := by positivity
      linarith only [mul_le_mul_of_nonneg_left hmx hp]
  have hp : (0 : ℝ) < 4 * Real.pi := by positivity
  have hDp (x : ℝ) (hx : x ∈ Icc n T) : 0 < D x := hp.trans_le (hD x hx)
  have hDh (x : ℝ) : HasDerivAt D D' x := by
    convert ((((((hasDerivAt_id x).const_mul (m : ℝ)).div_const n).sub_const 1).const_mul
      (4 * Real.pi)).const_mul σ) using 1
    · ext y; simp [D, d, mul_div_assoc]
    · simp [D']
  have hwh (x : ℝ) (hx : x ∈ Icc n T) : HasDerivAt w (-n / x ^ 2) x := by
    convert (hasDerivAt_const x n).div (hasDerivAt_id x) (hn.trans_le hx.1).ne' using 1
    · rfl
    · simp
  have hkh (x : ℝ) (hx : x ∈ Icc n T) : HasDerivAt k (k' x) x :=
    (hwh x hx).div (hDh x) (hDp x hx).ne'
  have hfh (x : ℝ) : HasDerivAt f (d x) x := by
    convert ((((((hasDerivAt_id x).pow 2).const_mul (m : ℝ)).div_const n).sub
      ((hasDerivAt_id x).const_mul 2)).const_mul (2 * Real.pi)) using 1
    · ext y; simp [f, quadratic]
    · simp [d]; ring
  have hkc : ContinuousOn k' (Icc n T) := by
    have hxne : ∀ x ∈ Icc n T, x ≠ 0 := fun x hx => (hn.trans_le hx.1).ne'
    have hwc : ContinuousOn w (Icc n T) := continuousOn_const.div continuousOn_id hxne
    have hDc : ContinuousOn D (Icc n T) := fun x _ => (hDh x).continuousAt.continuousWithinAt
    exact ((((continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero _ (hxne x hx))).mul hDc).sub (hwc.mul continuousOn_const)).div
        (hDc.pow 2) (fun x hx => pow_ne_zero _ (hDp x hx).ne'))
  have hw0 (x : ℝ) (hx : x ∈ Icc n T) : 0 ≤ w x := div_nonneg hn.le (hn.trans_le hx.1).le
  have hk0 (x : ℝ) (hx : x ∈ Icc n T) : 0 ≤ k x := div_nonneg (hw0 x hx) (hDp x hx).le
  have hk'0 (x : ℝ) (hx : x ∈ Icc n T) : k' x ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (sq_nonneg _)) (hDp x hx).le).trans
          (mul_nonneg (hw0 x hx) hD'))) (sq_nonneg _)
  have hkw (x : ℝ) (hx : x ∈ Icc n T) : k x * d x = σ * w x := by
    dsimp only [k]
    rw [div_mul_eq_mul_div, div_eq_iff (hDp x hx).ne']
    change w x * d x = σ * w x * (σ * d x)
    rw [show σ * w x * (σ * d x) = (σ * σ) * (w x * d x) by ring, hσsq, one_mul]
  have hdc : ContinuousOn d (Icc n T) := by dsimp [d]; fun_prop
  refine (oscillatory_bound hnT (fun x _ => hfh x) hkh hdc hkc hk0 hk'0 hσ hkw).trans ?_
  have hDn := hD n (show n ∈ Icc n T from ⟨le_rfl, hnT⟩)
  have hkbound : k n ≤ 1 / (4 * Real.pi) := by
    dsimp only [k, w]
    rw [div_self hn.ne']
    exact one_div_le_one_div_of_le hp hDn
  linarith only [hkbound, show (2 : ℝ) * (1 / (4 * Real.pi)) = 1 / (2 * Real.pi) by ring]


private def fresnel (A a b : ℝ) : ℂ :=
  ∫ x in a..b, ((A / (A + x) : ℝ) : ℂ) * wave (2 * Real.pi * x ^ 2)

private lemma fresnel_tail {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) :
    ‖fresnel A a b‖ ≤ 1 / (2 * Real.pi * a) := by
  let f (x : ℝ) := 2 * Real.pi * x ^ 2
  let d (x : ℝ) := 4 * Real.pi * x
  let w (x : ℝ) := A / (A + x)
  let D (x : ℝ) := (A + x) * d x
  let k (x : ℝ) := A / D x
  let D' (x : ℝ) := d x + (A + x) * (4 * Real.pi)
  let k' (x : ℝ) := -(A * D' x) / (D x) ^ 2
  have hDp (x : ℝ) (hx : x ∈ Icc a b) : 0 < D x := by
    have hx0 := ha.trans_le hx.1
    dsimp [D, d]
    positivity
  have hDh (x : ℝ) : HasDerivAt D (D' x) x := by
    convert ((hasDerivAt_id x).const_add A).mul ((hasDerivAt_id x).const_mul (4 * Real.pi)) using 1
    · rfl
    · simp [D', d]
  have hkh (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt k (k' x) x := by
    convert (hasDerivAt_const x A).div (hDh x) (hDp x hx).ne' using 1
    simp [k']
  have hfh (x : ℝ) : HasDerivAt f (d x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (2 * Real.pi) using 1
    · rfl
    · norm_num [d]; ring
  have hDc : Continuous D := by dsimp [D, d]; fun_prop
  have hD'c : Continuous D' := by dsimp [D', d]; fun_prop
  have hkc : ContinuousOn k' (Icc a b) :=
    ((continuousOn_const.mul hD'c.continuousOn).neg).div
      (hDc.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hDp x hx).ne')
  have hw0 (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ w x := by
    have hx0 := ha.trans_le hx.1
    dsimp [w]
    positivity
  have hk0 (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ k x := div_nonneg hA.le (hDp x hx).le
  have hk'0 (x : ℝ) (hx : x ∈ Icc a b) : k' x ≤ 0 := by
    have hx0 := ha.trans_le hx.1
    have hD'0 : 0 ≤ D' x := by dsimp [D', d]; positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hA.le hD'0)) (sq_nonneg _)
  have hkw (x : ℝ) (hx : x ∈ Icc a b) : k x * d x = 1 * w x := by
    have hx0 := ha.trans_le hx.1
    have hdx : 0 < d x := by dsimp [d]; positivity
    have hAx : 0 < A + x := by positivity
    dsimp only [k, w, D]
    rw [one_mul]
    field_simp
  have hdc : ContinuousOn d (Icc a b) := by dsimp [d]; fun_prop
  refine (oscillatory_bound hab (fun x _ => hfh x) hkh hdc hkc hk0 hk'0 (abs_one) hkw).trans ?_
  have hDa := hDp a (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  have hposa : 0 < 2 * Real.pi * a := by positivity
  rw [le_div_iff₀ hposa]
  dsimp only [k, D, d] at *
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_one hDa]
  have h := mul_nonneg ha.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg Real.pi_pos.le ha.le))
  nlinarith only [h]

private lemma fresnel_cont (A : ℝ) (hA : 0 < A) {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => ((A / (A + x) : ℝ) : ℂ) * wave (2 * Real.pi * x ^ 2)) (Icc a b) := by
  have hw : ContinuousOn (fun x : ℝ => A / (A + x)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (add_pos_of_pos_of_nonneg hA (ha.trans hx.1)).ne')
  refine (Complex.continuous_ofReal.comp_continuousOn hw).mul ?_
  dsimp [wave]
  fun_prop

private lemma fresnel_add {A a b c : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    fresnel A a b + fresnel A b c = fresnel A a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((fresnel_cont A hA ha hab).intervalIntegrable_of_Icc hab)
    ((fresnel_cont A hA (ha.trans hab) hbc).intervalIntegrable_of_Icc hbc)

private lemma fresnel_small {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hR' : R ≤ 1 / 2) :
    0 ≤ (fresnel A 0 R).re := by
  let p := fun x : ℝ => ((A / (A + x) : ℝ) : ℂ) * wave (2 * Real.pi * x ^ 2)
  have hcp : ContinuousOn p (Icc 0 R) := fresnel_cont A hA le_rfl hR
  have hpre : ContinuousOn (fun x => (p x).re) (Icc 0 R) :=
    Complex.continuous_re.comp_continuousOn hcp
  change 0 ≤ (∫ x in (0 : ℝ)..R, p x).re
  have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcp.intervalIntegrable_of_Icc hR)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  apply intervalIntegral.integral_nonneg hR
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hxp : x ≤ 1 / 2 := hx.2.trans hR'
  have hangle0 : 0 ≤ 2 * Real.pi * x ^ 2 := by positivity
  have hangle : 2 * Real.pi * x ^ 2 ≤ Real.pi / 2 := by
    have hs : x ^ 2 ≤ 1 / 4 := by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hxp), hxp]
    nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hangle0, Real.pi_pos], hangle⟩
  simpa only [p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_wave] using
    mul_nonneg (div_nonneg hA.le (add_nonneg hA.le hx0)) hc

private lemma fresnel_first {A : ℝ} (hA : 0 < A) :
    A / (A + 1 / 2) / 3 ≤ (fresnel A 0 (1 / 2)).re := by
  let p := fun x : ℝ => ((A / (A + x) : ℝ) : ℂ) * wave (2 * Real.pi * x ^ 2)
  let q := fun x : ℝ => A / (A + 1 / 2) * (1 - 4 * x ^ 2)
  have hR : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcp : ContinuousOn p (Icc 0 (1 / 2)) := fresnel_cont A hA le_rfl hR
  have hpre : ContinuousOn (fun x => (p x).re) (Icc 0 (1 / 2)) :=
    Complex.continuous_re.comp_continuousOn hcp
  have hcq : Continuous q := by dsimp [q]; fun_prop
  have hint : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), q x = A / (A + 1 / 2) / 3 := by
    dsimp only [q]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    norm_num [integral_pow]
    ring
  rw [← hint]
  change _ ≤ (∫ x in (0 : ℝ)..(1 / 2 : ℝ), p x).re
  have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcp.intervalIntegrable_of_Icc hR)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine intervalIntegral.integral_mono_on hR (hcq.intervalIntegrable _ _)
    (hpre.intervalIntegrable_of_Icc hR) ?_
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hxp : x ≤ 1 / 2 := hx.2
  have hangle0 : 0 ≤ Real.pi / 2 - 2 * Real.pi * x ^ 2 := by
    have hs : x ^ 2 ≤ 1 / 4 := by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hxp), hxp]
    nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hangle : Real.pi / 2 - 2 * Real.pi * x ^ 2 ≤ Real.pi / 2 := sub_le_self _ (by positivity)
  have hc := Real.mul_le_sin hangle0 hangle
  rw [Real.sin_pi_div_two_sub, show 2 / Real.pi * (Real.pi / 2 - 2 * Real.pi * x ^ 2) =
    1 - 4 * x ^ 2 by field_simp; ring] at hc
  have hc0 : 0 ≤ 1 - 4 * x ^ 2 := by
    nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hxp), hxp]
  have hw : A / (A + 1 / 2) ≤ A / (A + x) :=
    div_le_div_of_nonneg_left hA.le (by positivity) (by linarith only [hxp])
  have hh := mul_le_mul hw hc hc0 (div_nonneg hA.le (add_nonneg hA.le hx0))
  simpa only [q, p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_wave] using hh

private lemma fresnel_large {A R : ℝ} (hA : 0 < A) (hR : 1 / 2 ≤ R) :
    A / (A + 1 / 2) / 3 - 1 / Real.pi ≤ (fresnel A 0 R).re := by
  have hs := fresnel_add hA (a := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) hR
  have htail := fresnel_tail hA (by norm_num : (0 : ℝ) < 1 / 2) hR
  have hr : -(1 / Real.pi) ≤ (fresnel A (1 / 2) R).re := by
    have h := Complex.abs_re_le_norm (fresnel A (1 / 2) R)
    have he : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
    rw [he] at htail
    linarith only [neg_abs_le (fresnel A (1 / 2) R).re, h, htail]
  rw [← hs, Complex.add_re]
  linarith only [hr, fresnel_first hA]


private lemma resonant_formula {n : ℕ} (hn : 0 < n) (T : ℝ) :
    quadIntegral n T 1 =
      (Real.sqrt (n : ℝ) : ℂ) *
        fresnel (Real.sqrt (n : ℝ)) 0 ((T - n) / Real.sqrt (n : ℝ)) := by
  let A := Real.sqrt (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < A := Real.sqrt_pos.mpr hn'
  have hA2 : A ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
  let p (x : ℝ) := (((n : ℝ) / x : ℝ) : ℂ) * wave (quadratic n 1 x)
  let R := (T - n) / A
  have hend : (n : ℝ) + A * R = T := by dsimp [R]; field_simp; ring
  have hc := intervalIntegral.integral_comp_add_mul (a := 0) (b := R) p hA.ne' (n : ℝ)
  rw [mul_zero, add_zero, hend] at hc
  have hphase (x : ℝ) : quadratic n 1 ((n : ℝ) + A * x) =
      2 * Real.pi * x ^ 2 - 2 * Real.pi * n := by
    dsimp only [quadratic]
    push_cast
    field_simp
    linear_combination x ^ 2 * hA2
  have hper : wave (-(2 * Real.pi * n)) = 1 := by
    rw [wave]
    push_cast
    rw [show -(2 * (Real.pi : ℂ) * n) * I = -((n : ℂ) * (2 * (Real.pi : ℂ) * I)) by ring,
      Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  have hfun (x : ℝ) : p ((n : ℝ) + A * x) =
      ((A / (A + x) : ℝ) : ℂ) * wave (2 * Real.pi * x ^ 2) := by
    dsimp only [p]
    simp only [hphase, sub_eq_add_neg, wave_add, hper, mul_one]
    congr 2
    rw [← hA2, show A ^ 2 + A * x = A * (A + x) by ring, pow_two,
      mul_div_mul_left _ _ hA.ne']
  simp_rw [hfun] at hc
  change (fresnel A 0 R) = A⁻¹ • quadIntegral n T 1 at hc
  rw [hc, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr hA.ne'), one_mul]

private lemma resonant_positive {n : ℕ} {T : ℝ} (hn : 10000 ≤ n) (hnT : (n : ℝ) ≤ T) :
    0 ≤ (quadIntegral n T 1).re ∧
      ((n : ℝ) + Real.sqrt (n : ℝ) / 2 ≤ T →
        Real.sqrt (n : ℝ) / 100 ≤ (quadIntegral n T 1).re) := by
  have hn0 : 0 < n := by omega
  let A := Real.sqrt (n : ℝ)
  have hA : 100 ≤ A := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact hn)
  have hA0 : 0 < A := by linarith only [hA]
  let R := (T - n) / A
  have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr hnT) hA0.le
  have hre : (quadIntegral n T 1).re = A * (fresnel A 0 R).re := by
    rw [resonant_formula hn0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, A, R]
  have hgood (hR' : 1 / 2 ≤ R) : 1 / 100 ≤ (fresnel A 0 R).re := by
    refine le_trans ?_ (fresnel_large hA0 hR')
    have hAi : (100 : ℝ) / (100 + 1 / 2) ≤ A / (A + 1 / 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100 + 1 / 2) (by positivity : 0 < A + 1 / 2)]
      linarith only [hA]
    have hip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3.14)
      Real.pi_gt_d2.le
    norm_num at hip hAi ⊢
    linarith only [hip, hAi]
  constructor
  · rw [hre]
    apply mul_nonneg hA0.le
    rcases le_total R (1 / 2) with h | h
    · exact fresnel_small hA0 hR h
    · exact (by norm_num : (0 : ℝ) ≤ 1 / 100).trans (hgood h)
  · intro h
    have hR' : 1 / 2 ≤ R := by
      apply (le_div_iff₀ hA0).mpr
      change 1 / 2 * A ≤ T - n
      change (n : ℝ) + A / 2 ≤ T at h
      linarith only [h]
    rw [hre]
    have := mul_le_mul_of_nonneg_left (hgood hR') hA0.le
    linarith only [this]


private def bernoulliPrimitive (x : ℝ) : ℝ :=
  ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2

private def bernoulliCoeff (m : ℤ) : ℂ :=
  -1 / (2 * (Real.pi : ℂ) * I) ^ 2 * (1 / (m : ℂ) ^ 2)

private lemma coeff_summable : Summable (fun m : ℤ => ‖bernoulliCoeff m‖) := by
  simp only [bernoulliCoeff, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_intCast, sq_abs]
  simpa [Real.norm_eq_abs, one_div] using (Real.summable_one_div_int_pow.mpr (show 1 < 2 by decide)).mul_left
    ((‖2 * (Real.pi : ℂ) * I‖ ^ 2)⁻¹)

private lemma coeff_one : bernoulliCoeff 1 = (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [bernoulliCoeff]
  push_cast
  simp only [one_pow, div_one, mul_one]
  rw [mul_pow, mul_pow, Complex.I_sq]
  ring

private lemma wave_fourier (m : ℤ) (x : ℝ) :
    fourier m (x : AddCircle (1 : ℝ)) = wave (2 * Real.pi * m * x) := by
  rw [fourier_coe_apply, wave]
  push_cast
  congr 1
  ring

private lemma bernoulli_series (x : ℝ) :
    HasSum (fun m : ℤ => bernoulliCoeff m * wave (2 * Real.pi * m * x))
      (bernoulliPrimitive x : ℂ) := by
  let t := Int.fract x
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2)
    (by decide) ht).mul_left (-1 / (2 * (Real.pi : ℂ) * I) ^ 2)
  have hcoe : (t : AddCircle (1 : ℝ)) = x := AddCircle.coe_fract x
  simp_rw [hcoe, wave_fourier, ← mul_assoc] at h
  change HasSum (fun m : ℤ => bernoulliCoeff m * wave (2 * Real.pi * m * x)) _ at h
  convert h using 1
  rw [bernoulliFun_two]
  dsimp [bernoulliPrimitive, t]
  push_cast
  norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private lemma quad_cont {n T : ℝ} (hn : 0 < n) (m : ℤ) :
    ContinuousOn (fun x => ((n / x : ℝ) : ℂ) * wave (quadratic n m x)) (Icc n T) := by
  have hw : ContinuousOn (fun x => n / x) (Icc n T) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hn.trans_le hx.1).ne')
  refine (Complex.continuous_ofReal.comp_continuousOn hw).mul ?_
  dsimp [wave, quadratic]
  fun_prop

private def weightedPrimitive (n T : ℝ) : ℂ :=
  ∫ x in n..T, ((n / x : ℝ) : ℂ) * (bernoulliPrimitive (x ^ 2 / n) : ℂ) *
    wave (-4 * Real.pi * x)

private lemma weighted_primitive_series {n T : ℝ} (hn : 0 < n) (hnT : n ≤ T) :
    weightedPrimitive n T = ∑' m : ℤ, bernoulliCoeff m * quadIntegral n T m := by
  let f (m : ℤ) (x : ℝ) := bernoulliCoeff m * (((n / x : ℝ) : ℂ) * wave (quadratic n m x))
  have hfi (m : ℤ) : IntervalIntegrable (f m) volume n T :=
    (quad_cont hn m).intervalIntegrable_of_Icc hnT |>.const_mul _
  have hfI (m : ℤ) : IntegrableOn (f m) (Ioc n T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hnT).mp (hfi m)
  have hfb (m : ℤ) :
      ∫ x in Ioc n T, ‖f m x‖ ≤ (T - n) * ‖bernoulliCoeff m‖ := by
    rw [← intervalIntegral.integral_of_le hnT]
    refine (intervalIntegral.integral_mono_on hnT (hfi m).norm (intervalIntegrable_const (c := ‖bernoulliCoeff m‖)) ?_).trans_eq ?_
    · intro x hx
      have hx0 := hn.trans_le hx.1
      have hw1 : n / x ≤ 1 := (div_le_one hx0).mpr hx.1
      have hw0 : 0 ≤ n / x := div_nonneg hn.le hx0.le
      simp only [f, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      exact mul_le_of_le_one_right (norm_nonneg _) hw1
    · simp
  have hsum : Summable (fun m : ℤ => ∫ x in Ioc n T, ‖f m x‖) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hfb
      (coeff_summable.mul_left _)
  have hs (x : ℝ) :
      HasSum (fun m => f m x)
        (((n / x : ℝ) : ℂ) * (bernoulliPrimitive (x ^ 2 / n) : ℂ) * wave (-4 * Real.pi * x)) := by
    convert (((bernoulli_series (x ^ 2 / n)).mul_left (((n / x : ℝ) : ℂ))).mul_right
      (wave (-4 * Real.pi * x))) using 1
    funext m
    dsimp [f]
    rw [show quadratic n m x = 2 * Real.pi * m * (x ^ 2 / n) + (-4 * Real.pi * x) by
      dsimp [quadratic]; ring, wave_add]
    ring
  rw [weightedPrimitive, intervalIntegral.integral_of_le hnT]
  simp_rw [← fun x => (hs x).tsum_eq]
  rw [← integral_tsum_of_summable_integral_norm hfI hsum]
  congr 1
  funext m
  simp only [← intervalIntegral.integral_of_le hnT, f, intervalIntegral.integral_const_mul, quadIntegral]

private lemma weighted_primitive_error {n T : ℝ} (hn : 0 < n) (hnT : n ≤ T) :
    ‖weightedPrimitive n T - bernoulliCoeff 1 * quadIntegral n T 1‖ ≤
      (1 / (2 * Real.pi)) * ∑' m : ℤ, ‖bernoulliCoeff m‖ := by
  let g (m : ℤ) := bernoulliCoeff m * quadIntegral n T m
  let v (m : ℤ) := if m = 1 then 0 else g m
  have hvb (m : ℤ) : ‖v m‖ ≤ (1 / (2 * Real.pi)) * ‖bernoulliCoeff m‖ := by
    by_cases hm : m = 1
    · simp only [v, hm, ite_true, norm_zero]
      positivity
    · simp only [v, hm, ite_false, g, norm_mul]
      rw [mul_comm (1 / (2 * Real.pi))]
      exact mul_le_mul_of_nonneg_left (quad_bound hn hnT hm) (norm_nonneg _)
  have hvs : Summable (fun m => ‖v m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hvb (coeff_summable.mul_left _)
  have hvg : g = fun m => (if m = 1 then g 1 else 0) + v m := by
    funext m
    by_cases hm : m = 1 <;> simp [v, hm]
  rw [weighted_primitive_series hn hnT]
  change ‖(∑' m : ℤ, g m) - g 1‖ ≤ _
  have hg : (∑' m : ℤ, g m) = g 1 + ∑' m : ℤ, v m := by
    rw [hvg, Summable.tsum_add (hasSum_ite_eq (1 : ℤ) (g 1)).summable hvs.of_norm,
      tsum_ite_eq]
    simp [v]
  rw [hg, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hvs).trans ?_
  rw [← tsum_mul_left]
  exact hvs.tsum_le_tsum hvb (coeff_summable.mul_left _)


private lemma quad_norm_trivial {n T : ℝ} (hn : 0 < n) (hnT : n ≤ T) (m : ℤ) :
    ‖quadIntegral n T m‖ ≤ T - n := by
  have hf : ∀ x ∈ Ι n T, ‖((n / x : ℝ) : ℂ) * wave (quadratic n m x)‖ ≤ 1 := by
    rw [uIoc_of_le hnT]
    intro x hx
    have hx0 : 0 < x := hn.trans hx.1
    simp only [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hn.le hx0.le)]
    exact (div_le_one hx0).2 hx.1.le
  simpa only [quadIntegral, one_mul, abs_of_nonneg (sub_nonneg.mpr hnT)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hf

private lemma resonant_sum {T : ℕ} (hT : 40000 ≤ T) :
    (T : ℝ) * Real.sqrt (T : ℝ) / 1200 - 10000 * (T : ℝ) ≤
      (∑ n ∈ Finset.Icc 1 T, quadIntegral n T 1).re := by
  let J := Finset.Icc (T / 4) (T / 2)
  let J₀ := Finset.Icc 1 9999
  let C := Real.sqrt (T : ℝ) / 300
  let f (n : ℕ) := (quadIntegral n T 1).re
  have hJ : J ⊆ Finset.Icc 1 T := by
    intro n hn
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hJ₀ : J₀ ⊆ Finset.Icc 1 T := by
    intro n hn
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  have hmain (n : ℕ) (hn : n ∈ J) : C ≤ f n := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
    have hn₀ : 10000 ≤ n := by omega
    have hnT : (n : ℝ) ≤ T := by exact_mod_cast (show n ≤ T by omega)
    have htr : 2 * (n : ℝ) ≤ T := by exact_mod_cast (show 2 * n ≤ T by omega)
    have hs : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ n by omega)))
    have hf := (resonant_positive hn₀ hnT).2 (by linarith only [htr, hs, Nat.cast_nonneg (α := ℝ) n])
    refine le_trans ?_ hf
    have ht : (T : ℝ) ≤ 9 * n := by exact_mod_cast (show T ≤ 9 * n by omega)
    have hh := Real.sqrt_le_sqrt ht
    have hs9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hs9] at hh
    dsimp only [C]
    linarith only [hh]
  have hrow (n : ℕ) (hn : n ∈ Finset.Icc 1 T) :
      (if n ∈ J then C else 0) - (if n ∈ J₀ then (T : ℝ) else 0) ≤ f n := by
    obtain ⟨hn0, hnT⟩ := Finset.mem_Icc.mp hn
    have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    by_cases hnj : n ∈ J
    · have hn₀ : n ∉ J₀ := by
        intro hnj₀
        have h₁ := (Finset.mem_Icc.mp hnj).1
        have h₂ := (Finset.mem_Icc.mp hnj₀).2
        omega
      simpa [hnj, hn₀] using hmain n hnj
    · by_cases hnj₀ : n ∈ J₀
      · simp only [hnj, hnj₀, ite_false, ite_true, zero_sub]
        have hh := (Complex.abs_re_le_norm (quadIntegral n T 1)).trans (quad_norm_trivial hn0' hnT' 1)
        linarith only [hh, neg_abs_le (quadIntegral n T 1).re, hn0'.le]
      · simp only [hnj, hnj₀, ite_false, sub_zero]
        have hn10000 : 10000 ≤ n := by
          by_contra h
          exact hnj₀ (Finset.mem_Icc.mpr ⟨hn0, by omega⟩)
        exact (resonant_positive hn10000 hnT').1
  have hsum := Finset.sum_le_sum hrow
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have hfilter {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 T) :
      (Finset.Icc 1 T).filter (fun n => n ∈ U) = U := by
    ext n
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩
  rw [hfilter hJ, hfilter hJ₀] at hsum
  have hc : (T : ℝ) / 4 ≤ J.card := by
    have hnat : T ≤ 4 * J.card := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    have hh : (T : ℝ) ≤ 4 * (J.card : ℝ) := by exact_mod_cast hnat
    linarith only [hh]
  have hc₀ : (J₀.card : ℝ) ≤ 10000 := by norm_num [J₀, Nat.card_Icc]
  rw [Complex.re_sum]
  change _ ≤ ∑ n ∈ Finset.Icc 1 T, f n
  refine le_trans ?_ hsum
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ C by dsimp [C]; positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc₀ (Nat.cast_nonneg (α := ℝ) T)
  dsimp only [C] at *
  linarith only [h₁, h₂]


private def sawTerm (n u : ℝ) : ℂ :=
  (saw (u ^ 2 / n) : ℂ) * wave (-4 * Real.pi * u)

private def sawTermIntegral (n T : ℝ) : ℂ :=
  ∫ u in n..T, sawTerm n u

private lemma sawTerm_measurable (n : ℝ) : Measurable (sawTerm n) := by
  have hs : Measurable saw := by unfold saw; exact measurable_fract.sub measurable_const
  have hpow : Measurable (fun u : ℝ => u ^ 2 / n) := by fun_prop
  have hw : Measurable (fun u : ℝ => wave (-4 * Real.pi * u)) := by unfold wave; fun_prop
  exact (Complex.continuous_ofReal.measurable.comp (hs.comp hpow)).mul hw

private lemma sawTerm_integrable (n a b : ℝ) : IntegrableOn (sawTerm n) (Ioc a b) volume := by
  refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (sawTerm_measurable n).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  simpa only [sawTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wave, mul_one] using
    saw_abs (u ^ 2 / n)

private lemma saw_integral_decomposition {T : ℕ} (hT : 1 ≤ T) :
    (∫ u in (1 : ℝ)..(T : ℝ), (↑(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)) : ℂ) *
      wave (-4 * Real.pi * u)) =
      ∑ n ∈ Finset.Icc 1 T, sawTermIntegral n T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let f (n : ℕ) := (Ioi (n : ℝ)).indicator (sawTerm n)
  have hEq : ∀ᵐ u ∂volume.restrict (Ioc (1 : ℝ) (T : ℝ)),
      (↑(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)) : ℂ) * wave (-4 * Real.pi * u) =
        ∑ n ∈ Finset.Icc 1 T, f n u := by
    have hr : (range fun n : ℕ => (n : ℝ)).Countable := countable_range _
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hr.ae_notMem (volume.restrict (Ioc (1 : ℝ) (T : ℝ)))]
        with u hu hno
    have hu0 : 0 ≤ u := by linarith only [hu.1]
    have huT : ⌊u⌋₊ ≤ T := by
      have h := (Nat.floor_le hu0).trans hu.2
      exact_mod_cast h
    have hfloor :
        (Finset.Icc 1 T).filter (fun n : ℕ => u ∈ Ioi (n : ℝ)) = Finset.Icc 1 ⌊u⌋₊ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioi]
      have hne : (n : ℝ) ≠ u := fun h => hno ⟨n, h⟩
      constructor
      · rintro ⟨⟨hn, _⟩, hnu⟩
        exact ⟨hn, (Nat.le_floor_iff hu0).mpr hnu.le⟩
      · rintro ⟨hn, hnu⟩
        exact ⟨⟨hn, hnu.trans huT⟩, ((Nat.le_floor_iff hu0).mp hnu).lt_of_ne hne⟩
    push_cast
    rw [Finset.sum_mul, ← hfloor, Finset.sum_filter]
    rfl
  have hi (n : ℕ) : IntegrableOn (f n) (Ioc (1 : ℝ) (T : ℝ)) volume :=
    (sawTerm_integrable n 1 T).indicator measurableSet_Ioi
  rw [intervalIntegral.integral_of_le hT', integral_congr_ae hEq, integral_finsetSum _ (fun n _ => hi n)]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hinter : Ioi (n : ℝ) ∩ Ioc (1 : ℝ) (T : ℝ) = Ioc (n : ℝ) (T : ℝ) := by
    ext u
    simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hn1'.trans_lt h.1, h.2⟩⟩
  rw [sawTermIntegral, intervalIntegral.integral_of_le hnT']
  dsimp only [f]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hinter]


private lemma saw_integral_lower_of_ibp {B : ℝ}
    (hIBP : ∀ n T : ℝ, 0 < n → n ≤ T →
      ‖sawTermIntegral n T - (2 * (Real.pi : ℂ) * I) * weightedPrimitive n T‖ ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      c * (T : ℝ) * Real.sqrt (T : ℝ) ≤
        ‖∫ u in (1 : ℝ)..(T : ℝ),
          (↑(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)) : ℂ) * wave (-4 * Real.pi * u)‖ := by
  let K := 2 * (Real.pi : ℂ) * I
  let Q := K * bernoulliCoeff 1
  let A := ‖Q‖
  let D := B + ‖K‖ * ((1 / (2 * Real.pi)) * ∑' m : ℤ, ‖bernoulliCoeff m‖)
  have hQ : Q ≠ 0 := by
    dsimp [Q, K]
    rw [coeff_one]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hA : 0 < A := norm_pos_iff.mpr hQ
  have hsingle (n T : ℝ) (hn : 0 < n) (hnT : n ≤ T) :
      ‖sawTermIntegral n T - Q * quadIntegral n T 1‖ ≤ D := by
    have h := weighted_primitive_error hn hnT
    have hpre := hIBP n T hn hnT
    change ‖sawTermIntegral n T - K * weightedPrimitive n T‖ ≤ B at hpre
    have he : sawTermIntegral n T - Q * quadIntegral n T 1 =
        (sawTermIntegral n T - K * weightedPrimitive n T) +
          K * (weightedPrimitive n T - bernoulliCoeff 1 * quadIntegral n T 1) := by
      dsimp only [Q]; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith only [hpre, mul_le_mul_of_nonneg_left h (norm_nonneg K)]
  let c := A / 2400
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  have ht : Tendsto (fun T : ℕ => Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (40000 : ℕ),
    (tendsto_atTop.1 ht) ((10000 * A + D) / c)] with T hT hsize
  have hT1 : 1 ≤ T := by omega
  rw [saw_integral_decomposition hT1]
  let X := ∑ n ∈ Finset.Icc 1 T, sawTermIntegral n T
  let Y := ∑ n ∈ Finset.Icc 1 T, quadIntegral n T 1
  change c * (T : ℝ) * Real.sqrt (T : ℝ) ≤ ‖X‖
  have herror : ‖X - Q * Y‖ ≤ (T : ℝ) * D := by
    dsimp only [X, Y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 T, D := Finset.sum_le_sum fun n hn => by
        obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
        exact hsingle n T (by exact_mod_cast hn1) (by exact_mod_cast hnT)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  have hnorm := (norm_sub_le X (X - Q * Y))
  rw [sub_sub_cancel, norm_mul] at hnorm
  have hnormY : (T : ℝ) * Real.sqrt (T : ℝ) / 1200 - 10000 * (T : ℝ) ≤ ‖Y‖ := by
    refine (resonant_sum hT).trans ?_
    exact (le_abs_self Y.re).trans (Complex.abs_re_le_norm Y)
  have hmul := mul_le_mul_of_nonneg_left hnormY hA.le
  have hbudget := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hsize)
    (Nat.cast_nonneg (α := ℝ) T)
  change A * ‖Y‖ ≤ _ at hnorm
  dsimp only [c] at *
  linarith only [hbudget, hnorm, herror, hmul]



private lemma bernoulliPrimitive_continuous : Continuous bernoulliPrimitive := by
  have hc : Continuous (fun x : ℝ => ∑' m : ℤ, bernoulliCoeff m * wave (2 * Real.pi * m * x)) := by
    refine continuous_tsum (fun m => ?_) coeff_summable fun m x => ?_
    · unfold wave
      fun_prop
    · rw [norm_mul, norm_wave, mul_one]
  have hcr := Complex.continuous_re.comp hc
  convert hcr using 1
  funext x
  simp only [Function.comp_apply, (bernoulli_series x).tsum_eq, Complex.ofReal_re]

private lemma bernoulliPrimitive_abs (x : ℝ) : |bernoulliPrimitive x| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  apply abs_le.mpr
  constructor <;> unfold bernoulliPrimitive <;>
    nlinarith [sq_nonneg (Int.fract x), mul_nonneg h0 (sub_nonneg.mpr h1)]

private lemma bernoulliPhase_deriv_right {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    HasDerivWithinAt (fun u : ℝ => bernoulliPrimitive (u ^ 2 / n))
      (saw (x ^ 2 / n) * (2 * x / n)) (Ioi x) x := by
  let a := x ^ 2 / n
  let p (u : ℝ) := u ^ 2 / n - (⌊a⌋ : ℝ)
  have hP (u : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 / n) (2 * u / n) u := by
    convert ((hasDerivAt_id u).pow 2).div_const n using 1
    · rfl
    · change 2 * u / n = (2 * u ^ (2 - 1) * 1) / n
      norm_num
  have hp : HasDerivAt p (2 * x / n) x := (hP x).sub_const _
  have hb := (((hp.pow 2).sub hp).add_const (1 / 6)).div_const 2
  have h₁ : ∀ᶠ u in 𝓝 x, u ^ 2 / n < (⌊a⌋ : ℝ) + 1 :=
    (hP x).continuousAt.tendsto.eventually (Iio_mem_nhds (Int.lt_floor_add_one a))
  have hevent :
      (fun u : ℝ => bernoulliPrimitive (u ^ 2 / n)) =ᶠ[𝓝[Ioi x] x]
        (fun u : ℝ => (p u ^ 2 - p u + 1 / 6) / 2) := by
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi x) (a := x)] with u hu₁ hu
    have hu₀ : 0 < u := hx.trans hu
    have hle : a ≤ u ^ 2 / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact pow_le_pow_left₀ hx.le hu.le 2
    have hfloor : ⌊u ^ 2 / n⌋ = ⌊a⌋ :=
      Int.floor_eq_iff.mpr ⟨(Int.floor_le a).trans hle, hu₁⟩
    simp [bernoulliPrimitive, p, Int.fract, hfloor]
  have hv : p x = Int.fract a := rfl
  have hval :
      bernoulliPrimitive (x ^ 2 / n) = (p x ^ 2 - p x + 1 / 6) / 2 := rfl
  convert hb.hasDerivWithinAt.congr_of_eventuallyEq hevent hval using 1
  rw [hv]
  simp only [saw, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2000000 in
private lemma bernoulli_parts_cutoff {n T : ℝ} (hn : 0 < n) (hT : n ≤ T) :
    ‖(∫ u in n..T, (saw (u ^ 2 / n) : ℂ) * wave (-4 * Real.pi * u)) -
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∫ u in n..T, ((n / u : ℝ) : ℂ) * (bernoulliPrimitive (u ^ 2 / n) : ℂ) *
            wave (-4 * Real.pi * u))‖ ≤ 3 := by
  let B : ℝ → ℝ := fun u => bernoulliPrimitive (u ^ 2 / n)
  let W : ℝ → ℂ := fun u => wave (-4 * Real.pi * u)
  let K : ℝ → ℝ := fun u => n / (2 * u)
  let k : ℝ → ℝ := fun u => n / (2 * u ^ 2)
  let V : ℝ → ℂ := fun u => (B u : ℂ) * W u
  let F : ℝ → ℂ := fun u => (K u : ℂ) * (B u : ℂ) * W u
  let S : ℝ → ℂ := fun u => (saw (u ^ 2 / n) : ℂ) * W u
  let R : ℝ → ℂ := fun u => (k u : ℂ) * V u
  let Q : ℝ → ℂ := fun u => ((n / u : ℝ) : ℂ) * (B u : ℂ) * W u
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hpos (u : ℝ) (hu : u ∈ Icc n T) : 0 < u := hn.trans_le hu.1
  have hB : Continuous B := bernoulliPrimitive_continuous.comp ((continuous_pow 2).div_const _)
  have hW : Continuous W := by unfold W wave; fun_prop
  have hK : ContinuousOn K (Icc n T) := by
    unfold K
    exact continuousOn_const.div (continuousOn_id.const_mul 2)
      (fun u hu => mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (hpos u hu).ne')
  have hk : ContinuousOn k (Icc n T) := by
    unfold k
    exact continuousOn_const.div ((continuousOn_id.pow 2).const_mul 2)
      (fun u hu => mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (pow_ne_zero 2 (hpos u hu).ne'))
  have hV : Continuous V := (Complex.continuous_ofReal.comp hB).mul hW
  have hF : ContinuousOn F (Icc n T) :=
    ((Complex.continuous_ofReal.comp_continuousOn hK).mul
      (Complex.continuous_ofReal.comp hB).continuousOn).mul hW.continuousOn
  have hR : ContinuousOn R (Icc n T) :=
    (Complex.continuous_ofReal.comp_continuousOn hk).mul hV.continuousOn
  have hQ : ContinuousOn Q (Icc n T) := by
    have hd : ContinuousOn (fun u => n / u) (Icc n T) :=
      continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')
    exact ((Complex.continuous_ofReal.comp_continuousOn hd).mul
      (Complex.continuous_ofReal.comp hB).continuousOn).mul hW.continuousOn
  have hRi : IntervalIntegrable R volume n T :=
    (by rwa [uIcc_of_le hT] : ContinuousOn R [[n, T]]).intervalIntegrable
  have hQi : IntervalIntegrable Q volume n T :=
    (by rwa [uIcc_of_le hT] : ContinuousOn Q [[n, T]]).intervalIntegrable
  have hSi : IntervalIntegrable S volume n T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc n T) ≠ ⊤)).mono'
    · have hsaw : Measurable saw := measurable_fract.sub measurable_const
      exact (((Complex.continuous_ofReal.measurable.comp
        (hsaw.comp (by fun_prop : Measurable (fun u : ℝ => u ^ 2 / n)))).mul
        hW.measurable).aestronglyMeasurable :
          AEStronglyMeasurable S (volume.restrict (Ioc n T)))
    · filter_upwards with u
      change ‖(saw (u ^ 2 / n) : ℂ) * W u‖ ≤ 1
      rw [norm_mul, show ‖W u‖ = 1 from norm_wave _, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [saw_abs (u ^ 2 / n)]
  have hKd (u : ℝ) (hu : 0 < u) : HasDerivAt K (-k u) u := by
    have h := (hasDerivAt_const u n).div ((hasDerivAt_id u).const_mul 2)
      (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hu.ne')
    change HasDerivAt K ((0 * (2 * u) - n * (2 * 1)) / (2 * u) ^ 2) u at h
    convert h using 1
    unfold k
    field_simp
    ring
  have hWd (u : ℝ) : HasDerivAt W ((-4 * (Real.pi : ℂ) * Complex.I) * W u) u := by
    have h := hasDerivAt_wave ((hasDerivAt_id u).const_mul (-4 * Real.pi))
    simpa [W] using h
  have hFd (u : ℝ) (hu : 0 < u) :
      HasDerivWithinAt F (S u - R u - c * Q u) (Ioi u) u := by
    have h := (((hKd u hu).ofReal_comp.hasDerivWithinAt).mul
       (bernoulliPhase_deriv_right hn hu).ofReal_comp).mul (hWd u).hasDerivWithinAt
    convert h using 1
    dsimp [S, R, c, Q, V, K, B]
    push_cast
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hn' : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
    field_simp
    ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hF
    (fun u hu => hFd u (hn.trans hu.1)) ((hSi.sub hRi).sub (hQi.const_mul c))
  rw [intervalIntegral.integral_sub (hSi.sub hRi) (hQi.const_mul c),
    intervalIntegral.integral_sub hSi hRi, intervalIntegral.integral_const_mul] at hft
  have herr : (∫ u in n..T, S u) - c * (∫ u in n..T, Q u) =
      F T - F n + ∫ u in n..T, R u := by
    linear_combination hft
  have hVnorm (u : ℝ) : ‖V u‖ ≤ 1 := by
    unfold V
    rw [norm_mul, show ‖W u‖ = 1 from norm_wave _, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact bernoulliPrimitive_abs _
  have hFnorm (u : ℝ) (hu : u ∈ Icc n T) : ‖F u‖ ≤ 1 := by
    have hu₀ := hpos u hu
    have hKle : 0 ≤ K u := by dsimp [K]; positivity
    have hKle' : K u ≤ 1 := by
      unfold K
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [hu.1, hpos u hu]
    change ‖(K u : ℂ) * (B u : ℂ) * W u‖ ≤ 1
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hKle]
    exact (mul_le_mul hKle' (hVnorm u) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hkInt : (∫ u in n..T, k u) = K n - K T := by
    have hKint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := n) (b := T)
      (f := K) (f' := fun u => -k u)
      (fun u hu => hKd u (hpos u (by rwa [← uIcc_of_le hT])))
      ((by rwa [uIcc_of_le hT] : ContinuousOn k [[n, T]]).intervalIntegrable.neg)
    rw [intervalIntegral.integral_neg] at hKint
    linarith
  have hRnorm : ‖∫ u in n..T, R u‖ ≤ 1 := calc
    _ ≤ ∫ u in n..T, ‖R u‖ := intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ u in n..T, k u := by
      apply intervalIntegral.integral_mono_on hT hRi.norm
        ((by rwa [uIcc_of_le hT] : ContinuousOn k [[n, T]]).intervalIntegrable)
      intro u hu
      have hkn : 0 ≤ k u := by dsimp [k]; positivity
      unfold R
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkn]
      simpa using mul_le_mul_of_nonneg_left (hVnorm u) hkn
    _ ≤ 1 := by
      rw [hkInt]
      have hKn : K n = 1 / 2 := by unfold K; field_simp
      have hT₀ := hn.trans_le hT
      have hKT : 0 ≤ K T := by dsimp [K]; positivity
      linarith
  change ‖(∫ u in n..T, S u) - c * (∫ u in n..T, Q u)‖ ≤ 3
  rw [herr]
  calc
    _ ≤ ‖F T - F n‖ + ‖∫ u in n..T, R u‖ := norm_add_le _ _
    _ ≤ (‖F T‖ + ‖F n‖) + ‖∫ u in n..T, R u‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ 3 := by linarith [hFnorm T ⟨hT, le_rfl⟩, hFnorm n ⟨le_rfl, hT⟩]


theorem saw_integral_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      c * (T : ℝ) * Real.sqrt (T : ℝ) ≤
        ‖∫ u in (1 : ℝ)..(T : ℝ),
          (↑(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)) : ℂ) *
            Complex.exp (((-4 * Real.pi * u : ℝ) : ℂ) * Complex.I)‖ :=
  saw_integral_lower_of_ibp fun _ _ hn hT => bernoulli_parts_cutoff hn hT

end Hardy1916Divisor
