import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TolevTernary

open scoped BigOperators Convolution FourierTransform Real
open Filter MeasureTheory Set Real

/-! ### Section 1: Smooth compactly-supported kernel via iterated box convolution -/

noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  rw [Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  unfold eChar
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma fourierChar_eq_eChar (x : ℝ) :
    ((Real.fourierChar x : ℂ)) = eChar x := by
  rw [Real.fourierChar_apply]
  unfold eChar
  congr 1

noncomputable def boxKernel (δ : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ δ then 1 / (2 * δ) else 0

lemma boxKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ boxKernel δ x := by
  unfold boxKernel
  split_ifs
  · positivity
  · exact le_rfl

lemma boxKernel_eq_indicator (δ : ℝ) :
    boxKernel δ = Set.indicator (Set.Icc (-δ) δ) (fun _ => 1 / (2 * δ)) := by
  ext x
  unfold boxKernel
  simp only [Set.indicator, Set.mem_Icc, abs_le]

lemma integrable_boxKernel {δ : ℝ} : Integrable (boxKernel δ) := by
  rw [boxKernel_eq_indicator]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma integral_boxKernel {δ : ℝ} (hδ : 0 < δ) : ∫ x, boxKernel δ x = 1 := by
  rw [boxKernel_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  field_simp
  ring

lemma boxKernel_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : boxKernel δ x ≤ 1 / (2 * δ) := by
  unfold boxKernel
  split_ifs
  · exact le_rfl
  · positivity

lemma boxKernel_eq_zero_of_gt {δ x : ℝ} (hx : δ < |x|) : boxKernel δ x = 0 := by
  unfold boxKernel
  exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hx)

lemma fourier_boxKernel {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fun x => (boxKernel δ x : ℂ)) ξ = (Real.sinc (2 * Real.pi * δ * ξ) : ℂ) := by
  rw [Real.fourier_eq]
  have hrew : (fun v : ℝ => Real.fourierChar (-(inner ℝ v ξ)) • (boxKernel δ v : ℂ)) =
      Set.indicator (Set.Icc (-δ) δ) (fun v => eChar (-v * ξ) * ((1 / (2 * δ) : ℝ) : ℂ)) := by
    ext v
    simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      fourierChar_eq_eChar, boxKernel_eq_indicator, Set.indicator]
    split_ifs
    · congr 1
      unfold eChar
      congr 1
      push_cast
      ring
    · simp
  rw [hrew, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
    intervalIntegral.integral_mul_const]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [mul_zero, eChar, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero, Complex.ofReal_one]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    push_cast
    field_simp
    ring
  · set a : ℂ := (-2 * Real.pi * ξ : ℝ) * Complex.I
    have ha : a ≠ 0 := by
      simp [a, hξ, Real.pi_ne_zero, Complex.I_ne_zero]
    have hderiv : ∀ v ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ)) / a) (eChar (-v * ξ)) v := by
      intro v _
      have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul a
      have h2 := (h1.cexp).div_const a
      have h3 : Complex.exp (a * (v : ℂ)) * a / a = eChar (-v * ξ) := by
        rw [mul_div_cancel_right₀ _ ha]
        unfold eChar
        simp only [a]
        congr 1
        push_cast
        ring
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun v : ℝ => eChar (-v * ξ)) volume (-δ) δ := by
      apply Continuous.intervalIntegrable
      unfold eChar
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have harg : 2 * Real.pi * δ * ξ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hξ
    rw [Real.sinc_of_ne_zero harg]
    have hsin : (Real.sin (2 * Real.pi * δ * ξ) : ℂ) =
        (Complex.exp ((2 * Real.pi * δ * ξ : ℝ) * Complex.I) -
          Complex.exp (-(2 * Real.pi * δ * ξ : ℝ) * Complex.I)) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      have he1 : Complex.exp (-((2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I)) =
          Complex.exp (-(2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I) := by congr 1; ring
      rw [he1]
      linear_combination (Complex.exp ((2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I) -
        Complex.exp (-(2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I)) * (-hI2)
    rw [Complex.ofReal_div (Real.sin _), hsin]
    simp only [a]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    have he1 : Complex.exp ((-2 * ↑Real.pi * ↑ξ) * Complex.I * ↑δ) =
        Complex.exp (-(2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I) := by congr 1; ring
    have he2 : Complex.exp ((-2 * ↑Real.pi * ↑ξ) * Complex.I * -↑δ) =
        Complex.exp ((2 * ↑Real.pi * ↑δ * ↑ξ) * Complex.I) := by congr 1; ring
    rw [he1, he2]
    field_simp
    ring

/-! Iterated real convolution of `boxKernel δ`. -/
noncomputable def iterBox (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => boxKernel δ
  | k + 1 => (iterBox δ k) ⋆[ContinuousLinearMap.mul ℝ ℝ] (boxKernel δ)

lemma iterBox_nonneg {δ : ℝ} (hδ : 0 < δ) : ∀ k x, 0 ≤ iterBox δ k x
  | 0, x => boxKernel_nonneg hδ x
  | k + 1, x => by
    change 0 ≤ ∫ t, iterBox δ k t * boxKernel δ (x - t)
    exact integral_nonneg fun t => mul_nonneg (iterBox_nonneg hδ k t) (boxKernel_nonneg hδ (x - t))

lemma iterBox_props {δ : ℝ} (hδ : 0 < δ) :
    ∀ k, Integrable (iterBox δ k) ∧ (∫ x, iterBox δ k x = 1) ∧
      (∀ x, iterBox δ k x ≤ 1 / (2 * δ)) ∧
      (∀ x, ((k : ℝ) + 1) * δ < |x| → iterBox δ k x = 0)
  | 0 => by
    refine ⟨integrable_boxKernel, integral_boxKernel hδ, boxKernel_le hδ, fun x hx => ?_⟩
    exact boxKernel_eq_zero_of_gt (by simpa using hx)
  | k + 1 => by
    obtain ⟨hint_k, hmass_k, hle_k, hsupp_k⟩ := iterBox_props hδ k
    have hint_succ : Integrable (iterBox δ (k + 1)) := by
      change Integrable ((iterBox δ k) ⋆[ContinuousLinearMap.mul ℝ ℝ] (boxKernel δ))
      exact hint_k.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) integrable_boxKernel
    have hmass_succ : ∫ x, iterBox δ (k + 1) x = 1 := by
      change ∫ x, ((iterBox δ k) ⋆[ContinuousLinearMap.mul ℝ ℝ] (boxKernel δ)) x = 1
      rw [MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hint_k integrable_boxKernel]
      simp [hmass_k, integral_boxKernel hδ]
    have hle_succ : ∀ x, iterBox δ (k + 1) x ≤ 1 / (2 * δ) := by
      intro x
      change (∫ t, iterBox δ k t * boxKernel δ (x - t)) ≤ 1 / (2 * δ)
      calc ∫ t, iterBox δ k t * boxKernel δ (x - t)
          ≤ ∫ t, iterBox δ k t * (1 / (2 * δ)) := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun t =>
                mul_nonneg (iterBox_nonneg hδ k t) (boxKernel_nonneg hδ (x - t))
            · exact hint_k.mul_const _
            · exact Filter.Eventually.of_forall fun t =>
                mul_le_mul_of_nonneg_left (boxKernel_le hδ (x - t)) (iterBox_nonneg hδ k t)
        _ = (∫ t, iterBox δ k t) * (1 / (2 * δ)) := integral_mul_const _ _
        _ = 1 / (2 * δ) := by rw [hmass_k, one_mul]
    have hsupp_succ : ∀ x, (((k + 1 : ℕ) : ℝ) + 1) * δ < |x| → iterBox δ (k + 1) x = 0 := by
      intro x hx
      change ∫ t, iterBox δ k t * boxKernel δ (x - t) = 0
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro t
      change iterBox δ k t * boxKernel δ (x - t) = 0
      by_cases ht : ((k : ℝ) + 1) * δ < |t|
      · rw [hsupp_k t ht, zero_mul]
      · have ht' : |t| ≤ ((k : ℝ) + 1) * δ := not_lt.mp ht
        have hxt : δ < |x - t| := by
          have htri : |x| ≤ |x - t| + |t| := by
            have := abs_add_le (x - t) t
            simpa using this
          push_cast at hx
          linarith
        rw [boxKernel_eq_zero_of_gt hxt, mul_zero]
    exact ⟨hint_succ, hmass_succ, hle_succ, hsupp_succ⟩

lemma iterBox_one_eq (δ : ℝ) (x : ℝ) :
    iterBox δ 1 x = max 0 (2 * δ - |x|) / (4 * δ ^ 2) := by
  change ∫ t, boxKernel δ t * boxKernel δ (x - t) = max 0 (2 * δ - |x|) / (4 * δ ^ 2)
  have hrew : (fun t : ℝ => boxKernel δ t * boxKernel δ (x - t)) =
      Set.indicator (Set.Icc (max (-δ) (x - δ)) (min δ (x + δ))) (fun _ => 1 / (4 * δ ^ 2)) := by
    ext t
    unfold boxKernel
    simp only [Set.indicator, Set.mem_Icc, max_le_iff, le_min_iff, abs_le]
    by_cases h1 : -δ ≤ t ∧ t ≤ δ
    · by_cases h2 : -δ ≤ x - t ∧ x - t ≤ δ
      · have h3 : (-δ ≤ t ∧ x - δ ≤ t) ∧ (t ≤ δ ∧ t ≤ x + δ) :=
          ⟨⟨h1.1, by linarith⟩, ⟨h1.2, by linarith⟩⟩
        rw [ite_eq_left_iff.mpr (fun hh => absurd h1 hh),
          ite_eq_left_iff.mpr (fun hh => absurd h2 hh),
          ite_eq_left_iff.mpr (fun hh => absurd h3 hh)]
        ring
      · have h3 : ¬ ((-δ ≤ t ∧ x - δ ≤ t) ∧ (t ≤ δ ∧ t ≤ x + δ)) := by
          intro h; apply h2; exact ⟨by linarith, by linarith⟩
        rw [ite_eq_left_iff.mpr (fun hh => absurd h1 hh),
          ite_eq_right_iff.mpr (fun hh => absurd hh h2),
          ite_eq_right_iff.mpr (fun hh => absurd hh h3), mul_zero]
    · have h3 : ¬ ((-δ ≤ t ∧ x - δ ≤ t) ∧ (t ≤ δ ∧ t ≤ x + δ)) := by
        intro h; apply h1; exact ⟨h.1.1, h.2.1⟩
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh h1),
        ite_eq_right_iff.mpr (fun hh => absurd hh h3), zero_mul]
  rw [hrew, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul]
  have hdiff : min δ (x + δ) - max (-δ) (x - δ) = 2 * δ - |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hdiff]
  by_cases hle : 0 ≤ 2 * δ - |x|
  · rw [ENNReal.toReal_ofReal hle, max_eq_right hle]
    ring
  · have hlt : 2 * δ - |x| ≤ 0 := le_of_not_ge hle
    rw [ENNReal.ofReal_eq_zero.mpr hlt, ENNReal.toReal_zero, max_eq_left hlt]
    ring

lemma continuous_iterBox_succ {δ : ℝ} (hδ : 0 < δ) : ∀ k, Continuous (iterBox δ (k + 1))
  | 0 => by
    have hfun : iterBox δ 1 = fun x => max 0 (2 * δ - |x|) / (4 * δ ^ 2) :=
      funext (iterBox_one_eq δ)
    rw [hfun]
    fun_prop
  | k + 1 => by
    change Continuous ((iterBox δ (k + 1)) ⋆[ContinuousLinearMap.mul ℝ ℝ] (boxKernel δ))
    have hbdd : BddAbove (Set.range fun x => ‖iterBox δ (k + 1) x‖) := by
      refine ⟨1 / (2 * δ), ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (iterBox_nonneg hδ (k + 1) x)]
      exact (iterBox_props hδ (k + 1)).2.2.1 x
    exact hbdd.continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) (continuous_iterBox_succ hδ k) integrable_boxKernel

lemma fourier_iterBox {δ : ℝ} (hδ : 0 < δ) :
    ∀ k ξ, 𝓕 (fun x => (iterBox δ k x : ℂ)) ξ = (Real.sinc (2 * Real.pi * δ * ξ) : ℂ) ^ (k + 1)
  | 0, ξ => by
    simpa [iterBox] using fourier_boxKernel hδ ξ
  | k + 1, ξ => by
    have hconv : (fun x => (iterBox δ (k + 1) x : ℂ)) =
        (fun x => (iterBox δ k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (boxKernel δ x : ℂ)) := by
      ext x
      change ((∫ t, iterBox δ k t * boxKernel δ (x - t) : ℝ) : ℂ) =
        ∫ t, (iterBox δ k t : ℂ) * (boxKernel δ (x - t) : ℂ)
      have hcast : (fun t : ℝ => (iterBox δ k t : ℂ) * (boxKernel δ (x - t) : ℂ)) =
          fun t => ((iterBox δ k t * boxKernel δ (x - t) : ℝ) : ℂ) := by
        ext t; push_cast; rfl
      have hint_prod : Integrable (fun t => iterBox δ k t * boxKernel δ (x - t)) := by
        have hmeas : AEStronglyMeasurable (fun t => iterBox δ k t * boxKernel δ (x - t)) volume :=
          (iterBox_props hδ k).1.aestronglyMeasurable.mul
            (integrable_boxKernel.comp_sub_left x).aestronglyMeasurable
        refine ((iterBox_props hδ k).1.mul_const (1 / (2 * δ))).mono' hmeas
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (iterBox_nonneg hδ k t) (boxKernel_nonneg hδ (x - t)))]
        exact mul_le_mul_of_nonneg_left (boxKernel_le hδ (x - t)) (iterBox_nonneg hδ k t)
      rw [hcast]
      exact (Complex.ofRealCLM.integral_comp_comm hint_prod).symm
    have hmul := Real.fourier_mul_convolution_eq
      (Complex.ofRealCLM.integrable_comp (iterBox_props hδ k).1)
      (Complex.ofRealCLM.integrable_comp (integrable_boxKernel (δ := δ))) ξ
    simp only [Complex.ofRealCLM_apply] at hmul
    rw [hconv, hmul, fourier_iterBox hδ k ξ, fourier_boxKernel hδ ξ, ← pow_succ]

lemma integrable_sinc_pow {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun ξ : ℝ => ((Real.sinc (2 * Real.pi * δ * ξ) : ℝ) ^ m : ℂ)) := by
  have hcont : Continuous (fun ξ : ℝ => ((Real.sinc (2 * Real.pi * δ * ξ) : ℝ) ^ m : ℂ)) := by
    fun_prop
  set c : ℝ := 2 * Real.pi * δ
  have hc : 0 < c := by positivity
  have hdom : Integrable (fun ξ : ℝ => (1 : ℝ) / (1 + (c * ξ) ^ 2)) := by
    have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    have h2 := h1.comp_mul_left' hc.ne'
    simpa only [one_div] using h2
  refine (hdom.const_mul 2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  by_cases h1 : |c * ξ| ≤ 1
  · have hle1 : |Real.sinc (c * ξ)| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hsq1 : (c * ξ) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (c * ξ)]
    have hdenom : 1 + (c * ξ) ^ 2 ≤ 2 := by linarith
    have hpos : 0 < 1 + (c * ξ) ^ 2 := by positivity
    calc |Real.sinc (c * ξ)| ^ m ≤ 1 := hle1
      _ ≤ 2 * (1 / (1 + (c * ξ) ^ 2)) := by rw [mul_one_div, le_div_iff₀ hpos]; linarith
  · have hgt : 1 < |c * ξ| := not_le.mp h1
    have hne : c * ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
    have hsinc : |Real.sinc (c * ξ)| ≤ |c * ξ|⁻¹ := by
      rw [Real.sinc_of_ne_zero hne, abs_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) (Real.abs_sin_le_one _)
    have hpow : |Real.sinc (c * ξ)| ^ m ≤ (|c * ξ|⁻¹) ^ 2 := by
      calc |Real.sinc (c * ξ)| ^ m ≤ |Real.sinc (c * ξ)| ^ 2 :=
            pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) hm
        _ ≤ (|c * ξ|⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsinc 2
    have hsq : (|c * ξ|⁻¹) ^ 2 = ((c * ξ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    have hpos1 : 0 < (c * ξ) ^ 2 := by positivity
    have hpos2 : 0 < 1 + (c * ξ) ^ 2 := by positivity
    have hbound : 1 + (c * ξ) ^ 2 ≤ 2 * (c * ξ) ^ 2 := by
      have : 1 ≤ (c * ξ) ^ 2 := by nlinarith [sq_abs (c * ξ)]
      linarith
    calc |Real.sinc (c * ξ)| ^ m ≤ ((c * ξ) ^ 2)⁻¹ := by rwa [hsq] at hpow
      _ ≤ 2 * (1 / (1 + (c * ξ) ^ 2)) := by
        rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
        linarith

lemma fourierInv_sinc_pow {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    ∫ ξ : ℝ, ((Real.sinc (2 * Real.pi * δ * ξ) : ℝ) ^ (2 * r) : ℂ) * eChar (t * ξ) =
      (iterBox δ (2 * r - 1) t : ℂ) := by
  have h2r : 2 * r - 1 + 1 = 2 * r := by omega
  have hcont : Continuous (fun x => (iterBox δ (2 * r - 1) x : ℂ)) := by
    have hk : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    rw [hk]
    exact Complex.continuous_ofReal.comp (continuous_iterBox_succ hδ (2 * r - 2))
  have hint : Integrable (fun x => (iterBox δ (2 * r - 1) x : ℂ)) :=
    (iterBox_props hδ (2 * r - 1)).1.ofReal
  have hft : 𝓕 (fun x => (iterBox δ (2 * r - 1) x : ℂ)) =
      fun ξ => ((Real.sinc (2 * Real.pi * δ * ξ) : ℝ) ^ (2 * r) : ℂ) := by
    ext ξ
    rw [fourier_iterBox hδ (2 * r - 1) ξ, h2r]
  have hint_ft : Integrable (𝓕 (fun x => (iterBox δ (2 * r - 1) x : ℂ))) := by
    rw [hft]
    exact integrable_sinc_pow hδ (by omega)
  have hinv := congr_fun (hcont.fourierInv_fourier_eq hint hint_ft) t
  rw [hft, Real.fourierInv_eq] at hinv
  convert hinv using 1
  congr 1
  ext ξ
  simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, fourierChar_eq_eChar]
  ring

/-! ### Section 2: Kernel tail, exponential sums, Parseval, and RH approximation -/

noncomputable def K_r (δ : ℝ) (r : ℕ) (α : ℝ) : ℝ :=
  (Real.sinc (2 * Real.pi * δ * α)) ^ (2 * r)

lemma K_r_nonneg (δ : ℝ) (r : ℕ) (α : ℝ) : 0 ≤ K_r δ r α := by
  unfold K_r
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) r

lemma K_r_le_one (δ : ℝ) (r : ℕ) (α : ℝ) : K_r δ r α ≤ 1 := by
  unfold K_r
  have h1 : |Real.sinc (2 * Real.pi * δ * α)| ^ (2 * r) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  rw [← abs_pow] at h1
  exact le_trans (le_abs_self _) h1

lemma K_r_le_inv_pow {δ α : ℝ} (hδ : 0 < δ) (hα : α ≠ 0) (r : ℕ) :
    K_r δ r α ≤ 1 / (2 * Real.pi * δ * |α|) ^ (2 * r) := by
  unfold K_r
  have harg : 2 * Real.pi * δ * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hα
  have habs : |Real.sinc (2 * Real.pi * δ * α)| ≤ 1 / (2 * Real.pi * δ * |α|) := by
    rw [Real.sinc_of_ne_zero harg, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hpow : |Real.sinc (2 * Real.pi * δ * α)| ^ (2 * r) ≤ (1 / (2 * Real.pi * δ * |α|)) ^ (2 * r) :=
    pow_le_pow_left₀ (abs_nonneg _) habs (2 * r)
  rw [← abs_pow, one_div_pow] at hpow
  exact le_trans (le_abs_self _) hpow

lemma integrable_K_r {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    Integrable (K_r δ r) := by
  have h := integrable_sinc_pow hδ (m := 2 * r) (by omega)
  have hre : K_r δ r = fun ξ => (((Real.sinc (2 * Real.pi * δ * ξ) : ℝ) ^ (2 * r) : ℂ)).re := by
    ext ξ; unfold K_r; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  exact Complex.reCLM.integrable_comp h

lemma integral_K_r_tail {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r) :
    ∫ α in {x : ℝ | T < |x|}, K_r δ r α ≤
      2 / (((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1)) := by
  have hset : {x : ℝ | T < |x|} = Set.Ioi T ∪ Set.Iio (-T) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · left; exact h
      · right; linarith
    · rintro (h | h)
      · left; exact h
      · right; linarith
  have hdisj : Disjoint (Set.Ioi T) (Set.Iio (-T)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2
    linarith
  have hint_pos : IntegrableOn (K_r δ r) (Set.Ioi T) := (integrable_K_r hδ hr).integrableOn
  have hint_neg : IntegrableOn (K_r δ r) (Set.Iio (-T)) := (integrable_K_r hδ hr).integrableOn
  rw [hset, setIntegral_union hdisj measurableSet_Iio hint_pos hint_neg]
  have heven : ∫ α in Set.Iio (-T), K_r δ r α = ∫ α in Set.Ioi T, K_r δ r α := by
    have h1 := integral_comp_neg_Ioi (f := K_r δ r) T
    have h2 : (fun x => K_r δ r (-x)) = K_r δ r := by
      ext x; unfold K_r; rw [mul_neg, Real.sinc_neg]
    rw [h2] at h1
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← h1]
  rw [heven, ← two_mul]
  have hrpow_lt : -(2 * r : ℝ) < -1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hint_dom : IntegrableOn (fun α : ℝ => (1 / (2 * Real.pi * δ) ^ (2 * r)) * α ^ (-(2 * r : ℝ)))
      (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt hrpow_lt hT).const_mul _
  have hmono : ∫ α in Set.Ioi T, K_r δ r α ≤
      ∫ α in Set.Ioi T, (1 / (2 * Real.pi * δ) ^ (2 * r)) * α ^ (-(2 * r : ℝ)) := by
    refine setIntegral_mono_on hint_pos hint_dom measurableSet_Ioi fun α hα => ?_
    have hαpos : 0 < α := hT.trans hα
    calc K_r δ r α ≤ 1 / (2 * Real.pi * δ * |α|) ^ (2 * r) := K_r_le_inv_pow hδ hαpos.ne' r
      _ = (1 / (2 * Real.pi * δ) ^ (2 * r)) * α ^ (-(2 * r : ℝ)) := by
        rw [abs_of_pos hαpos, mul_pow, Real.rpow_neg hαpos.le]
        norm_cast
        ring
  have heval : ∫ α in Set.Ioi T, (1 / (2 * Real.pi * δ) ^ (2 * r)) * α ^ (-(2 * r : ℝ)) =
      1 / (((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hrpow_lt hT]
    have h2r1 : (-(2 * r : ℝ) + 1) = -(((2 * r - 1 : ℕ) : ℝ)) := by
      have hle : 1 ≤ 2 * r := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [h2r1, Real.rpow_neg hT.le, Real.rpow_natCast]
    have hpos1 : (((2 * r - 1 : ℕ) : ℝ)) ≠ 0 := by
      have : 0 < 2 * r - 1 := by omega
      exact_mod_cast this.ne'
    have hpos2 : (2 * Real.pi * δ) ^ (2 * r) ≠ 0 := by positivity
    have hpos3 : T ^ (2 * r - 1) ≠ 0 := by positivity
    field_simp
  calc 2 * ∫ α in Set.Ioi T, K_r δ r α
      ≤ 2 * (1 / (((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1))) := by
        linarith
    _ = 2 / (((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1)) := by ring

noncomputable def S_P (X : ℕ) (c α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c)

noncomputable def S_Λ (X : ℕ) (c α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc (X / 2) X,
    (ArithmeticFunction.vonMangoldt n : ℂ) * eChar (α * (n : ℝ) ^ c)

noncomputable def I_main (X : ℕ) (c α : ℝ) : ℂ :=
  ∫ t in ((X / 2 : ℕ) : ℝ)..(X : ℝ), eChar (α * t ^ c)

lemma norm_S_P_le {X : ℕ} (hX : 2 ≤ X) (c α : ℝ) :
    ‖S_P X c α‖ ≤ (X : ℝ) * Real.log (X : ℝ) := by
  unfold S_P
  calc ‖∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c)‖
      ≤ ∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
          ‖(Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.one_le
        have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp.1.2
        rw [abs_of_nonneg (Real.log_nonneg hp1)]
        exact Real.log_le_log (by linarith) hpX
    _ = (((Finset.Ioc (X / 2) X).filter Nat.Prime).card : ℝ) * Real.log (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) * Real.log (X : ℝ) := by
        have hcard : ((Finset.Ioc (X / 2) X).filter Nat.Prime).card ≤ X := by
          calc ((Finset.Ioc (X / 2) X).filter Nat.Prime).card
              ≤ (Finset.Ioc (X / 2) X).card := Finset.card_filter_le _ _
            _ = X - X / 2 := Nat.card_Ioc _ _
            _ ≤ X := Nat.sub_le _ _
        have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog

lemma parseval_S_P_sq {X : ℕ} (hX : 4 ≤ X) {c δ : ℝ} (hc : 1 < c) (hδ : 0 < δ)
    {r : ℕ} (hr : 1 ≤ r) (hsupp : (2 * r : ℝ) * δ ≤ 1 / 2) :
    ∫ α : ℝ, ‖S_P X c α‖ ^ 2 * K_r δ r α ≤
      (1 / (2 * δ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  set P := (Finset.Ioc (X / 2) X).filter Nat.Prime
  have hreal : ∀ α : ℝ, ((‖S_P X c α‖ ^ 2 * K_r δ r α : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P,
        ((Real.log (p : ℝ) * Real.log (q : ℝ) : ℝ) : ℂ) *
          (((Real.sinc (2 * Real.pi * δ * α) : ℝ) ^ (2 * r) : ℂ) *
            eChar (((p : ℝ) ^ c - (q : ℝ) ^ c) * α)) := by
    intro α
    have hnorm : ((‖S_P X c α‖ ^ 2 : ℝ) : ℂ) = S_P X c α * star (S_P X c α) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm]
    unfold S_P K_r
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def, ← eChar_neg]
    have hexp : eChar (α * (p : ℝ) ^ c) * eChar (-(α * (q : ℝ) ^ c)) =
        eChar (((p : ℝ) ^ c - (q : ℝ) ^ c) * α) := by
      rw [← eChar_add]
      congr 1
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    calc ((Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c)) *
            (eChar (-(α * (q : ℝ) ^ c)) * (Real.log (q : ℝ) : ℂ)) *
            ((Real.sinc (2 * Real.pi * δ * α) : ℂ) ^ (2 * r))
        = ((Real.log (p : ℝ) : ℂ) * (Real.log (q : ℝ) : ℂ)) *
            (((Real.sinc (2 * Real.pi * δ * α) : ℂ) ^ (2 * r)) *
              (eChar (α * (p : ℝ) ^ c) * eChar (-(α * (q : ℝ) ^ c)))) := by ring
      _ = _ := by rw [hexp]
  have hint_term : ∀ p ∈ P, ∀ q ∈ P,
      Integrable (fun α : ℝ =>
        ((Real.log (p : ℝ) * Real.log (q : ℝ) : ℝ) : ℂ) *
          (((Real.sinc (2 * Real.pi * δ * α) : ℝ) ^ (2 * r) : ℂ) *
            eChar (((p : ℝ) ^ c - (q : ℝ) ^ c) * α))) := by
    intro p _ q _
    apply Integrable.const_mul
    have h0 := integrable_sinc_pow hδ (m := 2 * r) (by omega)
    refine h0.norm.mono' (by unfold eChar; fun_prop) (Filter.Eventually.of_forall fun α => ?_)
    rw [norm_mul, norm_eChar, mul_one]
  have hint_lhs : Integrable (fun α : ℝ => ‖S_P X c α‖ ^ 2 * K_r δ r α) := by
    have hcont : Continuous (fun α : ℝ => ‖S_P X c α‖ ^ 2 * K_r δ r α) := by
      unfold S_P K_r eChar
      fun_prop
    refine ((integrable_K_r hδ hr).const_mul (((X : ℝ) * Real.log (X : ℝ)) ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (K_r_nonneg δ r α))]
    have hle := norm_S_P_le (by omega : 2 ≤ X) c α
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (K_r_nonneg δ r α)
  have hcomplex : ((∫ α : ℝ, ‖S_P X c α‖ ^ 2 * K_r δ r α : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P,
        ((Real.log (p : ℝ) * Real.log (q : ℝ) * iterBox δ (2 * r - 1) ((p : ℝ) ^ c - (q : ℝ) ^ c) : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_lhs
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    simp_rw [hreal]
    rw [integral_finsetSum P (fun p hp =>
      integrable_finsetSum P (fun q hq => hint_term p hp q hq))]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum P (fun q hq => hint_term p hp q hq)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, fourierInv_sinc_pow hδ hr]
    push_cast
    ring
  have heq : ∫ α : ℝ, ‖S_P X c α‖ ^ 2 * K_r δ r α =
      ∑ p ∈ P, ∑ q ∈ P,
        Real.log (p : ℝ) * Real.log (q : ℝ) * iterBox δ (2 * r - 1) ((p : ℝ) ^ c - (q : ℝ) ^ c) := by
    have hre := congr_arg Complex.re hcomplex
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre
  rw [heq]
  have hrpow_gap : ∀ a b : ℕ, 1 ≤ a → a < b → (1 : ℝ) ≤ (b : ℝ) ^ c - (a : ℝ) ^ c := by
    intro a b ha hab
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    have hmono : ((a : ℝ) + 1) ^ c ≤ (b : ℝ) ^ c :=
      Real.rpow_le_rpow (by linarith) hab' (by linarith)
    have hdiff : (a : ℝ) ^ c + 1 ≤ ((a : ℝ) + 1) ^ c := by
      have hderiv : ∀ t ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1),
          HasDerivAt (fun x : ℝ => x ^ c) (c * t ^ (c - 1)) t := fun t ht =>
        Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ c) (fun t => c * t ^ (c - 1))
        (by linarith : (a : ℝ) < (a : ℝ) + 1)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
      have hξ1 : (1 : ℝ) ≤ ξ := by linarith [hξ.1]
      have hpow1 : (1 : ℝ) ≤ ξ ^ (c - 1) := Real.one_le_rpow hξ1 (by linarith)
      have hslope : (1 : ℝ) ≤ c * ξ ^ (c - 1) := by nlinarith
      rw [show (a : ℝ) + 1 - (a : ℝ) = 1 by ring, div_one] at hmv
      linarith
    linarith
  have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      iterBox δ (2 * r - 1) ((p : ℝ) ^ c - (q : ℝ) ^ c) = 0 := by
    intro p hp q hq hpq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp hq
    have hgap : (1 : ℝ) ≤ |(p : ℝ) ^ c - (q : ℝ) ^ c| := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have h1 := hrpow_gap p q hp.2.one_le hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h1
      · have h1 := hrpow_gap q p hq.2.one_le hgt
        rw [abs_of_nonneg (by linarith)]
        exact h1
    apply (iterBox_props hδ (2 * r - 1)).2.2.2
    have h2r : (((2 * r - 1 : ℕ) : ℝ) + 1) = (2 * r : ℝ) := by
      have hle : 1 ≤ 2 * r := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [h2r]
    linarith
  have hdiag : ∑ p ∈ P, ∑ q ∈ P,
      Real.log (p : ℝ) * Real.log (q : ℝ) * iterBox δ (2 * r - 1) ((p : ℝ) ^ c - (q : ℝ) ^ c) =
      ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * iterBox δ (2 * r - 1) 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [sub_self, sq]
    · intro q hq hqp
      rw [hoff p hp q hq hqp.symm, mul_zero]
    · intro hnp; exact absurd hp hnp
  rw [hdiag]
  calc ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 * iterBox δ (2 * r - 1) 0
      ≤ ∑ _p ∈ P, (Real.log (X : ℝ)) ^ 2 * (1 / (2 * δ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
        have hlogle : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
        exact mul_le_mul (pow_le_pow_left₀ hlogp hlogle 2)
          ((iterBox_props hδ (2 * r - 1)).2.2.1 0) (iterBox_nonneg hδ (2 * r - 1) 0) (sq_nonneg _)
    _ = (P.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (1 / (2 * δ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (1 / (2 * δ))) := by
        have hcard : P.card ≤ X := by
          calc P.card ≤ (Finset.Ioc (X / 2) X).card := Finset.card_filter_le _ _
            _ = X - X / 2 := Nat.card_Ioc _ _
            _ ≤ X := Nat.sub_le _ _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (1 / (2 * δ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

lemma norm_S_P_sub_S_Λ {X : ℕ} (hX : 4 ≤ X) (c α : ℝ) :
    ‖S_P X c α - S_Λ X c α‖ ≤ 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  classical
  unfold S_P S_Λ
  have hsub : ∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c) -
      ∑ n ∈ Finset.Ioc (X / 2) X,
        (ArithmeticFunction.vonMangoldt n : ℂ) * eChar (α * (n : ℝ) ^ c) =
      - ∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => ¬ n.Prime ∧ IsPrimePow n),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eChar (α * (n : ℝ) ^ c) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (X / 2) X) Nat.Prime]
    have hprime : ∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt p : ℂ) * eChar (α * (p : ℝ) ^ c) =
        ∑ p ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * eChar (α * (p : ℝ) ^ c) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hprime, sub_add_eq_sub_sub, sub_self, zero_sub]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := IsPrimePow)]
    · rw [Finset.filter_filter]
    · intro n _ hne
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0; apply hne; simp [h0]
      exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  rw [hsub, norm_neg]
  set B := (Finset.Ioc (X / 2) X).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hBsub : B ⊆ ((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X + 1))).image
      (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨_, hnX⟩, hnotp, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnotp
      exact hnotp hp
    have hp_sq : p ^ 2 ≤ X := le_trans (Nat.pow_le_pow_right hp.pos hk2) hnX
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by simpa [sq] using hp_sq)
    have hk_le : k ≤ Nat.log 2 X := by
      have h2k : 2 ^ k ≤ X := le_trans (Nat.pow_le_pow_left hp.two_le k) hnX
      exact Nat.le_log_of_pow_le (by decide) h2k
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp_le⟩, ⟨hk2, by omega⟩⟩
  have hBcard : B.card ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
    calc B.card ≤ (((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X + 1))).image
          (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := Finset.card_le_card hBsub
      _ ≤ ((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X + 1))).card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X + 1)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
          apply Nat.mul_le_mul <;> simp only [Nat.card_Icc] <;> omega
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlogpow : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h1
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hX4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog4 : (1 : ℝ) < Real.log (X : ℝ) := by
      have h1 : Real.log 4 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX4
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    push_cast
    nlinarith
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le X
  calc ‖∑ n ∈ B, (ArithmeticFunction.vonMangoldt n : ℂ) * eChar (α * (n : ℝ) ^ c)‖
      ≤ ∑ n ∈ B, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * eChar (α * (n : ℝ) ^ c)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.1.2))
    _ = (B.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt X * (Nat.log 2 X + 1) : ℕ) : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) hlogX_pos.le
    _ = (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (X : ℝ) * (4 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
        have h1 : (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
            Real.sqrt (X : ℝ) * (4 * Real.log (X : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 hlogX_pos.le
    _ = 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

lemma norm_I_main_le_len {X : ℕ} (c α : ℝ) :
    ‖I_main X c α‖ ≤ (X : ℝ) := by
  unfold I_main
  have hle : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X 2
  calc ‖∫ t in ((X / 2 : ℕ) : ℝ)..(X : ℝ), eChar (α * t ^ c)‖
      ≤ ∫ t in ((X / 2 : ℕ) : ℝ)..(X : ℝ), ‖eChar (α * t ^ c)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ _t in ((X / 2 : ℕ) : ℝ)..(X : ℝ), (1 : ℝ) := by simp_rw [norm_eChar]
    _ = (X : ℝ) - ((X / 2 : ℕ) : ℝ) := by simp
    _ ≤ (X : ℝ) := sub_le_self _ (Nat.cast_nonneg _)

lemma norm_I_main_le_osc {X : ℕ} (hX : 4 ≤ X) {c α : ℝ} (hc : 1 < c) (hα : α ≠ 0) :
    ‖I_main X c α‖ ≤ 1 / (|α| * ((X / 2 : ℕ) : ℝ) ^ (c - 1)) := by
  unfold I_main
  set a : ℝ := ((X / 2 : ℕ) : ℝ)
  set b : ℝ := (X : ℝ)
  have ha_pos : 0 < a := by
    show (0 : ℝ) < ((X / 2 : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < X / 2)
  have hab : a ≤ b := by
    show ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ)
    exact_mod_cast Nat.div_le_self X 2
  set κ : ℂ := (2 * Real.pi * α * c : ℝ) * Complex.I
  have hκ : κ ≠ 0 := by
    simp [κ, Real.pi_ne_zero, hα, (by linarith : c ≠ 0), Complex.I_ne_zero]
  have hnorm_κ : ‖κ‖ = 2 * Real.pi * |α| * c := by
    simp only [κ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos (by linarith : 0 < c)]
  have hdu : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => ((s ^ (1 - c) : ℝ) : ℂ)) (((1 - c) * t ^ (-c) : ℝ) : ℂ) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have h1 := Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl ht_pos.ne')
    have hsub : 1 - c - 1 = -c := by ring
    rw [hsub] at h1
    exact h1.ofReal_comp
  have hdv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => eChar (α * s ^ c))
        (κ * ((t ^ (c - 1) : ℝ) : ℂ) * eChar (α * t ^ c)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := c) (Or.inl ht_pos.ne')).const_mul α
    have h2 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * (α * s ^ c) : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * (α * (c * t ^ (c - 1))) : ℝ) : ℂ) * Complex.I) t := by
      exact (h1.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I
    have h3 := h2.cexp
    have heq3 : Complex.exp (((2 * Real.pi * (α * t ^ c) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi * (α * (c * t ^ (c - 1))) : ℝ) : ℂ) * Complex.I) =
        κ * ((t ^ (c - 1) : ℝ) : ℂ) * eChar (α * t ^ c) := by
      unfold eChar
      dsimp only [κ]
      push_cast
      ring
    rwa [heq3] at h3
  have hrew : ∀ t ∈ Set.uIcc a b,
      eChar (α * t ^ c) =
        κ⁻¹ * (((t ^ (1 - c) : ℝ) : ℂ) * (κ * ((t ^ (c - 1) : ℝ) : ℂ) * eChar (α * t ^ c))) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hmul : (t ^ (1 - c)) * (t ^ (c - 1)) = 1 := by
      rw [← Real.rpow_add ht_pos, show (1 - c) + (c - 1) = 0 by ring, Real.rpow_zero]
    have hmulc : ((t ^ (1 - c) : ℝ) : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hmul, Complex.ofReal_one]
    calc eChar (α * t ^ c)
        = (κ⁻¹ * κ) * (((t ^ (1 - c) : ℝ) : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ)) * eChar (α * t ^ c) := by
          rw [inv_mul_cancel₀ hκ, hmulc, one_mul, one_mul]
      _ = _ := by ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
  have hint_u' : IntervalIntegrable (fun t : ℝ => (((1 - c) * t ^ (-c) : ℝ) : ℂ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.continuousOn.comp
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne'))))
      (Set.mapsTo_univ _ _)
  have hint_v' : IntervalIntegrable (fun t : ℝ => κ * ((t ^ (c - 1) : ℝ) : ℂ) * eChar (α * t ^ c)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hpow : ContinuousOn (fun t : ℝ => t ^ (c - 1)) (Set.Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
    have hpowc : ContinuousOn (fun t : ℝ => t ^ c) (Set.Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
    have he : ContinuousOn (fun t : ℝ => eChar (α * t ^ c)) (Set.Icc a b) := by
      unfold eChar
      exact Complex.continuous_exp.continuousOn.comp
        ((Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.mul (continuousOn_const.mul hpowc)) (Set.mapsTo_univ _ _)).mul continuousOn_const)
        (Set.mapsTo_univ _ _)
    exact (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp hpow (Set.mapsTo_univ _ _))).mul he
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv hint_u' hint_v']
  have hnorm_ibp :
      ‖((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c) - ((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c) -
        ∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖ ≤ 2 * a ^ (1 - c) := by
    have h1 : ‖((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c)‖ = b ^ (1 - c) := by
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h2 : ‖((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c)‖ = a ^ (1 - c) := by
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
    have h3 : ‖∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖ ≤
        a ^ (1 - c) - b ^ (1 - c) := by
      calc ‖∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖
          ≤ ∫ t in a..b, ‖(((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ = ∫ t in a..b, (c - 1) * t ^ (-c) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hab] at ht
            rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_neg (by linarith : 1 - c < 0),
              abs_of_nonneg (Real.rpow_nonneg (le_trans ha_pos.le ht.1) _)]
            ring
        _ = a ^ (1 - c) - b ^ (1 - c) := by
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ => -t ^ (1 - c))
              (f' := fun t : ℝ => (c - 1) * t ^ (-c))
              (fun t ht => by
                rw [Set.uIcc_of_le hab] at ht
                have h := (Real.hasDerivAt_rpow_const (p := 1 - c)
                  (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).neg
                convert h using 1
                rw [show 1 - c - 1 = -c by ring]
                ring)
              (by
                apply ContinuousOn.intervalIntegrable
                rw [Set.uIcc_of_le hab]
                exact continuousOn_const.mul
                  (ContinuousOn.rpow_const continuousOn_id
                    (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')))
            linarith
    calc ‖((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c) - ((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c) -
            ∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖
        ≤ ‖((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c) - ((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c)‖ +
            ‖∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖ := norm_sub_le _ _
      _ ≤ (b ^ (1 - c) + a ^ (1 - c)) + (a ^ (1 - c) - b ^ (1 - c)) := by
          have htri := norm_sub_le (((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c))
            (((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c))
          rw [h1, h2] at htri
          linarith
      _ = 2 * a ^ (1 - c) := by ring
  rw [norm_mul, norm_inv, hnorm_κ]
  calc (2 * Real.pi * |α| * c)⁻¹ *
        ‖((b ^ (1 - c) : ℝ) : ℂ) * eChar (α * b ^ c) - ((a ^ (1 - c) : ℝ) : ℂ) * eChar (α * a ^ c) -
          ∫ t in a..b, (((1 - c) * t ^ (-c) : ℝ) : ℂ) * eChar (α * t ^ c)‖
      ≤ (2 * Real.pi * |α| * c)⁻¹ * (2 * a ^ (1 - c)) := by
        exact mul_le_mul_of_nonneg_left hnorm_ibp (by positivity)
    _ = a ^ (1 - c) / (Real.pi * |α| * c) := by field_simp
    _ ≤ a ^ (1 - c) / (1 * |α| * 1) := by
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        have hαpos : 0 < |α| := abs_pos.mpr hα
        have h1 : 1 * |α| ≤ Real.pi * |α| := mul_le_mul_of_nonneg_right hpi1 hαpos.le
        have h2 : Real.pi * |α| * 1 ≤ Real.pi * |α| * c :=
          mul_le_mul_of_nonneg_left hc.le (by positivity)
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg ha_pos.le _) (by positivity)
          (by linarith)
    _ = 1 / (|α| * a ^ (c - 1)) := by
        rw [show (1 - c : ℝ) = -(c - 1) by ring, Real.rpow_neg ha_pos.le]
        field_simp

lemma norm_eChar_sub_le (x y : ℝ) : ‖eChar x - eChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : eChar x - eChar y =
      ∫ t in y..x, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * eChar t := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_) ?_
    · have hd : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        exact hlin.ofReal_comp.mul_const Complex.I
      have hce := hd.cexp
      have heqc : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * eChar t := by
        unfold eChar
        ring
      rwa [heqc] at hce
    · apply Continuous.intervalIntegrable
      unfold eChar
      fun_prop
  rw [h1]
  have hnorm : ∀ t : ℝ, ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I * eChar t‖ = 2 * Real.pi := by
    intro t
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Complex.norm_I, mul_one, norm_eChar, mul_one]
  calc ‖∫ t in y..x, ((2 * Real.pi : ℝ) : ℂ) * Complex.I * eChar t‖
      ≤ |∫ t in y..x, ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I * eChar t‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = |∫ _t in y..x, (2 * Real.pi : ℝ)| := by simp_rw [hnorm]
    _ = |(x - y) * (2 * Real.pi)| := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * Real.pi * |x - y| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_comm]

lemma rpow_sub_le_deriv {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 1 < c) :
    b ^ c - a ^ c ≤ c * b ^ (c - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s : ℝ => s ^ c) (c * t ^ (c - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha ht.1).ne')
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ c)
      (fun t => c * t ^ (c - 1)) hlt
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hle : ξ ^ (c - 1) ≤ b ^ (c - 1) :=
      Real.rpow_le_rpow (lt_trans ha hξ.1).le hξ.2.le (by linarith)
    have hmul : b ^ c - a ^ c = c * ξ ^ (c - 1) * (b - a) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hba] at hmv
      linarith
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by linarith)) (by linarith)

lemma abel_sum_Ioc (A B : ℕ) (hAB : A < B) (E : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc A B, ((E n - E (n - 1) : ℝ) : ℂ) * f n =
      (E B : ℂ) * f B - (E A : ℂ) * f (A + 1) +
        ∑ n ∈ Finset.Ioc A (B - 1), (E n : ℂ) * (f n - f (n + 1)) := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hAk : A < k
    · have hIoc1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Ioc A k := by simp
      have hIoc2 : Finset.Ioc A k = insert k (Finset.Ioc A (k - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ioc A (k - 1) := by
        simp only [Finset.mem_Ioc]; omega
      rw [hIoc1, Finset.sum_insert hnot1, ih hAk]
      simp only [Nat.add_sub_cancel]
      rw [hIoc2, Finset.sum_insert hnot2]
      push_cast
      ring
    · have hkeq : k = A := by omega
      rw [hkeq]
      have hIoc1 : Finset.Ioc A (A + 1) = {A + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have hIoc2 : Finset.Ioc A A = ∅ := by simp
      rw [hIoc1, Finset.sum_singleton]
      simp only [Nat.add_sub_cancel, hIoc2, Finset.sum_empty, add_zero]
      push_cast
      ring

lemma rh_S_Λ_sub_I_main {C : ℝ} (hC : 0 < C)
    (hRH : ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤
        C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2)
    {X : ℕ} (hX : 4 ≤ X) {c α : ℝ} (hc : 1 < c) :
    ‖S_Λ X c α - I_main X c α‖ ≤
      (2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c) *
        max C 1 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  set A : ℕ := X / 2
  have hAX : A < X := Nat.div_lt_self (by omega) (by decide)
  have hA2 : 2 ≤ A := by omega
  set ψ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k
  set E : ℕ → ℝ := fun n => ψ n - (n : ℝ)
  set f : ℕ → ℂ := fun n => eChar (α * (n : ℝ) ^ c)
  have hΛ : ∀ n ∈ Finset.Ioc A X,
      ArithmeticFunction.vonMangoldt n = 1 + (E n - E (n - 1)) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := by omega
    have hψ : ψ n - ψ (n - 1) = ArithmeticFunction.vonMangoldt n := by
      dsimp only [ψ]
      have hnm : n - 1 + 1 = n := by omega
      rw [hnm, Finset.sum_range_succ, add_sub_cancel_left]
    dsimp only [E]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1]; push_cast; rfl
    linarith
  have hsplit : S_Λ X c α - I_main X c α =
      (∑ n ∈ Finset.Ioc A X, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c))) +
        ∑ n ∈ Finset.Ioc A X, ((E n - E (n - 1) : ℝ) : ℂ) * f n := by
    have hI_sum : I_main X c α =
        ∑ n ∈ Finset.Ioc A X, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c) := by
      unfold I_main
      have hcont : ∀ k : ℕ, A ≤ k → k < X →
          IntervalIntegrable (fun t : ℝ => eChar (α * t ^ c)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k hk _
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
        unfold eChar
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hpow : ContinuousOn (fun t : ℝ => t ^ c) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
          ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le hkpos ht.1).ne')
        exact Complex.continuous_exp.continuousOn.comp
          ((Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul (continuousOn_const.mul hpow)) (Set.mapsTo_univ _ _)).mul
            continuousOn_const) (Set.mapsTo_univ _ _)
      have htel : ∀ m : ℕ, A ≤ m → m ≤ X →
          ∫ t in (A : ℝ)..(m : ℝ), eChar (α * t ^ c) =
            ∑ n ∈ Finset.Ioc A m, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ k ih =>
          intro hAk hkX
          by_cases hA_le_k : A ≤ k
          · have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ← ih hA_le_k (by omega)]
            have hcont1 : IntervalIntegrable (fun t : ℝ => eChar (α * t ^ c)) volume (A : ℝ) (k : ℝ) := by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le (by exact_mod_cast hA_le_k)]
              unfold eChar
              have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
              have hpow : ContinuousOn (fun t : ℝ => t ^ c) (Set.Icc (A : ℝ) (k : ℝ)) :=
                ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le hApos ht.1).ne')
              exact Complex.continuous_exp.continuousOn.comp
                ((Complex.continuous_ofReal.continuousOn.comp
                  (continuousOn_const.mul (continuousOn_const.mul hpow)) (Set.mapsTo_univ _ _)).mul
                  continuousOn_const) (Set.mapsTo_univ _ _)
            have hadj := intervalIntegral.integral_add_adjacent_intervals hcont1 (hcont k hA_le_k (by omega))
            exact hadj.symm.trans (add_comm _ _)
          · have hkeq : A = k + 1 := by omega
            rw [← hkeq]
            simp
      exact htel X hAX.le le_rfl
    unfold S_Λ
    rw [hI_sum]
    change (∑ n ∈ Finset.Ioc A X, (ArithmeticFunction.vonMangoldt n : ℂ) * f n) -
        (∑ n ∈ Finset.Ioc A X, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c)) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hΛ n hn]
    push_cast
    ring
  rw [hsplit]
  have hB_bound : ∀ n : ℕ, 2 ≤ n → n ≤ X →
      |E n| ≤ max C 1 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    intro n hn2 hnX
    have h1 := hRH n hn2
    have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnX)
    have hlogn : 0 ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    have hlog : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * n)) (by exact_mod_cast (by omega : 2 * n ≤ 2 * X))
    have hCmax : C ≤ max C 1 := le_max_left C 1
    calc |E n| ≤ C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := h1
      _ ≤ max C 1 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
          have hmul1 : C * Real.sqrt (n : ℝ) ≤ max C 1 * Real.sqrt (X : ℝ) :=
            mul_le_mul hCmax hsqrt (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul hmul1 (pow_le_pow_left₀ hlogn hlog 2) (sq_nonneg _) (by positivity)
  set M : ℝ := max C 1 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2
  have hM_ge1 : 1 ≤ M := by
    have hmax1 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 1 ≤ X)
    have hlog1 : (1 : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
      have h8 : (4 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * X)
      have h1 : Real.log 4 ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by norm_num) h8
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have hlogsq : (1 : ℝ) ≤ (Real.log (2 * (X : ℝ))) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ max C 1 * Real.sqrt (X : ℝ) := by nlinarith
    nlinarith
  have hpart1 : ‖∑ n ∈ Finset.Ioc A X,
      (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c))‖ ≤
      2 * Real.pi * c * |α| * (X : ℝ) ^ c := by
    calc ‖∑ n ∈ Finset.Ioc A X,
            (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c))‖
        ≤ ∑ n ∈ Finset.Ioc A X,
            ‖f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc A X, (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ioc] at hn
          have hn1 : 1 ≤ n := by omega
          have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub hn1]; push_cast; ring
          have hfn : f n = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f n := by
            rw [intervalIntegral.integral_const, hsub1, one_smul]
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          have hint_c : IntervalIntegrable (fun _ : ℝ => f n) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
            intervalIntegrable_const
          have hint_e : IntervalIntegrable (fun t : ℝ => eChar (α * t ^ c)) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le hle]
            unfold eChar
            have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
            have hpow : ContinuousOn (fun t : ℝ => t ^ c) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
              ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le hnm_pos ht.1).ne')
            exact Complex.continuous_exp.continuousOn.comp
              ((Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_const.mul (continuousOn_const.mul hpow)) (Set.mapsTo_univ _ _)).mul
                continuousOn_const) (Set.mapsTo_univ _ _)
          rw [hfn, ← intervalIntegral.integral_sub hint_c hint_e]
          calc ‖∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (f n - eChar (α * t ^ c))‖
              ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), ‖f n - eChar (α * t ^ c)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hle
            _ ≤ ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1)) := by
                refine intervalIntegral.integral_mono_on hle (hint_c.sub hint_e).norm intervalIntegrable_const fun t ht => ?_
                have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
                have ht_pos : 0 < t := lt_of_lt_of_le hnm_pos ht.1
                have hdiff := norm_eChar_sub_le (α * (n : ℝ) ^ c) (α * t ^ c)
                have hrpow := rpow_sub_le_deriv ht_pos ht.2 hc
                have htn : (n : ℝ) - t ≤ 1 := by linarith [ht.1]
                have hnX : (n : ℝ) ^ (c - 1) ≤ (X : ℝ) ^ (c - 1) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn.2) (by linarith)
                have hpow_nonneg : 0 ≤ (n : ℝ) ^ c - t ^ c :=
                  sub_nonneg.mpr (Real.rpow_le_rpow ht_pos.le ht.2 (by linarith))
                calc ‖f n - eChar (α * t ^ c)‖
                    ≤ 2 * Real.pi * |α * (n : ℝ) ^ c - α * t ^ c| := hdiff
                  _ = 2 * Real.pi * |α| * ((n : ℝ) ^ c - t ^ c) := by
                      rw [← mul_sub, abs_mul, abs_of_nonneg hpow_nonneg]; ring
                  _ ≤ 2 * Real.pi * |α| * (c * (n : ℝ) ^ (c - 1) * ((n : ℝ) - t)) :=
                      mul_le_mul_of_nonneg_left hrpow (by positivity)
                  _ ≤ 2 * Real.pi * |α| * (c * (X : ℝ) ^ (c - 1) * 1) := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact mul_le_mul (mul_le_mul_of_nonneg_left hnX (by linarith)) htn
                        (by linarith [ht.2]) (by positivity)
                  _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1) := by ring
            _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1) := by
                rw [intervalIntegral.integral_const, hsub1, smul_eq_mul, one_mul]
      _ = ((Finset.Ioc A X).card : ℝ) * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1)) := by
          have hcard : (Finset.Ioc A X).card ≤ X := by
            rw [Nat.card_Ioc]; exact Nat.sub_le _ _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ c := by
          have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
          have hpow : (X : ℝ) * (X : ℝ) ^ (c - 1) = (X : ℝ) ^ c := by
            calc (X : ℝ) * (X : ℝ) ^ (c - 1)
                = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (c - 1) := by rw [Real.rpow_one]
              _ = (X : ℝ) ^ (1 + (c - 1)) := (Real.rpow_add hXpos 1 (c - 1)).symm
              _ = (X : ℝ) ^ c := by rw [show 1 + (c - 1) = c by ring]
          calc (X : ℝ) * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1))
              = 2 * Real.pi * c * |α| * ((X : ℝ) * (X : ℝ) ^ (c - 1)) := by ring
            _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ c := by rw [hpow]
  have hpart2 : ‖∑ n ∈ Finset.Ioc A X, ((E n - E (n - 1) : ℝ) : ℂ) * f n‖ ≤
      (2 + 2 * Real.pi * c * |α| * (X : ℝ) ^ c) * M := by
    rw [abel_sum_Ioc A X hAX E f]
    have hEA : ‖(E A : ℂ) * f (A + 1)‖ ≤ M := by
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hB_bound A hA2 hAX.le
    have hEX : ‖(E X : ℂ) * f X‖ ≤ M := by
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hB_bound X (by omega) le_rfl
    have hsum : ‖∑ n ∈ Finset.Ioc A (X - 1), (E n : ℂ) * (f n - f (n + 1))‖ ≤
        2 * Real.pi * c * |α| * (X : ℝ) ^ c * M := by
      calc ‖∑ n ∈ Finset.Ioc A (X - 1), (E n : ℂ) * (f n - f (n + 1))‖
          ≤ ∑ n ∈ Finset.Ioc A (X - 1), ‖(E n : ℂ) * (f n - f (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc A (X - 1), (M * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Ioc] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hEn : |E n| ≤ M := hB_bound n (by omega) (by omega)
            have hfn : ‖f n - f (n + 1)‖ ≤ 2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1) := by
              have h1 := norm_eChar_sub_le (α * (n : ℝ) ^ c) (α * ((n + 1 : ℕ) : ℝ) ^ c)
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
              have hrpow := rpow_sub_le_deriv hn_pos hle_n hc
              have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
              rw [hsub, mul_one] at hrpow
              have hn1X : ((n + 1 : ℕ) : ℝ) ^ (c - 1) ≤ (X : ℝ) ^ (c - 1) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n + 1 ≤ X)) (by linarith)
              have hpos_diff : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ c - (n : ℝ) ^ c :=
                sub_nonneg.mpr (Real.rpow_le_rpow hn_pos.le hle_n (by linarith))
              calc ‖f n - f (n + 1)‖
                  ≤ 2 * Real.pi * |α * (n : ℝ) ^ c - α * ((n + 1 : ℕ) : ℝ) ^ c| := h1
                _ = 2 * Real.pi * |α| * (((n + 1 : ℕ) : ℝ) ^ c - (n : ℝ) ^ c) := by
                    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg hpos_diff]; ring
                _ ≤ 2 * Real.pi * |α| * (c * ((n + 1 : ℕ) : ℝ) ^ (c - 1)) :=
                    mul_le_mul_of_nonneg_left hrpow (by positivity)
                _ ≤ 2 * Real.pi * |α| * (c * (X : ℝ) ^ (c - 1)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn1X (by linarith)) (by positivity)
                _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1) := by ring
            exact mul_le_mul hEn hfn (norm_nonneg _) (by linarith)
        _ = ((Finset.Ioc A (X - 1)).card : ℝ) * (M * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) * (M * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1))) := by
            have hcard : (Finset.Ioc A (X - 1)).card ≤ X := by
              rw [Nat.card_Ioc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ c * M := by
            have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
            have hpow : (X : ℝ) * (X : ℝ) ^ (c - 1) = (X : ℝ) ^ c := by
              calc (X : ℝ) * (X : ℝ) ^ (c - 1)
                  = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (c - 1) := by rw [Real.rpow_one]
                _ = (X : ℝ) ^ (1 + (c - 1)) := (Real.rpow_add hXpos 1 (c - 1)).symm
                _ = (X : ℝ) ^ c := by rw [show 1 + (c - 1) = c by ring]
            calc (X : ℝ) * (M * (2 * Real.pi * c * |α| * (X : ℝ) ^ (c - 1)))
                = 2 * Real.pi * c * |α| * ((X : ℝ) * (X : ℝ) ^ (c - 1)) * M := by ring
              _ = 2 * Real.pi * c * |α| * (X : ℝ) ^ c * M := by rw [hpow]
    calc ‖(E X : ℂ) * f X - (E A : ℂ) * f (A + 1) +
            ∑ n ∈ Finset.Ioc A (X - 1), (E n : ℂ) * (f n - f (n + 1))‖
        ≤ ‖(E X : ℂ) * f X - (E A : ℂ) * f (A + 1)‖ +
            ‖∑ n ∈ Finset.Ioc A (X - 1), (E n : ℂ) * (f n - f (n + 1))‖ := norm_add_le _ _
      _ ≤ (‖(E X : ℂ) * f X‖ + ‖(E A : ℂ) * f (A + 1)‖) +
            2 * Real.pi * c * |α| * (X : ℝ) ^ c * M := by
          linarith [norm_sub_le ((E X : ℂ) * f X) ((E A : ℂ) * f (A + 1))]
      _ ≤ (M + M) + 2 * Real.pi * c * |α| * (X : ℝ) ^ c * M := by linarith
      _ = (2 + 2 * Real.pi * c * |α| * (X : ℝ) ^ c) * M := by ring
  calc ‖(∑ n ∈ Finset.Ioc A X, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c))) +
          ∑ n ∈ Finset.Ioc A X, ((E n - E (n - 1) : ℝ) : ℂ) * f n‖
      ≤ ‖∑ n ∈ Finset.Ioc A X, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), eChar (α * t ^ c))‖ +
          ‖∑ n ∈ Finset.Ioc A X, ((E n - E (n - 1) : ℝ) : ℂ) * f n‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * c * |α| * (X : ℝ) ^ c + (2 + 2 * Real.pi * c * |α| * (X : ℝ) ^ c) * M := by
        linarith [hpart1, hpart2]
    _ ≤ 2 * Real.pi * c * |α| * (X : ℝ) ^ c * M + (2 + 2 * Real.pi * c * |α| * (X : ℝ) ^ c) * M := by
        have h1 : 2 * Real.pi * c * |α| * (X : ℝ) ^ c * 1 ≤ 2 * Real.pi * c * |α| * (X : ℝ) ^ c * M :=
          mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
        linarith
    _ = (2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c) * M := by ring
    _ = (2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c) *
          max C 1 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
        dsimp only [M]; ring

lemma main_triple_fubini {X : ℕ} {c η δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    (∫ α : ℝ, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)).re =
      ∫ t₁ in Set.Ioc ((X / 2 : ℕ) : ℝ) (X : ℝ),
        ∫ t₂ in Set.Ioc ((X / 2 : ℕ) : ℝ) (X : ℝ),
          ∫ t₃ in Set.Ioc ((X / 2 : ℕ) : ℝ) (X : ℝ),
            iterBox δ (2 * r - 1) (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) := by
  set a : ℝ := ((X / 2 : ℕ) : ℝ)
  set b : ℝ := (X : ℝ)
  have hab : a ≤ b := by show ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ); exact_mod_cast Nat.div_le_self X 2
  set S : Set ℝ := Set.Ioc a b
  set w : ℝ → ℝ := iterBox δ (2 * r - 1)
  have hK_int : Integrable (K_r δ r) volume := integrable_K_r hδ hr
  have hK_norm : ∀ α t₁ t₂ t₃ : ℝ,
      ‖(K_r δ r α : ℂ) * eChar ((t₁ ^ c + t₂ ^ c + t₃ ^ c - η) * α)‖ = K_r δ r α := by
    intro α t₁ t₂ t₃
    rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (K_r_nonneg δ r α)]
  -- Express integrand as triple setIntegral over S
  have hexpand : ∀ α : ℝ,
      I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) =
        ∫ t₁ in S, ∫ t₂ in S, ∫ t₃ in S,
          (K_r δ r α : ℂ) * eChar ((t₁ ^ c + t₂ ^ c + t₃ ^ c - η) * α) := by
    intro α
    unfold I_main
    rw [intervalIntegral.integral_of_le hab, pow_three]
    set J : ℂ := ∫ t in S, eChar (α * t ^ c)
    have h1 : J * (J * J) * eChar (-η * α) * (K_r δ r α : ℂ) =
        ∫ t₁ in S, eChar (α * t₁ ^ c) * (J * (J * eChar (-η * α) * (K_r δ r α : ℂ))) := by
      rw [integral_mul_const]
      dsimp only [J]
      ring
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t₁ _ => ?_
    have h2 : eChar (α * t₁ ^ c) * (J * (J * eChar (-η * α) * (K_r δ r α : ℂ))) =
        ∫ t₂ in S, eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (J * eChar (-η * α) * (K_r δ r α : ℂ))) := by
      rw [integral_const_mul, integral_mul_const]
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t₂ _ => ?_
    have h3 : eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (J * eChar (-η * α) * (K_r δ r α : ℂ))) =
        ∫ t₃ in S, eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (eChar (α * t₃ ^ c) * (eChar (-η * α) * (K_r δ r α : ℂ)))) := by
      rw [integral_const_mul, integral_const_mul, integral_mul_const]
      ring
    rw [h3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t₃ _ => ?_
    have he : eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (eChar (α * t₃ ^ c) * eChar (-η * α))) =
        eChar ((t₁ ^ c + t₂ ^ c + t₃ ^ c - η) * α) := by
      rw [← eChar_add, ← eChar_add, ← eChar_add]; congr 1; ring
    calc eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (eChar (α * t₃ ^ c) * (eChar (-η * α) * (K_r δ r α : ℂ))))
        = (K_r δ r α : ℂ) * (eChar (α * t₁ ^ c) * (eChar (α * t₂ ^ c) * (eChar (α * t₃ ^ c) * eChar (-η * α)))) := by ring
      _ = (K_r δ r α : ℂ) * eChar ((t₁ ^ c + t₂ ^ c + t₃ ^ c - η) * α) := by rw [he]
  -- Swap α with (t₁, t₂, t₃) using product measure on S × (S × S)
  set μS : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure μS := ⟨by simp [μS, S]⟩
  have hmeas_all : Measurable (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      (K_r δ r p.1 : ℂ) * eChar ((p.2.1 ^ c + p.2.2.1 ^ c + p.2.2.2 ^ c - η) * p.1)) := by
    unfold K_r eChar
    fun_prop
  have hint_prod : Integrable (fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
      (K_r δ r p.1 : ℂ) * eChar ((p.2.1 ^ c + p.2.2.1 ^ c + p.2.2.2 ^ c - η) * p.1))
      (volume.prod (μS.prod (μS.prod μS))) := by
    have hdom : Integrable (fun p : ℝ × (ℝ × (ℝ × ℝ)) => K_r δ r p.1 * (1 : ℝ))
        (volume.prod (μS.prod (μS.prod μS))) :=
      hK_int.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hmeas_all.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [hK_norm, mul_one]
  have hLHS : (∫ α : ℝ, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) =
      ∫ α : ℝ, ∫ t : ℝ × (ℝ × ℝ),
        (K_r δ r α : ℂ) * eChar ((t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η) * α) ∂(μS.prod (μS.prod μS)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    dsimp only
    rw [hexpand α]
    have hint_t : Integrable (fun t : ℝ × (ℝ × ℝ) =>
        (K_r δ r α : ℂ) * eChar ((t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η) * α))
        (μS.prod (μS.prod μS)) := by
      refine (integrable_const (K_r δ r α)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · unfold K_r eChar; fun_prop
      · rw [hK_norm]
    rw [integral_prod _ hint_t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ => ?_)
    have hint_t23 : Integrable (fun t : ℝ × ℝ =>
        (K_r δ r α : ℂ) * eChar ((t₁ ^ c + t.1 ^ c + t.2 ^ c - η) * α))
        (μS.prod μS) := by
      refine (integrable_const (K_r δ r α)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · unfold K_r eChar; fun_prop
      · rw [hK_norm]
    exact (integral_prod _ hint_t23).symm
  have hswap : (∫ α : ℝ, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) =
      ∫ t : ℝ × (ℝ × ℝ), (w (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η) : ℂ) ∂(μS.prod (μS.prod μS)) := by
    rw [hLHS, integral_integral_swap hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hinv := fourierInv_sinc_pow hδ hr (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η)
    simpa only [K_r, Complex.ofReal_pow] using hinv
  have hw_cont : Continuous w := by
    have hk : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    show Continuous (iterBox δ (2 * r - 1))
    rw [hk]
    exact continuous_iterBox_succ hδ (2 * r - 2)
  have hint_w : Integrable (fun t : ℝ × (ℝ × ℝ) => w (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η))
      (μS.prod (μS.prod μS)) := by
    refine (integrable_const (1 / (2 * δ))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact hw_cont.aestronglyMeasurable.comp_measurable (by fun_prop)
    · rw [Real.norm_of_nonneg (iterBox_nonneg hδ (2 * r - 1) _)]
      exact (iterBox_props hδ (2 * r - 1)).2.2.1 _
  have hre_swap : (∫ t : ℝ × (ℝ × ℝ), (w (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η) : ℂ) ∂(μS.prod (μS.prod μS))).re =
      ∫ t : ℝ × (ℝ × ℝ), w (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η) ∂(μS.prod (μS.prod μS)) := by
    have hc := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_w)
    simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using hc.symm
  rw [hswap, hre_swap, integral_prod _ hint_w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ => ?_)
  have hint_w23 : Integrable (fun t : ℝ × ℝ => w (t₁ ^ c + t.1 ^ c + t.2 ^ c - η)) (μS.prod μS) := by
    refine (integrable_const (1 / (2 * δ))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact hw_cont.aestronglyMeasurable.comp_measurable (by fun_prop)
    · rw [Real.norm_of_nonneg (iterBox_nonneg hδ (2 * r - 1) _)]
      exact (iterBox_props hδ (2 * r - 1)).2.2.1 _
  exact integral_prod _ hint_w23

lemma main_triple_integral_lower {X : ℕ} (hX : 100 ≤ X) {c η δ : ℝ}
    (hc1 : 1 < c) (hc2 : c < 15 / 14)
    (hη1 : 2 * (X : ℝ) ^ c ≤ η) (hη2 : η ≤ 2 * ((X + 1 : ℕ) : ℝ) ^ c)
    (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) (hsupp : (2 * r : ℝ) * δ ≤ (X : ℝ) ^ c / 20) :
    (1 / (100 * c)) * (X : ℝ) ^ (3 - c) ≤
      (∫ α : ℝ, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)).re := by
  rw [main_triple_fubini hδ hr]
  set a : ℝ := ((X / 2 : ℕ) : ℝ)
  set b : ℝ := (X : ℝ)
  have hb_pos : 0 < b := by show (0 : ℝ) < (X : ℝ); exact_mod_cast (by omega : 0 < X)
  have ha_pos : 0 < a := by show (0 : ℝ) < ((X / 2 : ℕ) : ℝ); exact_mod_cast (by omega : 0 < X / 2)
  have hab : a ≤ b := by show ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ); exact_mod_cast Nat.div_le_self X 2
  have ha_le_half : a ≤ b / 2 := by
    have h2 : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    have h2r : (2 : ℝ) * a ≤ b := by
      show (2 : ℝ) * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ)
      exact_mod_cast h2
    linarith
  set w : ℝ → ℝ := iterBox δ (2 * r - 1)
  have hw_nonneg : ∀ x, 0 ≤ w x := iterBox_nonneg hδ (2 * r - 1)
  have hw_cont : Continuous w := by
    have hk : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    show Continuous (iterBox δ (2 * r - 1))
    rw [hk]
    exact continuous_iterBox_succ hδ (2 * r - 2)
  have hw_mass : ∫ x, w x = 1 := (iterBox_props hδ (2 * r - 1)).2.1
  have hw_supp : ∀ x, (2 * r : ℝ) * δ < |x| → w x = 0 := by
    intro x hx
    apply (iterBox_props hδ (2 * r - 1)).2.2.2
    have h2r : (((2 * r - 1 : ℕ) : ℝ) + 1) = (2 * r : ℝ) := by
      have hle : 1 ≤ 2 * r := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    rwa [h2r]
  set lo : ℝ := (6 / 10 : ℝ) * b
  set hi : ℝ := (7 / 10 : ℝ) * b
  have hsub_Ioc : Set.Ioc lo hi ⊆ Set.Ioc a b := by
    intro t ht
    dsimp only [lo, hi] at ht
    exact ⟨by linarith [ht.1, ha_le_half, hb_pos], by linarith [ht.2, hb_pos]⟩
  have h06_pow : (57 / 100 : ℝ) ≤ (6 / 10 : ℝ) ^ c := by
    have h1 : (6 / 10 : ℝ) ^ (15 / 14 : ℝ) ≤ (6 / 10 : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc2.le
    have h2 : (95 / 100 : ℝ) ≤ (6 / 10 : ℝ) ^ (1 / 14 : ℝ) := by
      have hpow14 : (95 / 100 : ℝ) ^ (14 : ℕ) ≤ 6 / 10 := by norm_num
      calc (95 / 100 : ℝ) = ((95 / 100 : ℝ) ^ (14 : ℕ)) ^ (1 / 14 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (6 / 10 : ℝ) ^ (1 / 14 : ℝ) := Real.rpow_le_rpow (by positivity) hpow14 (by norm_num)
    have hsplit : (6 / 10 : ℝ) ^ (15 / 14 : ℝ) = (6 / 10 : ℝ) * (6 / 10 : ℝ) ^ (1 / 14 : ℝ) := by
      calc (6 / 10 : ℝ) ^ (15 / 14 : ℝ)
          = (6 / 10 : ℝ) ^ ((1 : ℝ) + 1 / 14) := by norm_num
        _ = (6 / 10 : ℝ) ^ (1 : ℝ) * (6 / 10 : ℝ) ^ (1 / 14 : ℝ) :=
            Real.rpow_add (by norm_num : (0 : ℝ) < 6 / 10) 1 (1 / 14)
        _ = (6 / 10 : ℝ) * (6 / 10 : ℝ) ^ (1 / 14 : ℝ) := by rw [Real.rpow_one]
    linarith
  have h07_pow : (7 / 10 : ℝ) ^ c ≤ 7 / 10 := by
    calc (7 / 10 : ℝ) ^ c ≤ (7 / 10 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc1.le
      _ = 7 / 10 := Real.rpow_one _
  have h05_pow : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ c ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc1.le
      _ = 1 / 2 := Real.rpow_one _
  have hη_upper : η ≤ (206 / 100 : ℝ) * b ^ c := by
    have hX1 : ((X + 1 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * b := by
      have h100 : (100 : ℝ) ≤ b := by show (100 : ℝ) ≤ (X : ℝ); exact_mod_cast hX
      push_cast; linarith
    have hpow : ((X + 1 : ℕ) : ℝ) ^ c ≤ (103 / 100 : ℝ) * b ^ c := by
      calc ((X + 1 : ℕ) : ℝ) ^ c ≤ ((101 / 100 : ℝ) * b) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hX1 (by linarith)
        _ = (101 / 100 : ℝ) ^ c * b ^ c := Real.mul_rpow (by norm_num) hb_pos.le
        _ ≤ (101 / 100 : ℝ) ^ (2 : ℝ) * b ^ c := by
            have h1 : (101 / 100 : ℝ) ^ c ≤ (101 / 100 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb_pos.le _)
        _ ≤ (103 / 100 : ℝ) * b ^ c := by
            have h1 : (101 / 100 : ℝ) ^ (2 : ℝ) ≤ 103 / 100 := by norm_num
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb_pos.le _)
    linarith
  have hinner : ∀ t₁ ∈ Set.Ioc lo hi, ∀ t₂ ∈ Set.Ioc lo hi,
      1 / (c * b ^ (c - 1)) ≤ ∫ t₃ in Set.Ioc a b, w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) := by
    intro t₁ ht₁ t₂ ht₂
    rw [← intervalIntegral.integral_of_le hab]
    have ht1_nn : 0 ≤ t₁ := by dsimp only [lo] at ht₁; linarith [ht₁.1, hb_pos]
    have ht2_nn : 0 ≤ t₂ := by dsimp only [lo] at ht₂; linarith [ht₂.1, hb_pos]
    set u : ℝ → ℝ := fun t => t₁ ^ c + t₂ ^ c + t ^ c - η
    have hderiv_u : ∀ t ∈ Set.uIcc a b, HasDerivAt u (c * t ^ (c - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h1 := Real.hasDerivAt_rpow_const (p := c) (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
      have h2 := ((hasDerivAt_const t (t₁ ^ c + t₂ ^ c)).add h1).sub_const η
      simpa only [u, Pi.add_apply, zero_add] using h2
    have hcont_u' : ContinuousOn (fun t : ℝ => c * t ^ (c - 1)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul
        (ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc a b))
          (fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne'))
    have hsub_var : ∫ t in a..b, w (u t) * (c * t ^ (c - 1)) = ∫ v in u a..u b, w v :=
      intervalIntegral.integral_comp_mul_deriv hderiv_u hcont_u' hw_cont
    have hrδ_pos : 0 < (2 * r : ℝ) * δ := by positivity
    have hbc_pos : 0 < b ^ c := Real.rpow_pos_of_pos hb_pos c
    have hua : u a < -(2 * r : ℝ) * δ := by
      have ht1_le : t₁ ^ c ≤ (7 / 10 : ℝ) * b ^ c := by
        calc t₁ ^ c ≤ ((7 / 10 : ℝ) * b) ^ c := Real.rpow_le_rpow ht1_nn ht₁.2 (by linarith)
          _ = (7 / 10 : ℝ) ^ c * b ^ c := Real.mul_rpow (by norm_num) hb_pos.le
          _ ≤ (7 / 10 : ℝ) * b ^ c := mul_le_mul_of_nonneg_right h07_pow (Real.rpow_nonneg hb_pos.le _)
      have ht2_le : t₂ ^ c ≤ (7 / 10 : ℝ) * b ^ c := by
        calc t₂ ^ c ≤ ((7 / 10 : ℝ) * b) ^ c := Real.rpow_le_rpow ht2_nn ht₂.2 (by linarith)
          _ = (7 / 10 : ℝ) ^ c * b ^ c := Real.mul_rpow (by norm_num) hb_pos.le
          _ ≤ (7 / 10 : ℝ) * b ^ c := mul_le_mul_of_nonneg_right h07_pow (Real.rpow_nonneg hb_pos.le _)
      have ha_pow : a ^ c ≤ (1 / 2 : ℝ) * b ^ c := by
        calc a ^ c ≤ ((1 / 2 : ℝ) * b) ^ c := Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
          _ = (1 / 2 : ℝ) ^ c * b ^ c := Real.mul_rpow (by norm_num) hb_pos.le
          _ ≤ (1 / 2 : ℝ) * b ^ c := mul_le_mul_of_nonneg_right h05_pow (Real.rpow_nonneg hb_pos.le _)
      dsimp only [u]; linarith
    have hub : (2 * r : ℝ) * δ < u b := by
      have ht1_ge : (57 / 100 : ℝ) * b ^ c ≤ t₁ ^ c := by
        calc (57 / 100 : ℝ) * b ^ c ≤ (6 / 10 : ℝ) ^ c * b ^ c :=
              mul_le_mul_of_nonneg_right h06_pow (Real.rpow_nonneg hb_pos.le _)
          _ = ((6 / 10 : ℝ) * b) ^ c := (Real.mul_rpow (by norm_num) hb_pos.le).symm
          _ ≤ t₁ ^ c := Real.rpow_le_rpow (by positivity) ht₁.1.le (by linarith)
      have ht2_ge : (57 / 100 : ℝ) * b ^ c ≤ t₂ ^ c := by
        calc (57 / 100 : ℝ) * b ^ c ≤ (6 / 10 : ℝ) ^ c * b ^ c :=
              mul_le_mul_of_nonneg_right h06_pow (Real.rpow_nonneg hb_pos.le _)
          _ = ((6 / 10 : ℝ) * b) ^ c := (Real.mul_rpow (by norm_num) hb_pos.le).symm
          _ ≤ t₂ ^ c := Real.rpow_le_rpow (by positivity) ht₂.1.le (by linarith)
      dsimp only [u]; linarith
    have hmass_sub : ∫ v in u a..u b, w v = 1 := by
      rw [intervalIntegral.integral_of_le (by linarith : u a ≤ u b), ← hw_mass]
      symm
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ Set.Ioc (u a) (u b)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        apply hw_supp
        rw [Set.mem_Ioc] at hv
        rcases lt_or_ge (u b) v with h1 | h1
        · rw [abs_of_pos (by linarith)]; linarith
        · have h2 : v ≤ u a := by by_contra hlt; exact hv ⟨lt_of_not_ge hlt, h1⟩
          rw [abs_of_nonpos (by linarith)]; linarith
    have hcb_pos : 0 < c * b ^ (c - 1) := by positivity
    have hcont_wu : ContinuousOn (fun t : ℝ => w (u t)) (Set.Icc a b) := by
      have hu_cont : ContinuousOn u (Set.Icc a b) := by
        dsimp only [u]
        exact (continuousOn_const.add
          (ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc a b))
            (fun s hs => Or.inl (lt_of_lt_of_le ha_pos hs.1).ne'))).sub continuousOn_const
      exact hw_cont.continuousOn.comp hu_cont (Set.mapsTo_univ _ _)
    have hstep : ∫ t in a..b, w (u t) * (c * t ^ (c - 1)) ≤
        (c * b ^ (c - 1)) * ∫ t in a..b, w (u t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht => ?_
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact hcont_wu.mul (by simpa only [Set.uIcc_of_le hab] using hcont_u')
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.mul hcont_wu
      · have hle_t : t ^ (c - 1) ≤ b ^ (c - 1) :=
          Real.rpow_le_rpow (le_trans ha_pos.le ht.1) ht.2 (by linarith)
        have hmul_le : c * t ^ (c - 1) ≤ c * b ^ (c - 1) :=
          mul_le_mul_of_nonneg_left hle_t (by linarith)
        calc w (u t) * (c * t ^ (c - 1)) ≤ w (u t) * (c * b ^ (c - 1)) :=
              mul_le_mul_of_nonneg_left hmul_le (hw_nonneg _)
          _ = c * b ^ (c - 1) * w (u t) := mul_comm _ _
    rw [hsub_var, hmass_sub] at hstep
    rw [div_le_iff₀ hcb_pos]
    linarith
  -- Integrate over t₁, t₂ ∈ Ioc lo hi
  set μS : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μS := ⟨by simp [μS]⟩
  have hint_w : Integrable (fun t : ℝ × (ℝ × ℝ) => w (t.1 ^ c + t.2.1 ^ c + t.2.2 ^ c - η))
      (μS.prod (μS.prod μS)) := by
    refine (integrable_const (1 / (2 * δ))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact hw_cont.aestronglyMeasurable.comp_measurable (by fun_prop)
    · rw [Real.norm_of_nonneg (hw_nonneg _)]
      exact (iterBox_props hδ (2 * r - 1)).2.2.1 _
  have hint_t1_real : IntegrableOn (fun t₁ : ℝ => ∫ t₂ in Set.Ioc a b, ∫ t₃ in Set.Ioc a b,
      w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η)) (Set.Ioc a b) := by
    have h1 := hint_w.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun t₁ => ?_)
    have hint_w23 : Integrable (fun t : ℝ × ℝ => w (t₁ ^ c + t.1 ^ c + t.2 ^ c - η)) (μS.prod μS) := by
      refine (integrable_const (1 / (2 * δ))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact hw_cont.aestronglyMeasurable.comp_measurable (by fun_prop)
      · rw [Real.norm_of_nonneg (hw_nonneg _)]
        exact (iterBox_props hδ (2 * r - 1)).2.2.1 _
    exact integral_prod _ hint_w23
  have hint_t2_real : ∀ t₁ : ℝ, IntegrableOn (fun t₂ : ℝ => ∫ t₃ in Set.Ioc a b,
      w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η)) (Set.Ioc a b) := by
    intro t₁
    have hint_w23 : Integrable (fun t : ℝ × ℝ => w (t₁ ^ c + t.1 ^ c + t.2 ^ c - η)) (μS.prod μS) := by
      refine (integrable_const (1 / (2 * δ))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact hw_cont.aestronglyMeasurable.comp_measurable (by fun_prop)
      · rw [Real.norm_of_nonneg (hw_nonneg _)]
        exact (iterBox_props hδ (2 * r - 1)).2.2.1 _
    exact hint_w23.integral_prod_left
  have hvol : volume.real (Set.Ioc lo hi) = b / 10 := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by dsimp only [lo, hi]; linarith)]
    dsimp only [lo, hi]; ring
  have hstep1 : ∫ t₁ in Set.Ioc lo hi, ∫ t₂ in Set.Ioc a b, ∫ t₃ in Set.Ioc a b,
      w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) ≤
      ∫ t₁ in Set.Ioc a b, ∫ t₂ in Set.Ioc a b, ∫ t₃ in Set.Ioc a b,
      w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) :=
    setIntegral_mono_set hint_t1_real
      (Filter.Eventually.of_forall fun t₁ => setIntegral_nonneg measurableSet_Ioc fun t₂ _ =>
        setIntegral_nonneg measurableSet_Ioc fun t₃ _ => hw_nonneg _)
      (Filter.Eventually.of_forall hsub_Ioc)
  have hstep2 : (1 / (100 * c)) * b ^ (3 - c) ≤
      ∫ t₁ in Set.Ioc lo hi, ∫ t₂ in Set.Ioc a b, ∫ t₃ in Set.Ioc a b,
      w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) := by
    have hconst_int : ∫ _t₁ in Set.Ioc lo hi, ((b / 10) * (1 / (c * b ^ (c - 1)))) =
        (1 / (100 * c)) * b ^ (3 - c) := by
      rw [setIntegral_const, smul_eq_mul, hvol]
      have hpow : b ^ (3 - c) = b * b / b ^ (c - 1) := by
        rw [show (3 - c : ℝ) = 2 - (c - 1) by ring, Real.rpow_sub hb_pos, Real.rpow_two, sq]
      rw [hpow]
      have hc0 : c ≠ 0 := by linarith
      have hbp0 : b ^ (c - 1) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      field_simp
      ring
    rw [← hconst_int]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_t1_real.mono_set hsub_Ioc) measurableSet_Ioc fun t₁ ht₁ => ?_
    have hstep2a : ∫ t₂ in Set.Ioc lo hi, ∫ t₃ in Set.Ioc a b, w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) ≤
        ∫ t₂ in Set.Ioc a b, ∫ t₃ in Set.Ioc a b, w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) :=
      setIntegral_mono_set (hint_t2_real t₁)
        (Filter.Eventually.of_forall fun t₂ => setIntegral_nonneg measurableSet_Ioc fun t₃ _ => hw_nonneg _)
        (Filter.Eventually.of_forall hsub_Ioc)
    have hstep2b : (b / 10) * (1 / (c * b ^ (c - 1))) ≤
        ∫ t₂ in Set.Ioc lo hi, ∫ t₃ in Set.Ioc a b, w (t₁ ^ c + t₂ ^ c + t₃ ^ c - η) := by
      have hconst2 : ∫ _t₂ in Set.Ioc lo hi, (1 / (c * b ^ (c - 1))) = (b / 10) * (1 / (c * b ^ (c - 1))) := by
        rw [setIntegral_const, smul_eq_mul, hvol]
      rw [← hconst2]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hint_t2_real t₁).mono_set hsub_Ioc) measurableSet_Ioc fun t₂ ht₂ => hinner t₁ ht₁ t₂ ht₂
    exact le_trans hstep2b hstep2a
  exact le_trans hstep2 hstep1

end TolevTernary
