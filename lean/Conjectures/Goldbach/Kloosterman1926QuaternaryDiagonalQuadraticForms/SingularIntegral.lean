import Mathlib
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.ThetaCoefficient

namespace KloostermanQuaternary

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

noncomputable section

private theorem integrableOn_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm] using
      (Real.GammaIntegral_convergent (s := 2) (by norm_num))
  have h' : IntegrableOn (fun x : ℝ => s⁻¹ * (s * x * Real.exp (-(s * x)))) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => x * Real.exp (-x)) 0 hs).mpr (by simpa using h)).const_mul s⁻¹
  refine h'.congr_fun ?_ measurableSet_Ioi
  intro x _
  simp only [neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private theorem integrableOn_mul_cexp_Ioi {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * Complex.exp (a * x)) (Ioi 0) := by
  apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
  refine (integrableOn_mul_exp_neg_Ioi (neg_pos.mpr ha)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp [Complex.norm_exp, Complex.mul_re, abs_of_pos (mem_Ioi.mp hx)]

private theorem integral_mul_cexp_Ioi {a : ℂ} (ha : a.re < 0) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) * Complex.exp (a * x)) = (a ^ 2)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  let f : ℝ → ℂ := fun x => ((x : ℂ) / a - (a ^ 2)⁻¹) * Complex.exp (a * x)
  have hderiv (x : ℝ) :
      HasDerivAt f ((x : ℂ) * Complex.exp (a * x)) x := by
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
      (hasDerivAt_id (x : ℂ)).comp_ofReal
    have h1 := (hx.div_const a).sub_const ((a ^ 2)⁻¹)
    have h2 := (hx.const_mul a).cexp
    convert h1.mul h2 using 1
    field_simp
    ring
  have htop : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(-a.re) * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-a.re) (neg_pos.mpr ha)
    have h2 : Tendsto (fun x : ℝ => Real.exp (a.re * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
    refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ =>
      ‖a‖⁻¹ * (x * Real.exp (a.re * x)) + ‖(a ^ 2)⁻¹‖ * Real.exp (a.re * x)) atTop (𝓝 0) from ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc
        ‖f x‖ = ‖(x : ℂ) / a - (a ^ 2)⁻¹‖ * Real.exp (a.re * x) := by
          simp [f, Complex.norm_exp, Complex.mul_re]
        _ ≤ (‖(x : ℂ) / a‖ + ‖(a ^ 2)⁻¹‖) * Real.exp (a.re * x) :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
        _ = _ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; ring
    · simpa only [neg_neg, mul_zero, zero_add] using
        (h1.const_mul ‖a‖⁻¹).add (h2.const_mul ‖(a ^ 2)⁻¹‖)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x)
    (integrableOn_mul_cexp_Ioi ha) htop]
  simp [f]

private def archimedeanDensity (s : ℝ) (x : ℝ) : ℂ :=
  (max x 0 : ℝ) * Complex.exp (-(s : ℂ) * x)

private theorem continuous_archimedeanDensity (s : ℝ) : Continuous (archimedeanDensity s) := by
  unfold archimedeanDensity
  fun_prop

private theorem integrable_archimedeanDensity {s : ℝ} (hs : 0 < s) :
    Integrable (archimedeanDensity s) := by
  have h : archimedeanDensity s =
      (Ioi 0).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (-(s : ℂ) * x)) := by
    ext x
    by_cases hx : 0 < x
    · simp [archimedeanDensity, hx, max_eq_left hx.le]
    · simp [archimedeanDensity, hx, max_eq_right (le_of_not_gt hx)]
  rw [h, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_mul_cexp_Ioi (by simpa)

private theorem fourier_archimedeanDensity {s : ℝ} (hs : 0 < s) (u : ℝ) :
    𝓕 (archimedeanDensity s) u = (((s : ℂ) + 2 * (Real.pi : ℂ) * I * u) ^ 2)⁻¹ := by
  let a : ℂ := -(s : ℂ) - 2 * (Real.pi : ℂ) * I * u
  have ha : a.re < 0 := by simpa [a, Complex.mul_re, Complex.mul_im]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h : (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * x * u) : ℂ) * I) • archimedeanDensity s x)
      = (Ioi 0).indicator (fun x : ℝ => (x : ℂ) * Complex.exp (a * x)) := by
    ext x
    by_cases hx : 0 < x
    · simp only [archimedeanDensity, max_eq_left hx.le, smul_eq_mul, mem_Ioi, hx, indicator_of_mem]
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast
      congr 2
      dsimp [a]
      ring
    · simp [archimedeanDensity, hx, max_eq_right (le_of_not_gt hx)]
  rw [h, integral_indicator measurableSet_Ioi, integral_mul_cexp_Ioi ha]
  congr 1
  dsimp [a]
  ring

private theorem integrable_fourier_archimedeanDensity {s : ℝ} (hs : 0 < s) :
    Integrable (𝓕 (archimedeanDensity s)) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hπ : 2 * Real.pi / s ≠ 0 := by positivity
  have h := (integrable_inv_one_add_mul_sq hπ).const_mul (s ^ 2)⁻¹
  have hcont : Continuous (𝓕 (archimedeanDensity s)) := by
    rw [show 𝓕 (archimedeanDensity s) = _ from funext (fourier_archimedeanDensity hs)]
    refine Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero 2 ?_
    intro hzero
    have hzeroRe := congrArg Complex.re hzero
    simp [Complex.mul_re, Complex.mul_im, hs0] at hzeroRe
  apply (integrable_norm_iff hcont.aestronglyMeasurable).mp
  refine h.congr (ae_of_all _ fun u => ?_)
  dsimp only
  rw [fourier_archimedeanDensity hs, norm_inv, norm_pow, Complex.sq_norm]
  have heq : Complex.normSq ((s : ℂ) + 2 * (Real.pi : ℂ) * I * u) =
      s ^ 2 + (2 * Real.pi * u) ^ 2 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  rw [heq]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The integral of the zero dual frequency, with the coefficient factor removed. -/
theorem integral_archimedeanKernel {s N : ℝ} (hs : 0 < s) (hN : 0 ≤ N) :
    (∫ u : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * I * N * u) *
        (((s : ℂ) - 2 * (Real.pi : ℂ) * I * u) ^ 2)⁻¹) =
      (N : ℂ) * Complex.exp (-(s : ℂ) * N) := by
  have hf := Continuous.fourierInv_fourier_eq (continuous_archimedeanDensity s)
    (integrable_archimedeanDensity hs) (integrable_fourier_archimedeanDensity hs)
  have h := congrFun hf N
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  simp only [fourier_archimedeanDensity hs, archimedeanDensity, max_eq_left hN, smul_eq_mul] at h
  let g : ℝ → ℂ := fun u => Complex.exp ((↑(-2 * Real.pi * u * -N) : ℂ) * I) *
    (((s : ℂ) + 2 * (Real.pi : ℂ) * I * u) ^ 2)⁻¹
  change (∫ u, g u) = _ at h
  rw [← h, ← integral_neg_eq_self g volume]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [g]
  push_cast
  congr 2 <;> ring

theorem diagonalGaussianFactor_eq (A : Fin 4 → ℕ) :
    diagonalGaussianFactor A = (((∏ i, Real.sqrt (A i : ℝ))⁻¹ : ℝ) : ℂ) := by
  unfold diagonalGaussianFactor
  rw [Complex.ofReal_inv, Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  norm_num

theorem integral_gaussianArcKernel {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∫ u : ℝ, ((gaussianArcParameter s u) ^ 2)⁻¹ * circleCharacter (-(N : ℤ)) u) =
      ((Real.pi ^ 2 * N * Real.exp (-Real.pi * s * N) : ℝ) : ℂ) := by
  have h := integral_archimedeanKernel (s := Real.pi * s) (N := (N : ℝ))
    (mul_pos Real.pi_pos hs) (Nat.cast_nonneg N)
  have hu (u : ℝ) :
      ((gaussianArcParameter s u) ^ 2)⁻¹ * circleCharacter (-(N : ℤ)) u =
        ((Real.pi : ℂ) ^ 2) * (Complex.exp (-2 * (Real.pi : ℂ) * I * (N : ℝ) * u) *
          ((((Real.pi * s : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * I * u) ^ 2)⁻¹) := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [gaussianArcParameter, circleCharacter, Int.cast_neg, Int.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [show -2 * (Real.pi : ℂ) * I * N * u = -(N : ℂ) * (2 * (Real.pi : ℂ) * I) * u by ring]
    rw [show (Real.pi : ℂ) * s - 2 * (Real.pi : ℂ) * I * u =
      (Real.pi : ℂ) * ((s : ℂ) - 2 * I * u) by ring, mul_pow, mul_inv]
    field_simp
  simp_rw [hu]
  rw [MeasureTheory.integral_const_mul, h]
  push_cast
  simp only [neg_mul, mul_assoc]

def arcKernel (N : ℤ) (s t : ℝ) : ℂ :=
  ((gaussianArcParameter s t) ^ 2)⁻¹ * circleCharacter (-N) t

private theorem arcKernel_norm (N : ℤ) (s t : ℝ) :
    ‖arcKernel N s t‖ = ‖(((s : ℂ) - 2 * I * t) ^ 2)⁻¹‖ := by
  unfold arcKernel gaussianArcParameter
  rw [norm_mul, show ‖circleCharacter (-N) t‖ = 1 by
    simp [circleCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im], mul_one]

private theorem continuous_arcKernel (N : ℤ) {s : ℝ} (hs : 0 < s) :
    Continuous (arcKernel N s) := by
  unfold arcKernel gaussianArcParameter circleCharacter
  apply Continuous.mul
  · refine Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero 2 ?_
    intro he
    have hre := congrArg Complex.re he
    simp [Complex.mul_re, hs.ne'] at hre
  · fun_prop

theorem arcKernel_cutoff_error {N : ℤ} {s L B : ℝ} (hs : 0 < s) (hL : 0 < L)
    (W : ℝ → ℂ) (hW : Measurable W) (T : ℂ) (hT : ‖T‖ ≤ B)
    (hBW : ∀ t, ‖W t‖ ≤ B) (hsmall : ∀ t, |t| < L → W t = T) :
    ‖(∫ t : ℝ, arcKernel N s t * W t) -
      T * (∫ t : ℝ, arcKernel N s t)‖ ≤ B / L := by
  let g : ℝ → ℝ := fun t => ‖(((s : ℂ) - 2 * I * t) ^ 2)⁻¹‖
  let J := {t : ℝ | L ≤ |t|}
  have hJ : MeasurableSet J := measurableSet_le measurable_const continuous_abs.measurable
  have hgi : Integrable g := gaussianArc_integrable_inv_sq_norm hs
  have hcont := continuous_arcKernel N hs
  have hint (F : ℝ → ℂ) (hF : Measurable F) (hBF : ∀ t, ‖F t‖ ≤ B) :
      Integrable fun t => arcKernel N s t * F t := by
    apply ((hgi.const_mul B).mono'
      (hcont.measurable.mul hF).aestronglyMeasurable)
    filter_upwards with t
    change ‖arcKernel N s t * F t‖ ≤ B * g t
    rw [norm_mul, arcKernel_norm, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBF t) (norm_nonneg _)
  have hbound (t : ℝ) : ‖arcKernel N s t * (W t - T)‖ ≤ J.indicator (fun t => (2 * B) * g t) t := by
    by_cases ht : t ∈ J
    · rw [Set.indicator_of_mem ht, norm_mul, arcKernel_norm, mul_comm (2 * B)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      linarith [hBW t]
    · have hlt : |t| < L := lt_of_not_ge ht
      simp [Set.indicator_of_notMem ht, hsmall t hlt]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub (hint W hW hBW)]
  · simp_rw [mul_comm T (arcKernel N s _), ← mul_sub]
    calc
      _ ≤ ∫ t, J.indicator (fun t => (2 * B) * g t) t :=
        norm_integral_le_of_norm_le ((hgi.const_mul _).indicator hJ) (ae_of_all _ hbound)
      _ = (2 * B) * ∫ t in J, g t := by
        rw [integral_indicator hJ, MeasureTheory.integral_const_mul]
      _ ≤ (2 * B) * (1 / (2 * L)) :=
        mul_le_mul_of_nonneg_left (gaussianArc_two_sided_tail hs hL)
          (by linarith [norm_nonneg T])
      _ = _ := by field_simp
  · simpa only [mul_comm T] using hint (fun _ => T) measurable_const (fun _ => hT)


def gaussianMainConstant (A : Fin 4 → ℕ) : ℝ :=
  ((∏ i, Real.sqrt (A i : ℝ))⁻¹) * Real.pi ^ 2 * Real.exp (-2 * Real.pi)

theorem gaussianMainConstant_pos (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    0 < gaussianMainConstant A := by
  have hprod : 0 < ∏ i, Real.sqrt (A i : ℝ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by exact_mod_cast (hA i))
  unfold gaussianMainConstant
  positivity

theorem gaussianMainConstant_identity (A : Fin 4 → ℕ) {N : ℕ} (hN : 0 < N) :
    diagonalGaussianFactor A * (∫ u : ℝ, arcKernel N (2 / (N : ℝ)) u) =
      (gaussianMainConstant A : ℂ) * N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold arcKernel
  rw [integral_gaussianArcKernel (by positivity), diagonalGaussianFactor_eq,
    gaussianMainConstant]
  have he : -Real.pi * (2 / (N : ℝ)) * N = -2 * Real.pi := by
    field_simp
  rw [he]
  push_cast
  ring

private theorem twoSidedFareyCutoff_small {q Q : ℕ} [NeZero q] (hq : q ≤ Q)
    {t : ℝ} (ht : |t| ≤ 1 / (2 * (q : ℝ) * Q)) :
    twoSidedFareyCutoff Q q t = fun _ => 1 := by
  funext h
  by_cases hsign : 0 ≤ t
  · have ht' : t ≤ fareyRightArcRadius Q q h :=
      (le_abs_self t).trans (ht.trans (farey_width_bounds hq _).1)
    simp [twoSidedFareyCutoff, weightedArcCutoff, hsign, ht']
  · have ht' : -t ≤ fareyLeftArcRadius Q q h :=
      (neg_le_abs t).trans (ht.trans (farey_width_bounds hq _).1)
    simp [twoSidedFareyCutoff, weightedArcCutoff, hsign, ht']

private theorem twoSidedFareyCutoff_large {q Q : ℕ} [NeZero q] (hq : q ≤ Q)
    {t : ℝ} (ht : 1 / ((q : ℝ) * (Q + 1)) < |t|) :
    twoSidedFareyCutoff Q q t = fun _ => 0 := by
  funext h
  by_cases hsign : 0 ≤ t
  · rw [abs_of_nonneg hsign] at ht
    have ht' : ¬ t ≤ fareyRightArcRadius Q q h :=
      not_le.mpr ((farey_width_bounds hq _).2.trans_lt ht)
    simp [twoSidedFareyCutoff, weightedArcCutoff, hsign, ht']
  · rw [abs_of_nonpos (le_of_not_ge hsign)] at ht
    have ht' : ¬ -t ≤ fareyLeftArcRadius Q q h :=
      not_le.mpr ((farey_width_bounds hq _).2.trans_lt ht)
    simp [twoSidedFareyCutoff, weightedArcCutoff, hsign, ht']

private theorem measurable_weightedArcDual_twoSided (A : Fin 4 → ℕ) (N : ℤ)
    (Q q : ℕ) [NeZero q] (m : Fin 4 → ℤ) :
    Measurable (fun t => weightedArcDual q A N (twoSidedFareyCutoff Q q t) m) := by
  classical
  unfold weightedArcDual
  apply Finset.measurable_fun_sum
  intro h _
  apply Measurable.mul _ measurable_const
  unfold twoSidedFareyCutoff weightedArcCutoff
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_id.neg measurable_const)
      measurable_const measurable_const

private theorem weightedArcDual_one_zero (A : Fin 4 → ℕ) (N q : ℕ) [NeZero q] :
    ((q : ℂ) ^ 4)⁻¹ * weightedArcDual q A N (fun _ => 1) 0 = singularCoefficientNat A N q := by
  rw [singularCoefficientNat_of_neZero]
  simp [weightedArcDual, arcDualCoefficient, primitiveGaussCoefficient, diagonalGaussFrequency,
    mul_comm, div_eq_mul_inv]

private theorem fareyOrder_le_sqrt (N : ℕ) : (N.sqrt : ℝ) ≤ Real.sqrt N := by
  apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
  exact_mod_cast Nat.sqrt_le' N

private theorem weightedArcMainTerm_as_integral {N q : ℕ} [NeZero q] (hqN : q ≤ N.sqrt)
    (A : Fin 4 → ℕ) (s : ℝ) :
    let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
    (∫ t in -U..U, weightedArcMainTerm q A N s t (twoSidedFareyCutoff N.sqrt q t)) =
      (((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A) * ∫ t : ℝ,
        arcKernel N s t * weightedArcDual q A N (twoSidedFareyCutoff N.sqrt q t) 0 := by
  let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
  let W : ℝ → ℂ := fun t => weightedArcDual q A N (twoSidedFareyCutoff N.sqrt q t) 0
  let pref := ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A
  have hU : 0 ≤ U := by dsimp [U]; positivity
  change (∫ t in -U..U, weightedArcMainTerm q A N s t (twoSidedFareyCutoff N.sqrt q t)) =
    pref * ∫ t : ℝ, arcKernel N s t * W t
  have hterm (t : ℝ) :
      weightedArcMainTerm q A N s t (twoSidedFareyCutoff N.sqrt q t) =
        pref * (arcKernel N s t * W t) := by
    simp only [weightedArcMainTerm, arcKernel, pref, W, mul_assoc]
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith : -U ≤ U),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have ht' : U < |t| := lt_of_not_ge fun hh => ht (abs_le.mp hh)
  unfold W
  rw [twoSidedFareyCutoff_large hqN ht']
  simp [weightedArcDual]

section

open Finset

def quaternaryFareyWeight (A : Fin 4 → ℕ) (N q : ℕ) : ℝ :=
  let s := fareyGoodPart (2 * ∏ i, A i).primeFactors q
  (3 + 2 * Real.log q) * (s.divisors.card : ℝ) * (Real.sqrt (s.gcd N : ℕ) / Real.sqrt s)

private theorem farey_weight_power_le {N : ℕ} (hN : 0 < N) :
    Real.sqrt (N : ℝ) * ((N.sqrt : ℝ) ^ (1 / 2 + (1 / 64 + 1 / 64) : ℝ) * (N : ℝ) ^ (1 / 64 : ℝ)) ≤
      (N : ℝ) ^ (15 / 16 : ℝ) := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : (N.sqrt : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt
  have hQpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by norm_num : (0 : ℝ) ≤ 1 / 2 + (1 / 64 + 1 / 64))
  rw [← Real.rpow_mul hN₀.le] at hQpow
  calc
    _ ≤ Real.sqrt (N : ℝ) * ((N : ℝ) ^ (17 / 64 : ℝ) * (N : ℝ) ^ (1 / 64 : ℝ)) := by
      norm_num at hQpow ⊢
      gcongr
    _ = (N : ℝ) ^ (25 / 32 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

private theorem farey_tail_power_le {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * ((N : ℝ) ^ (1 / 64 : ℝ) * (N.sqrt : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      2 * (N : ℝ) ^ (15 / 16 : ℝ) := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ₁ : (1 : ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hQ : Real.sqrt (N : ℝ) / 2 ≤ N.sqrt := by
    linarith [Real.real_sqrt_le_nat_sqrt_succ (a := N)]
  have hpow : (N.sqrt : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    calc
      _ ≤ (Real.sqrt (N : ℝ) / 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hQ (by norm_num)
      _ = (N : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hN₀.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
        norm_num
      _ ≤ _ := by
        rw [mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) ^ (1 / 64 : ℝ) * (2 * (N : ℝ) ^ (-(1 / 8 : ℝ)))) := by gcongr
    _ = 2 * (N : ℝ) ^ (57 / 64 : ℝ) := by
      have heq : (N : ℝ) * ((N : ℝ) ^ (1 / 64 : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ))) =
          (N : ℝ) ^ (57 / 64 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
        norm_num
      rw [← heq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)) (by norm_num)

private theorem singular_series_prefix_tail (F : ℕ → ℂ) (hf : Summable F) (h0 : F 0 = 0) (Q : ℕ) :
    ∑' q, F q = (∑ q ∈ Finset.Icc 1 Q, F q) + ∑' q, if Q < q then F q else 0 := by
  let R := Finset.Icc 0 Q
  have hsplit := hf.sum_add_tsum_compl (s := R)
  have hcompl : (↑R : Set ℕ)ᶜ = {q | Q < q} := by ext q; simp [R]
  rw [hcompl, tsum_subtype ({q : ℕ | Q < q} : Set ℕ) F] at hsplit
  have hrs : R = insert 0 (Finset.Icc 1 Q) := by ext q; simp [R]; omega
  rw [hrs, sum_insert (by simp), h0, zero_add] at hsplit
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hsplit.symm

set_option maxHeartbeats 1000000 in
/-- Sum the fixed-denominator errors and complete the singular series. -/
theorem quaternary_farey_aggregate (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (U : ℕ → ℕ → ℂ)
    (hU : ∀ {N q : ℕ}, 0 < N → q ∈ Finset.Icc 1 N.sqrt →
      ‖U N q - (K : ℂ) * (N : ℂ) * singularCoefficientNat A N q‖ ≤
        C * Real.sqrt (N : ℝ) * quaternaryFareyWeight A N q) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ}, 0 < N →
      ‖(∑ q ∈ Finset.Icc 1 N.sqrt, U N q) -
        (K : ℂ) * (N : ℂ) * (∑' q, singularCoefficientNat A N q)‖ ≤
        B * (N : ℝ) ^ (15 / 16 : ℝ) := by
  classical
  let S := (2 * ∏ i, A i).primeFactors
  obtain ⟨L, hL, hW⟩ := sum_farey_weil_weights_le S (δ := 1 / 64) (by norm_num)
  obtain ⟨M, hM, hT⟩ := singularCoefficientNat_summable_tail A hA (δ := 1 / 64) (by norm_num)
  refine ⟨1 + C * L + 2 * K * M, by positivity, fun {N} hN => ?_⟩
  let Q := N.sqrt
  let F (q : ℕ) := singularCoefficientNat A N q
  let J : ℂ := (K : ℂ) * (N : ℂ)
  let σ : ℂ := ∑ q ∈ Finset.Icc 1 Q, F q
  let T : ℂ := ∑' q, if Q < q then F q else 0
  let a : ℂ := ∑ q ∈ Finset.Icc 1 Q, U N q
  have hQ : 0 < Q := Nat.sqrt_pos.mpr hN
  have hJ : ‖J‖ = K * (N : ℝ) := by simp [J, abs_of_nonneg hK]
  obtain ⟨hF, htail⟩ := hT hN
  have hsplit : ∑' q, F q = σ + T := singular_series_prefix_tail F hF.of_norm (by simp [F, singularCoefficientNat]) Q
  have hAerr : ‖a - J * σ‖ ≤ C * L * (N : ℝ) ^ (15 / 16 : ℝ) := by
    change ‖(∑ q ∈ Finset.Icc 1 Q, U N q) - J * (∑ q ∈ Finset.Icc 1 Q, F q)‖ ≤ _
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖U N q - J * F q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, C * Real.sqrt (N : ℝ) * quaternaryFareyWeight A N q :=
        sum_le_sum fun q hq => hU hN hq
      _ = C * Real.sqrt (N : ℝ) * ∑ q ∈ Finset.Icc 1 Q, quaternaryFareyWeight A N q := by rw [mul_sum]
      _ ≤ C * Real.sqrt (N : ℝ) * (L * ((Q : ℝ) ^ (1 / 2 + (1 / 64 + 1 / 64) : ℝ) * (N : ℝ) ^ (1 / 64 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [quaternaryFareyWeight, S, mul_assoc] using hW hN hQ
      _ ≤ _ := by
        rw [show C * Real.sqrt (N : ℝ) *
          (L * ((Q : ℝ) ^ (1 / 2 + (1 / 64 + 1 / 64) : ℝ) * (N : ℝ) ^ (1 / 64 : ℝ))) =
            C * L * (Real.sqrt (N : ℝ) * ((Q : ℝ) ^ (1 / 2 + (1 / 64 + 1 / 64) : ℝ) * (N : ℝ) ^ (1 / 64 : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_left (farey_weight_power_le hN) (by positivity)
  have hTnorm : ‖T‖ ≤ M * (N : ℝ) ^ (1 / 64 : ℝ) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hss : Summable (fun q => ‖if Q < q then F q else 0‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by
        by_cases hq : Q < q
        · rw [ite_eq_left hq]
        · rw [ite_eq_right hq, norm_zero]
          exact norm_nonneg _) hF
    refine (norm_tsum_le_tsum_norm hss).trans ?_
    simpa only [apply_ite norm, norm_zero] using htail hQ
  have hTerr : ‖J * T‖ ≤ 2 * K * M * (N : ℝ) ^ (15 / 16 : ℝ) := by
    rw [norm_mul, hJ]
    calc
      _ ≤ K * (N : ℝ) * (M * (N : ℝ) ^ (1 / 64 : ℝ) * (Q : ℝ) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hTnorm (by positivity)
      _ = K * M * ((N : ℝ) * ((N : ℝ) ^ (1 / 64 : ℝ) * (Q : ℝ) ^ (-(1 / 4 : ℝ)))) := by ring
      _ ≤ _ := by
        rw [show 2 * K * M * (N : ℝ) ^ (15 / 16 : ℝ) = K * M * (2 * (N : ℝ) ^ (15 / 16 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (farey_tail_power_le hN) (by positivity)
  change ‖a - J * (∑' q, F q)‖ ≤ _
  rw [hsplit, show a - J * (σ + T) = (a - J * σ) - J * T by ring]
  calc
    _ ≤ ‖a - J * σ‖ + ‖J * T‖ := norm_sub_le ..
    _ ≤ C * L * (N : ℝ) ^ (15 / 16 : ℝ) + 2 * K * M * (N : ℝ) ^ (15 / 16 : ℝ) := add_le_add hAerr hTerr
    _ ≤ _ := by nlinarith only [Real.rpow_nonneg (Nat.cast_nonneg N) (15 / 16 : ℝ)]

end

private theorem weightedArcMainTerm_twoSided_error_le (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) {N q : ℕ} [NeZero q] (hN : 0 < N) (hqN : q ≤ N.sqrt) :
    let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
    ‖(∫ t in -U..U, weightedArcMainTerm q A N (2 / (N : ℝ)) t
        (twoSidedFareyCutoff N.sqrt q t)) -
      (gaussianMainConstant A : ℂ) * N * singularCoefficientNat A N q‖ ≤
      (2 * ‖diagonalGaussianFactor A‖ * (∏ i, Real.sqrt (2 * (A i : ℝ)))) *
        Real.sqrt N * archimedeanArcWeight A N q := by
  let L : ℝ := 1 / (2 * (q : ℝ) * (N.sqrt : ℝ))
  let s : ℝ := 2 / (N : ℝ)
  let W : ℝ → ℂ := fun t => weightedArcDual q A N (twoSidedFareyCutoff N.sqrt q t) 0
  let T := weightedArcDual q A N (fun _ => 1) 0
  let B := archimedeanGaussBound A N q
  let pref := ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : (0 : ℝ) < N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hWT (t : ℝ) (ht : |t| < L) : W t = T := by
    unfold W T
    rw [twoSidedFareyCutoff_small hqN ht.le]
  have hWB (t : ℝ) : ‖W t‖ ≤ B := weightedArcDual_twoSided_bound N.sqrt q hqN A hA N t 0
  have hTB : ‖T‖ ≤ B := weightedArcDual_one_bound N.sqrt q hqN A hA N 0
  have htail := arcKernel_cutoff_error (N := (N : ℤ)) hs hL W
    (measurable_weightedArcDual_twoSided A N N.sqrt q 0) T hTB hWB hWT
  have hfull :
      pref * (T * ∫ t : ℝ, arcKernel N s t) =
        (gaussianMainConstant A : ℂ) * N * singularCoefficientNat A N q := by
    calc
      _ = (((q : ℂ) ^ 4)⁻¹ * T) *
          (diagonalGaussianFactor A * ∫ t : ℝ, arcKernel N s t) := by unfold pref; ring
      _ = _ := by
        rw [show ((q : ℂ) ^ 4)⁻¹ * T = singularCoefficientNat A N q from
          weightedArcDual_one_zero A N q, gaussianMainConstant_identity A hN]
        ring
  dsimp only
  rw [weightedArcMainTerm_as_integral hqN A s]
  change ‖pref * (∫ t : ℝ, arcKernel N s t * W t) -
    (gaussianMainConstant A : ℂ) * N * singularCoefficientNat A N q‖ ≤ _
  rw [← hfull, ← mul_sub, norm_mul]
  calc
    _ ≤ ‖pref‖ * (B / L) := mul_le_mul_of_nonneg_left htail (norm_nonneg _)
    _ = (2 * ‖diagonalGaussianFactor A‖ * (∏ i, Real.sqrt (2 * (A i : ℝ)))) *
        (N.sqrt : ℝ) * archimedeanArcWeight A N q := by
      simp only [pref, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, B,
        archimedeanGaussBound, L]
      field_simp
    _ ≤ _ := by
      gcongr
      · exact archimedeanArcWeight_nonneg A N q
      · exact fareyOrder_le_sqrt N

private def quaternaryFareyIntegral (A : Fin 4 → ℕ) (N q : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
    ∫ t in -U..U, weightedArcTerm q A N (2 / (N : ℝ)) t (twoSidedFareyCutoff N.sqrt q t)

private theorem quaternaryFareyIntegral_error (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N q : ℕ}, 0 < N → q ∈ Finset.Icc 1 N.sqrt →
      ‖quaternaryFareyIntegral A N q - (gaussianMainConstant A : ℂ) * N *
        singularCoefficientNat A N q‖ ≤ C * Real.sqrt N * quaternaryFareyWeight A N q := by
  obtain ⟨C, hC, hnon⟩ := weightedArcTerm_modulus_nonzero_error_le A hA
  let C₀ := 2 * ‖diagonalGaussianFactor A‖ * (∏ i, Real.sqrt (2 * (A i : ℝ)))
  refine ⟨C + C₀, by positivity, ?_⟩
  intro N q hN hq
  obtain ⟨hq₁, hqN⟩ := Finset.mem_Icc.mp hq
  have hq₀ : q ≠ 0 := by omega
  let : NeZero q := ⟨hq₀⟩
  let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
  let s : ℝ := 2 / (N : ℝ)
  let W := twoSidedFareyCutoff N.sqrt q
  let F := weightedArcTerm q A N s
  let M := weightedArcMainTerm q A N s
  let P := (gaussianMainConstant A : ℂ) * N * singularCoefficientNat A N q
  have hs : 0 < s := by dsimp [s]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hFi := (intervalIntegral_twoSidedFareyCutoff N.sqrt q F hU
    (intervalIntegrable_weightedArcTerm_cutoff q A hA N hs (fun t => -t) continuous_neg
      (fareyLeftArcRadius N.sqrt q) 0 U)
    (intervalIntegrable_weightedArcTerm_cutoff q A hA N hs id continuous_id
      (fareyRightArcRadius N.sqrt q) 0 U)).1
  have hMi := (intervalIntegral_twoSidedFareyCutoff N.sqrt q M hU
    (intervalIntegrable_weightedArcMainTerm_cutoff q A N hs (fun t => -t) continuous_neg
      (fareyLeftArcRadius N.sqrt q) 0 U)
    (intervalIntegrable_weightedArcMainTerm_cutoff q A N hs id continuous_id
      (fareyRightArcRadius N.sqrt q) 0 U)).1
  have h1 := hnon q N hN hqN
  change ‖∫ t in -U..U, F t (W t) - M t (W t)‖ ≤ _ at h1
  rw [intervalIntegral.integral_sub hFi hMi] at h1
  have h0 := weightedArcMainTerm_twoSided_error_le A hA hN hqN
  change ‖(∫ t in -U..U, M t (W t)) - P‖ ≤
    C₀ * Real.sqrt N * archimedeanArcWeight A N q at h0
  rw [quaternaryFareyIntegral, dite_eq_right hq₀]
  change ‖(∫ t in -U..U, F t (W t)) - P‖ ≤ _
  calc
    _ ≤ ‖(∫ t in -U..U, F t (W t)) - (∫ t in -U..U, M t (W t))‖ +
        ‖(∫ t in -U..U, M t (W t)) - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      change _ ≤ (C + C₀) * Real.sqrt N * archimedeanArcWeight A N q
      rw [right_distrib, right_distrib]
      exact add_le_add h1 h0

theorem quaternaryWeightedAsymptotic (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ}, 0 < N →
      ‖(diagonalRepresentationCount A hA N : ℂ) * (Real.exp (-2 * Real.pi) : ℂ) -
        (gaussianMainConstant A : ℂ) * N * (∑' q, singularCoefficientNat A N q)‖ ≤
        B * (N : ℝ) ^ (15 / 16 : ℝ) := by
  obtain ⟨C, hC, hCbound⟩ := quaternaryFareyIntegral_error A hA
  obtain ⟨B, hB, hsum⟩ := quaternary_farey_aggregate A hA (gaussianMainConstant_pos A hA).le
    hC (quaternaryFareyIntegral A) hCbound
  refine ⟨B, hB.le, fun {N} hN => ?_⟩
  let s : ℝ := 2 / (N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < s := by dsimp [s]; positivity
  have hQ : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr hN
  have hExact :
      (diagonalRepresentationCount A hA N : ℂ) * (Real.exp (-2 * Real.pi) : ℂ) =
        ∑ q ∈ Finset.Icc 1 N.sqrt, quaternaryFareyIntegral A N q := by
    have he := integral_thetaProduct A hA s hs (N : ℤ)
    have hexp : -Real.pi * s * ((N : ℤ) : ℝ) = -2 * Real.pi := by
      simp only [Int.cast_natCast, s]
      field_simp
    rw [hexp] at he
    rw [← he, integral_thetaIntegrand_farey_two_sided hQ A hA N hs]
    have hchange : Finset.Ico 1 (N.sqrt + 1) = Finset.Icc 1 N.sqrt := by
      ext q
      simp
    have hlen : N.sqrt + 1 - 1 = N.sqrt := by omega
    have hshift :
        (∑ q ∈ Finset.range N.sqrt, quaternaryFareyIntegral A N (q + 1)) =
          ∑ q ∈ Finset.Icc 1 N.sqrt, quaternaryFareyIntegral A N q := by
      simpa only [hchange, hlen, Nat.add_comm 1] using
        (Finset.sum_Ico_eq_sum_range (quaternaryFareyIntegral A N) 1 (N.sqrt + 1)).symm
    rw [← hshift]
    apply Finset.sum_congr rfl
    intro q _
    simp [quaternaryFareyIntegral, s]
  rw [hExact]
  exact hsum hN

end

end KloostermanQuaternary
