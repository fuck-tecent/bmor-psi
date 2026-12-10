import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceMajorArcShiftedA

/-!
# Shifted Major-Arc Main Term and Euler Tail Error

Continuation of `MajorArcShiftedA`: shifted archimedean integral, Fourier transform of the
low-modulus major-arc product, Euler-tail error, and the smoothed main-term theorem
`majorArcLow_shifted_main_term_error`.
-/

namespace KcFirstPrimePlace

open scoped BigOperators Convolution FourierTransform
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Shifted archimedean integral for modulus `q`:
`∫_{-h}^h (if |t + y| ≤ h then P(t + y) else 0) * P(t) * exp(-2πi n t) dt`. -/
def shiftedArcIntegral (N : ℝ) (Q q n : ℕ) (y : ℝ) : ℂ :=
  let h := arcWidth N (Q : ℝ) q
  ∫ t in -h..h,
    (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
     else 0) *
    (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))

lemma norm_shiftedArcIntegral_le {N : ℝ} {Q q n : ℕ} (hN : 0 < N) (hq : 0 < q) (y : ℝ) :
    ‖shiftedArcIntegral N Q q n y‖ ≤ Real.pi * N := by
  unfold shiftedArcIntegral
  let h := arcWidth N (Q : ℝ) q
  have hh : 0 ≤ h := by dsimp [h]; unfold arcWidth; positivity
  let g : ℝ → ℝ := fun t => (Real.sqrt ((N⁻¹) ^ 2 + (2 * Real.pi * t) ^ 2))⁻¹
  have hg_cont : Continuous g :=
    Continuous.inv₀ (by fun_prop) fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_sq_le : ∀ t : ℝ, g t ^ 2 ≤ N ^ 2 / (1 + (N * t) ^ 2) := by
    intro t
    dsimp only [g]
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : N ^ 2 * (N⁻¹) ^ 2 = 1 := by field_simp [hN.ne']
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (N * t))]
  have hg_L2 : ∫ t : ℝ, g t ^ 2 ≤ Real.pi * N := by
    have hdom_int : Integrable (fun t : ℝ => N ^ 2 / (1 + (N * t) ^ 2)) := by
      have h1 := (integrable_inv_one_add_sq.comp_mul_left' hN.ne').const_mul (N ^ 2)
      exact h1.congr (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv])
    have h1 : Integrable (fun t : ℝ => g t ^ 2) :=
      hdom_int.mono' (hg_cont.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le t)
    have hval : ∫ t : ℝ, N ^ 2 / (1 + (N * t) ^ 2) = Real.pi * N := by
      simp_rw [div_eq_mul_inv, integral_const_mul]
      rw [Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) N,
        abs_of_pos (inv_pos.mpr hN), smul_eq_mul, integral_univ_inv_one_add_sq]
      field_simp [hN.ne']
    exact (integral_mono h1 hdom_int hg_sq_le).trans_eq hval
  have hpt : ∀ t : ℝ,
      ‖(if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
        else 0) *
       (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
       Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖ ≤
      g (t + y) * g t := by
    intro t
    rw [norm_mul, norm_mul]
    have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) =
            ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    have hd : ∀ u : ℝ, ‖(1 : ℂ) / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)‖ = g u := by
      intro u; rw [norm_div, norm_one, one_div, ← Real.sqrt_sq (norm_nonneg _), norm_archDen_sq]
    rw [hexp, mul_one, hd t]
    split_ifs
    · rw [hd (t + y)]
    · rw [norm_zero, zero_mul]; exact mul_nonneg (by dsimp [g]; positivity) (by dsimp [g]; positivity)
  have hg_mem2 : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
    have hdom_int : Integrable (fun t : ℝ => N ^ 2 / (1 + (N * t) ^ 2)) := by
      have h1 := (integrable_inv_one_add_sq.comp_mul_left' hN.ne').const_mul (N ^ 2)
      exact h1.congr (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv])
    exact hdom_int.mono' (hg_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le t)
  have hgy_mem2 : MemLp (fun t => g (t + y)) 2 volume :=
    hg_mem2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume y)
  have hprod_int : Integrable (fun t => g (t + y) * g t) := hgy_mem2.integrable_mul hg_mem2
  calc ‖shiftedArcIntegral N Q q n y‖
      ≤ ∫ t in -h..h, ‖(if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
          else 0) *
         (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
         Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in -h..h, g (t + y) * g t := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_mono_on ?_ hprod_int.integrableOn measurableSet_Ioc fun t _ => hpt t
        refine hprod_int.integrableOn.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
        · have hm : Measurable (fun t : ℝ =>
              (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
               else 0) *
              (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) :=
            ((Measurable.ite (measurableSet_le (measurable_id.add_const y).abs measurable_const)
              (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
          exact hm.norm.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt t
    _ ≤ ∫ t : ℝ, g (t + y) * g t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral hprod_int
          (Filter.Eventually.of_forall fun t => mul_nonneg (by dsimp [g]; positivity) (by dsimp [g]; positivity))
    _ ≤ Real.sqrt (∫ t : ℝ, g (t + y) ^ 2) * Real.sqrt (∫ t : ℝ, g t ^ 2) := by
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun _ => by dsimp [g]; positivity)
          (Filter.Eventually.of_forall fun _ => by dsimp [g]; positivity) hgy_mem2 hg_mem2
        simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hcs
    _ = ∫ t : ℝ, g t ^ 2 := by
        rw [MeasureTheory.integral_add_right_eq_self (fun t => g t ^ 2) y,
          Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    _ ≤ Real.pi * N := hg_L2

set_option maxHeartbeats 1600000 in
/-- Exact Fubini identity:
`∫_ℝ smoothBoxHat σ a b y * shiftedArcIntegral N Q q n y dy = ∫_ℝ smoothBox σ a b v * archOne(v) * archOne(n - v) dv`. -/
lemma integral_smoothBoxHat_shiftedArcIntegral {N σ a b : ℝ} {Q q n : ℕ}
    (hN : 0 < N) (hσ : 0 < σ) (hab : a ≤ b) (hq : 0 < q) :
    ∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q q n y =
      ∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) *
        archOne N⁻¹ v (arcWidth N (Q : ℝ) q) *
        archOne N⁻¹ ((n : ℝ) - v) (arcWidth N (Q : ℝ) q) := by
  let h := arcWidth N (Q : ℝ) q
  have hh : 0 ≤ h := by dsimp [h]; unfold arcWidth; positivity
  let P : ℝ → ℂ := fun u => 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)
  have hP_cont : Continuous P := continuous_const.div (by fun_prop) (archDen_ne_zero (inv_pos.mpr hN))
  have hP_le : ∀ u : ℝ, ‖P u‖ ≤ N := fun u => by
    dsimp only [P]
    rw [norm_div, norm_one, one_div]
    have hge : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
      calc N⁻¹ = (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re := by
            simp [Complex.mul_re, Complex.mul_im]
        _ ≤ |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re| := le_abs_self _
        _ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    exact (inv_anti₀ (inv_pos.mpr hN) hge).trans_eq (inv_inv N)
  -- Step 1: Swap `y` and `t` on `ℝ × [-h, h]`
  let K1 : ℝ × ℝ → ℂ := fun p =>
    smoothBoxHat σ a b p.1 *
      ((if |p.2 + p.1| ≤ h then P (p.2 + p.1) else 0) * P p.2 *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ))))
  have hK1_int : Integrable K1 (volume.prod (volume.restrict (Set.Ioc (-h) h))) := by
    have hmeas : Measurable K1 := by
      have hhat_cont : Continuous (smoothBoxHat σ a b) := by
        unfold smoothBoxHat
        have h1 : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)))) := by fun_prop
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 a b).mul
          (Complex.continuous_ofReal.comp (by fun_prop))
      exact (hhat_cont.measurable.comp measurable_fst).mul
        (((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
          (hP_cont.measurable.comp (measurable_snd.add measurable_fst)) measurable_const).mul
          (hP_cont.measurable.comp measurable_snd)).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)).measurable)
    have hdom : Integrable (fun p : ℝ × ℝ => ‖smoothBoxHat σ a b p.1‖ * N ^ 2)
        (volume.prod (volume.restrict (Set.Ioc (-h) h))) :=
      (((smoothBoxHat_integrable hσ hab).norm.mul_const (N ^ 2)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)))
        |>.congr (Filter.Eventually.of_forall fun p => mul_one _)
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K1]
    rw [norm_mul, norm_mul, norm_mul]
    have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)) =
            ((-(2 * Real.pi * n * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    rw [hexp, mul_one]
    have h1 : ‖if |p.2 + p.1| ≤ h then P (p.2 + p.1) else 0‖ ≤ N := by
      split_ifs
      · exact hP_le _
      · rw [norm_zero]; exact hN.le
    have h2 : ‖P p.2‖ ≤ N := hP_le _
    nlinarith [norm_nonneg (smoothBoxHat σ a b p.1), mul_le_mul h1 h2 (norm_nonneg _) hN.le]
  have hstep1 : ∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q q n y =
      ∫ t in Set.Ioc (-h) h, ∫ y : ℝ, K1 (y, t) := by
    have hlhs : (fun y : ℝ => smoothBoxHat σ a b y * shiftedArcIntegral N Q q n y) =
        fun y : ℝ => ∫ t in Set.Ioc (-h) h, K1 (y, t) := by
      ext y
      unfold shiftedArcIntegral
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    rw [hlhs, MeasureTheory.integral_integral_swap hK1_int]
  -- Step 2: For each `t`, change variable `u = t + y` (`y = u - t`) to turn `∫_ℝ` into `∫_{u ∈ Ioc (-h) h}`
  have hinner : ∀ t : ℝ, ∫ y : ℝ, K1 (y, t) =
      ∫ u in Set.Ioc (-h) h,
        smoothBoxHat σ a b (u - t) * P u * P t *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
    intro t
    have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun u : ℝ => K1 (u, t)) t
    rw [← hsh]
    have hfun : (fun u : ℝ => K1 (u - t, t)) =
        (Set.Icc (-h) h).indicator (fun u : ℝ =>
          smoothBoxHat σ a b (u - t) * P u * P t *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) := by
      ext u
      dsimp only [K1]
      rw [show t + (u - t) = u by ring]
      by_cases hu : |u| ≤ h
      · rw [ite_eq_left hu, Set.indicator_of_mem (abs_le.mp hu)]; ring
      · rw [ite_eq_right hu, Set.indicator_of_notMem (fun hm => hu (abs_le.mpr hm))]; ring
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  -- Step 3: Substitute `smoothBoxHat σ a b (u - t) = ∫_ℝ smoothBox(v) * cexp(-2πi v (u - t)) dv` and swap
  let K2 : (ℝ × ℝ) × ℝ → ℂ := fun p =>
    ((smoothBox σ a b p.2 : ℝ) : ℂ) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ))) *
      P p.1.2 * P p.1.1 *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)))
  have hK2_int : Integrable K2
      (((volume.restrict (Set.Ioc (-h) h)).prod (volume.restrict (Set.Ioc (-h) h))).prod volume) := by
    have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => N ^ 2 * smoothBox σ a b p.2)
        (((volume.restrict (Set.Ioc (-h) h)).prod (volume.restrict (Set.Ioc (-h) h))).prod volume) :=
      ((((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)))).mul_prod
        ((smoothBox_integrable hσ hab).const_mul (N ^ 2)))
        |>.congr (Filter.Eventually.of_forall fun p => by simp only [one_mul])
    have hK2_cont : Continuous K2 := by
      dsimp only [K2]
      have c1 : Continuous (fun p : (ℝ × ℝ) × ℝ => ((smoothBox σ a b p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((smoothBox_continuous hσ).comp continuous_snd)
      have c2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ)))) :=
        Complex.continuous_exp.comp
          ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp
              ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))))).neg)
      have c3 : Continuous (fun p : (ℝ × ℝ) × ℝ => P p.1.2) :=
        hP_cont.comp (continuous_snd.comp continuous_fst)
      have c4 : Continuous (fun p : (ℝ × ℝ) × ℝ => P p.1.1) :=
        hP_cont.comp (continuous_fst.comp continuous_fst)
      have c5 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).neg)
      exact (((c1.mul c2).mul c3).mul c4).mul c5
    refine hdom.mono' hK2_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K2]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothBox_nonneg hσ hab p.2)]
    have he1 : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ)) =
            ((-(2 * Real.pi * p.2 * (p.1.2 - p.1.1)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    have he2 : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)) =
            ((-(2 * Real.pi * n * p.1.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    rw [he1, he2, mul_one, mul_one]
    nlinarith [smoothBox_nonneg hσ hab p.2, mul_le_mul (hP_le p.1.2) (hP_le p.1.1) (norm_nonneg _) hN.le]
  rw [hstep1]
  simp_rw [hinner]
  have hprod_eq : ∫ t in Set.Ioc (-h) h, ∫ u in Set.Ioc (-h) h,
        smoothBoxHat σ a b (u - t) * P u * P t *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∫ p : ℝ × ℝ, (∫ v : ℝ, K2 (p, v))
        ∂((volume.restrict (Set.Ioc (-h) h)).prod (volume.restrict (Set.Ioc (-h) h))) := by
    have hrew_p : ∀ p : ℝ × ℝ,
        smoothBoxHat σ a b (p.2 - p.1) * P p.2 * P p.1 *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1 : ℂ))) =
        ∫ v : ℝ, K2 (p, v) := by
      intro p
      rw [← fourier_smoothBox_eq_hat hσ hab (p.2 - p.1),
        ← integral_mul_const, ← integral_mul_const, ← integral_mul_const]
    have hK2_fst : Integrable (fun p : ℝ × ℝ => ∫ v : ℝ, K2 (p, v))
        ((volume.restrict (Set.Ioc (-h) h)).prod (volume.restrict (Set.Ioc (-h) h))) :=
      hK2_int.integral_prod_left
    rw [MeasureTheory.integral_prod _ hK2_fst]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    exact hrew_p (t, u)
  rw [hprod_eq, MeasureTheory.integral_integral_swap hK2_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hsplit_v : (fun p : ℝ × ℝ => K2 (p, v)) = fun p : ℝ × ℝ =>
      (((smoothBox σ a b v : ℝ) : ℂ) *
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) - v : ℂ) * (p.1 : ℂ))) * P p.1)) *
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (p.2 : ℂ))) * P p.2) := by
    ext p
    dsimp only [K2]
    have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((p.2 - p.1 : ℝ) : ℂ))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1 : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) - v : ℂ) * (p.1 : ℂ))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (p.2 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination ((smoothBox σ a b v : ℝ) : ℂ) * P p.2 * P p.1 * hexp
  dsimp only
  rw [hsplit_v]
  rw [MeasureTheory.integral_prod_mul
    (f := fun t : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) *
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) - v : ℂ) * (t : ℂ))) * P t))
    (g := fun u : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) * P u)]
  rw [integral_const_mul]
  unfold archOne
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  have hA : ∫ u in Set.Ioc (-h) h,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) * P u =
      ∫ u in Set.Ioc (-h) h,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
          (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by dsimp [P]; ring
  have hB : ∫ t in Set.Ioc (-h) h,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) - v : ℂ) * (t : ℂ))) * P t =
      ∫ t in Set.Ioc (-h) h,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (t : ℂ))) /
          (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by dsimp [P]; push_cast; ring
  rw [hA, hB]; ring

/-! ### Part 6: Connecting `arcModelLow` circle integral to `shiftedArcIntegral` and `singularSeriesS` -/

private def arithAmpLocal (q : ℕ) : ℂ := ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)

private def ramMassLocal (n q : ℕ) : ℂ :=
  arithAmpLocal q ^ 2 * ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), rationalPhase n q a

private lemma totient_primeSupport_local {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (Finset.mem_insert_self ..)
    have hS' q hq := hS q (Finset.mem_insert_of_mem hq)
    change (∏ q ∈ insert p S, q).totient = _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul, Nat.totient_prime hP, ← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private lemma ramMassLocal_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ramMassLocal n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh; exact hh
  have hμ : (((moebius q : ℤ) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient : ℂ) = ∏ p ∈ S, ((p : ℂ) - 1) := by
    rw [show q.totient = ∏ p ∈ S, (p - 1) from totient_primeSupport_local hS, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
  have hR : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0) - 1) := squarefree_ramanujan_sum S hS n
  change arithAmpLocal q ^ 2 * _ = _
  rw [arithAmpLocal, div_pow, hμ, hR, hφ, ← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  by_cases h : p ∣ n
  · have hp1 : ((p : ℂ) - 1) ≠ 0 := by
      have : (2 : ℕ) ≤ p := (hS p hp).two_le
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      intro heq
      have := congrArg Complex.re heq
      simp at this; linarith
    simp only [localTerm, ite_eq_left h]
    push_cast
    field_simp [hp1]
  · simp [localTerm, h]

private lemma sum_moduli_by_support_local (n P : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 P, ramMassLocal n q * I q) =
      ∑ s ∈ (primesThrough P).powerset,
        if modulusOf s ≤ P then (localProduct n s : ℂ) * I (modulusOf s) else 0 := by
  classical
  let T := (Finset.Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi, hsq⟩ := Finset.mem_filter.mp h
      obtain ⟨_, hqu⟩ := Finset.mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine Finset.mem_image.mpr ⟨q.primeFactors,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [he]⟩, he⟩
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
         (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (hprime hs p hp).pos),
          (Finset.mem_filter.mp hs).2⟩, hsqp⟩
  have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := fun s hs t ht he =>
    (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc ∑ q ∈ Finset.Icc 1 P, ramMassLocal n q * I q
      = ∑ q ∈ T, ramMassLocal n q * I q := by
        symm
        refine Finset.sum_subset (Finset.filter_subset ..) fun q hq hnq => ?_
        have hs : ¬ Squarefree q := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
        simp [ramMassLocal, arithAmpLocal, moebius_eq_zero_of_not_squarefree hs]
    _ = ∑ s ∈ U, ramMassLocal n (modulusOf s) * I (modulusOf s) := by
        rw [heq, Finset.sum_image hinj]
    _ = ∑ s ∈ U, (localProduct n s : ℂ) * I (modulusOf s) :=
        Finset.sum_congr rfl fun s hs => by rw [ramMassLocal_support n (hprime hs)]
    _ = _ := Finset.sum_filter ..

/-- Circle integral of `arcModelLow(x + y) * arcModelLow(x) * fourier (-n) x` on `|y| ≤ 1/(4 Q0 Q)`. -/
lemma integral_arcModelLow_shifted_fourier {N y : ℝ} {Q0 Q n : ℕ}
    (hN : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ))) :
    ∫ x, arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
          arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle =
      ∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then (localProduct n s : ℂ) * shiftedArcIntegral N Q (modulusOf s) n y
        else 0 := by
  have hN0 : 0 < N := by linarith
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q0) hQ0Q)
  have hpt : ∀ x : AddCircle (1 : ℝ),
      arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
        arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x =
      ∑ i ∈ majorArcIndices Q0,
        arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i x * fourier (-(n : ℤ)) x := by
    intro x
    rw [arcModelLow_mul_arcModelLow_shifted hN0 hQ0 hQ0Q h3Q2 hy x, Finset.sum_mul]
  simp_rw [hpt]
  have hint : ∀ i ∈ majorArcIndices Q0, Integrable (fun x =>
      arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
        arcTerm N (Q : ℝ) (majorProfile N) i x * fourier (-(n : ℤ)) x) haarAddCircle := by
    intro i _
    have h1 : MemLp (fun x => arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
      (arcTerm_memLp N (Q : ℝ) (majorProfile N) i (majorProfile_continuous hN0 i.1) 2).comp_measurePreserving
        (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
    have h2 := arcTerm_memLp N (Q : ℝ) (majorProfile N) i (majorProfile_continuous hN0 i.1) 2
    have hprod : Integrable (fun x =>
        arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i x) haarAddCircle := h1.integrable_mul h2
    refine hprod.norm.mono' (hprod.aestronglyMeasurable.mul
      (fourier (-(n : ℤ))).continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  rw [integral_finsetSum _ hint]
  -- Evaluate each arc term `i = (q, a)`
  have hterm : ∀ i ∈ majorArcIndices Q0,
      ∫ x, arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i x * fourier (-(n : ℤ)) x ∂haarAddCircle =
        arithAmpLocal i.1 ^ 2 * rationalPhase n i.1 i.2 * shiftedArcIntegral N Q i.1 n y := by
    intro i hi
    have hi1 : 1 ≤ i.1 := (mem_majorArcIndices.mp hi).1
    let h := arcWidth N (Q : ℝ) i.1
    have hh_nonneg : 0 ≤ h := by unfold h arcWidth; positivity
    have hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt N := by
      have : (Q : ℝ) ^ 2 ≤ N := by nlinarith
      exact Real.le_sqrt_of_sq_le this
    have hh_lt : h + |y| < 1 / 2 := by
      have hh_bd : h ≤ (Q : ℝ) / N := by
        unfold h arcWidth
        exact div_le_div_of_nonneg_left hQ_pos.le hN0
          (by have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := by { exact_mod_cast hi1 }; nlinarith)
      have hQN : (Q : ℝ) / N ≤ 1 / 50 := by
        rw [div_le_iff₀ hN0]
        have : (Q : ℝ) ^ 2 ≤ (N / 50) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Q : ℝ), sq_nonneg (N / 50)]
      have hy_bd : |y| ≤ 1 / 4 := by
        refine hy.trans ?_
        have h1 : (1 : ℝ) ≤ (Q0 : ℝ) * (Q : ℝ) := by
          have : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
          have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q0) hQ0Q)
          nlinarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hshift : ∫ x, arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
            arcTerm N (Q : ℝ) (majorProfile N) i x * fourier (-(n : ℤ)) x ∂haarAddCircle =
        ∫ x, arcTerm N (Q : ℝ) (majorProfile N) i
            (x + (arcCenter i : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i (x + (arcCenter i : AddCircle (1 : ℝ))) *
          fourier (-(n : ℤ)) (x + (arcCenter i : AddCircle (1 : ℝ))) ∂haarAddCircle :=
      (MeasureTheory.integral_add_right_eq_self _ (arcCenter i : AddCircle (1 : ℝ))).symm
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hshift, ← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
    have hfun : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        arcTerm N (Q : ℝ) (majorProfile N) i
            ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) *
          fourier (-(n : ℤ)) ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) =
        (Set.Icc (-h) h).indicator (fun t : ℝ =>
          (arithAmpLocal i.1 ^ 2 * rationalPhase n i.1 i.2) *
          ((if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
            else 0) *
           (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
           Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))))) t := by
      intro t ht
      have hcoord_t : arcCoordinate i ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = t := by
        unfold arcCoordinate
        rw [add_sub_cancel_right]
        have hmem : t ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
          rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
      by_cases hth : |t| ≤ h
      · have hmem_t : t ∈ Set.Icc (-h) h := abs_le.mp hth
        have hty_bd : |t + y| < 1 / 2 := (abs_add_le t y).trans_lt (by linarith)
        have hcoord_ty : arcCoordinate i
            ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) = t + y := by
          unfold arcCoordinate
          have heq : (t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ)) -
              (arcCenter i : AddCircle (1 : ℝ)) = ((t + y : ℝ) : AddCircle (1 : ℝ)) := by
            rw [AddCircle.coe_add]; abel
          rw [heq]
          have hmem : t + y ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
            rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
            exact ⟨by linarith [(abs_lt.mp hty_bd).1], (abs_lt.mp hty_bd).2.le⟩
          exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
        rw [Set.indicator_of_mem hmem_t]
        unfold arcTerm
        rw [hcoord_t, hcoord_ty, ite_eq_left hth]
        have hf_add : fourier (-(n : ℤ)) ((t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) =
            rationalPhase n i.1 i.2 *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
          have hcoe : (t : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)) =
              ((t + arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
            push_cast; rfl
          rw [hcoe, fourier_coe_apply, rationalPhase, arcCenter, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hf_add]
        unfold majorProfile arithAmpLocal
        split_ifs <;> ring
      · have hnmem : t ∉ Set.Icc (-h) h := fun hm => hth (abs_le.mpr hm)
        rw [Set.indicator_of_notMem hnmem]
        unfold arcTerm
        rw [hcoord_t, ite_eq_right hth, mul_zero, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Set.Icc (-h) h = Set.Icc (-h) h := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      have hh2 : h < 1 / 2 := by linarith [abs_nonneg y]
      exact ⟨fun ⟨_, h2⟩ => h2, fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩⟩
    rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
      intervalIntegral.integral_const_mul]
    rfl
  rw [Finset.sum_congr rfl hterm, sum_arcIndices Q0]
  have hgrp : ∑ q ∈ Finset.Icc 1 Q0,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          arithAmpLocal q ^ 2 * rationalPhase n q a * shiftedArcIntegral N Q q n y =
      ∑ q ∈ Finset.Icc 1 Q0, ramMassLocal n q * shiftedArcIntegral N Q q n y := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold ramMassLocal
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hgrp, sum_moduli_by_support_local n Q0 (fun q => shiftedArcIntegral N Q q n y)]

set_option maxHeartbeats 400000 in
/-- Euler-product tail error for even `n` with `n ≤ P ^ 6` (generalizes `n ≤ P ^ 3` to `Q0 ≥ N^(1/5)`). -/
lemma euler_tail_even_error_pow6 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → Even n → 16 ≤ P → n ≤ P ^ 6 →
      |(∏ p ∈ primesThrough P, (1 + localTerm n p)) - singularSeriesS n| ≤
        C * (n : ℝ) ^ ε / (P : ℝ) := by
  -- Reuse `weighted_euler_bound_three_quarters hε` to bound the odd prime-factor product!
  obtain ⟨C0, hC0, hC0_bd⟩ := weighted_euler_bound_three_quarters hε
  refine ⟨200 * C0, by positivity, ?_⟩
  intro n P hn heven hP hnP6
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP16 : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  -- Factor `∏_{p ∈ primesThrough P} (1 + localTerm n p) = 2 * A1 * B1`
  set A1 := ∏ p ∈ Finset.range (P + 1), twinFactor p
  set A2 := twinConst
  set B1 := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set B2 := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hfact : ∏ p ∈ primesThrough P, (1 + localTerm n p) = 2 * A1 * B1 := by
    -- Exact factorization: p = 2 gives factor 2; odd primes p ≤ P give twinFactor p * (if p | n then (p-1)/(p-2) else 1)
    have h2mem : 2 ∈ primesThrough P :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have h2val : 1 + localTerm n 2 = 2 := by
      have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
      simp [localTerm, h2dvd]; norm_num
    rw [h2val]
    have herase : (primesThrough P).erase 2 =
        (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) := by
      ext p
      simp only [Finset.mem_erase, primesThrough, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hne, hr, hp⟩; exact ⟨hr, hp, by have := hp.two_le; omega⟩
      · rintro ⟨hr, hp, h2⟩; exact ⟨by omega, hr, hp⟩
    rw [herase]
    have hsplit : ∀ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 + localTerm n p =
          twinFactor p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      intro p hp
      obtain ⟨_, hpr, h2⟩ := Finset.mem_filter.mp hp
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2
      unfold twinFactor localTerm
      rw [ite_eq_left (show Nat.Prime p ∧ 2 < p from ⟨hpr, h2⟩)]
      split_ifs with hdvd
      · field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]; ring
      · ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have hA1 : ∏ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p), twinFactor p = A1 := by
      dsimp only [A1]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold twinFactor
      split_ifs <;> rfl
    have hB1 : ∏ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
          (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) = B1 := by
      dsimp only [B1]
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨hr, hpr, h2⟩, hdvd⟩; exact ⟨⟨hpr, hdvd, hn.ne'⟩, h2, by omega⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, h2, hle⟩; exact ⟨⟨by omega, hpr, h2⟩, hdvd⟩
    rw [hA1, hB1, mul_assoc]
  -- Bound `0 ≤ A1 - A2 ≤ 2 / P` (elementary tail of `∏_{p > P} (1 - 1/(p-1)^2)`)
  have hA_diff : 0 ≤ A1 - A2 ∧ A1 - A2 ≤ 2 / (P : ℝ) := by
    have hfac_pos : ∀ p, 0 < twinFactor p := fun p => by
      unfold twinFactor; split_ifs with h
      · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        have : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      · norm_num
    have hfac_le1 : ∀ p, twinFactor p ≤ 1 := fun p => by
      unfold twinFactor; split_ifs
      · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      · exact le_rfl
    have hA1_le1 : A1 ≤ 1 := by
      calc A1 ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => (hfac_pos p).le) (fun p _ => hfac_le1 p)
        _ = 1 := by simp
    have hA1_pos : 0 < A1 := Finset.prod_pos fun p _ => hfac_pos p
    -- Compare finite products `∏_{p ≤ M} twinFactor p` with `A1` for all `M ≥ P`
    have hpart : ∀ M : ℕ, P ≤ M →
        A1 - (∏ p ∈ Finset.range (M + 1), twinFactor p) ≤ 2 / (P : ℝ) ∧
        (∏ p ∈ Finset.range (M + 1), twinFactor p) ≤ A1 := by
      intro M hPM
      have hsplitM : ∏ p ∈ Finset.range (M + 1), twinFactor p =
          A1 * ∏ p ∈ Finset.Ioc P M, twinFactor p := by
        dsimp only [A1]
        have hu : Finset.range (M + 1) = Finset.range (P + 1) ∪ Finset.Ioc P M := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd : Disjoint (Finset.range (P + 1)) (Finset.Ioc P M) :=
          Finset.disjoint_left.mpr fun k h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
        rw [hu, Finset.prod_union hd]
      have htail_le1 : ∏ p ∈ Finset.Ioc P M, twinFactor p ≤ 1 := by
        calc _ ≤ ∏ _p ∈ Finset.Ioc P M, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun p _ => (hfac_pos p).le) (fun p _ => hfac_le1 p)
          _ = 1 := by simp
      have htail_ge : 1 - ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p) ≤
          ∏ p ∈ Finset.Ioc P M, twinFactor p := by
        have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - twinFactor p ∧ 1 - twinFactor p ≤ 1) →
            1 - ∑ p ∈ s, (1 - twinFactor p) ≤ ∏ p ∈ s, twinFactor p := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have ha0 := hs a (Finset.mem_insert_self a s)
            have hs' := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
            have hta : twinFactor a = 1 - (1 - twinFactor a) := by ring
            have hprod_nn : 0 ≤ ∏ p ∈ s, twinFactor p := Finset.prod_nonneg fun p _ => (hfac_pos p).le
            have hsum_nn : 0 ≤ ∑ p ∈ s, (1 - twinFactor p) :=
              Finset.sum_nonneg fun p hp => (hs p (Finset.mem_insert_of_mem hp)).1
            nlinarith
        exact hind _ fun p _ => ⟨by linarith [hfac_le1 p], by linarith [hfac_pos p]⟩
      have hsum_le : ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p) ≤ 2 / (P : ℝ) := by
        have hpt : ∀ p ∈ Finset.Ioc P M,
            1 - twinFactor p ≤ 1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ) := by
          intro p hp
          have hpP : P < p := (Finset.mem_Ioc.mp hp).1
          unfold twinFactor
          split_ifs with h
          · rw [sub_sub_cancel]
            have h1 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
            have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [h1, h2]
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            rw [show 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) =
              1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) by field_simp [hp1.ne', hp2.ne']; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          · rw [sub_self]
            have h1 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
            have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [h1, h2]
            have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le hp2 (by linarith)
        have htele : ∑ p ∈ Finset.Ioc P M, (1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) =
            1 / ((P - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
          let e : ℕ ↪ ℕ := ⟨fun k => P + k + 1, fun a b h => by dsimp at h; omega⟩
          have hIoc : Finset.Ioc P M = (Finset.range (M - P)).map e := by
            ext k
            simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨k - P - 1, by omega, by change P + (k - P - 1) + 1 = k; omega⟩
            · rintro ⟨j, hj, rfl⟩; change P < P + j + 1 ∧ P + j + 1 ≤ M; omega
          rw [hIoc, Finset.sum_map]
          have hsum := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((P - 1 + k : ℕ) : ℝ)) (M - P)
          have hcongr : ∑ k ∈ Finset.range (M - P),
                (1 / ((e k - 2 : ℕ) : ℝ) - 1 / ((e k - 1 : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range (M - P),
                (1 / ((P - 1 + k : ℕ) : ℝ) - 1 / ((P - 1 + (k + 1) : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            change (1 : ℝ) / ((P + k + 1 - 2 : ℕ) : ℝ) - 1 / ((P + k + 1 - 1 : ℕ) : ℝ) = _
            rw [show P + k + 1 - 2 = P - 1 + k by omega, show P + k + 1 - 1 = P - 1 + (k + 1) by omega]
          rw [hcongr, hsum, add_zero, show P - 1 + (M - P) = M - 1 by omega]
        calc ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p)
            ≤ 1 / ((P - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) :=
              (Finset.sum_le_sum hpt).trans_eq htele
          _ ≤ 1 / ((P - 1 : ℕ) : ℝ) := by
              have : (0 : ℝ) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by positivity
              linarith
          _ ≤ 2 / (P : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one,
                div_le_div_iff₀ (by linarith) hP0]
              linarith
      rw [hsplitM]
      constructor
      · nlinarith
      · nlinarith
    have hmulti : Multipliable twinFactor := by
      have hsumm : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
        have hdom : Summable (fun p : ℕ => (4 : ℝ) / ((p : ℝ) ^ 2)) :=
          (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4
        refine Summable.of_norm_bounded_eventually hdom ?_
        filter_upwards [Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop 4] with p hp
        unfold twinFactor
        split_ifs with h
        · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hx : 0 < 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          have hx_half : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]; nlinarith
          have hneg : Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonpos hneg]
          have hlog : -Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
            have h1sub : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub)
            rw [Real.log_inv] at h1
            have h2 : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) := by
              rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1sub]
              nlinarith
            have h2' : 2 * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 := by ring
            linarith
          calc -Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2)
              ≤ 2 / ((p : ℝ) - 1) ^ 2 := hlog
            _ ≤ 2 / ((p : ℝ) ^ 2 / 2) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                nlinarith
            _ = 4 / (p : ℝ) ^ 2 := by ring
        · simp; positivity
      have hhas : HasProd (fun p : ℕ => Real.exp (Real.log (twinFactor p)))
          (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := hsumm.hasSum.rexp
      exact ⟨_, hhas.congr_fun fun p => (Real.exp_log (hfac_pos p)).symm⟩
    have htend : Tendsto (fun M : ℕ => ∏ p ∈ Finset.range (M + 1), twinFactor p) atTop (nhds A2) := by
      have hhas := hmulti.hasProd
      exact hhas.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    constructor
    · exact ge_of_tendsto (tendsto_const_nhds.sub htend)
        (Filter.eventually_atTop.mpr ⟨P, fun M hM => by linarith [(hpart M hM).2]⟩)
    · exact le_of_tendsto (tendsto_const_nhds.sub htend)
        (Filter.eventually_atTop.mpr ⟨P, fun M hM => (hpart M hM).1⟩)
  -- Bound `B2 ≤ C0 * n ^ ε` using `weighted_euler_bound_three_quarters hε`
  have hB2_bd : B2 ≤ C0 * (n : ℝ) ^ ε := by
    have hsub : n.primeFactors.filter (fun p => 2 < p) ⊆ primesThrough n := by
      intro p hp
      obtain ⟨hpf, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hpf)),
         Nat.prime_of_mem_primeFactors hpf⟩
    have hpt : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| := by
      intro p hp
      obtain ⟨hpf, h2⟩ := Finset.mem_filter.mp hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hlt : localTerm n p = 1 / ((p : ℝ) - 1) := by simp [localTerm, hdvd]
      rw [hlt, abs_of_pos (one_div_pos.mpr hp1_pos)]
      have hge1 : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
        have h2' : (2 : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (3 : ℕ) := h1.trans (pow_le_pow_left₀ (by norm_num) hp3 3)
        have h3 := Real.rpow_le_rpow (by positivity) h2' (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (by linarith)] at h3
        norm_num at h3
        exact h3
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by
        field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring]
      have hdiv : 1 / ((p : ℝ) - 2) ≤ 2 * (1 / ((p : ℝ) - 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hp1_pos]; linarith
      calc 1 + 1 / ((p : ℝ) - 2) ≤ 1 + 2 * (1 / ((p : ℝ) - 1)) := by linarith
        _ ≤ 1 + (p : ℝ) ^ (3 / 4 : ℝ) * (1 / ((p : ℝ) - 1)) := by
            nlinarith [one_div_pos.mpr hp1_pos]
    calc B2 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
            (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 3 ≤ p)
            exact div_nonneg (by linarith) (by linarith)) hpt
      _ ≤ ∏ p ∈ primesThrough n, (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ => by positivity) fun p _ _ =>
            le_add_of_nonneg_right (by positivity)
      _ ≤ C0 * (n : ℝ) ^ ε := hC0_bd n n hn
  -- Factor `B2 = B1 * ∏_{p ∈ S_hi} (p-1)/(p-2)` where `S_hi.card ≤ 5` (since `(P+1)^6 > P^6 ≥ n`)
  let S_hi := n.primeFactors.filter (fun p => 2 < p ∧ P < p)
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P)) S_hi :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P) ∪ S_hi =
      n.primeFactors.filter (fun p => 2 < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S_hi]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : p ≤ P
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  have hB2_eq : B2 = B1 * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp only [B1, B2]; rw [← Finset.prod_union hdisj, hunion]
  have hB1_nn : 0 ≤ B1 := Finset.prod_nonneg fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
    exact div_nonneg (by linarith) (by linarith)
  have hhi_ge1 : 1 ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ _p ∈ S_hi, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
            exact (one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (by linarith)
  have hB1_le_B2 : B1 ≤ B2 := by rw [hB2_eq]; nlinarith
  have hcard_hi : S_hi.card ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hprod_ge : (P + 1) ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
      calc (P + 1) ^ S_hi.card = ∏ _p ∈ S_hi, (P + 1) := by simp
        _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => by
            have := (Finset.mem_filter.mp hp).2.2; omega
    have hprod_le_n : (∏ p ∈ S_hi, p) ≤ n :=
      Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n))
    have h6 : (P + 1) ^ 6 ≤ (P + 1) ^ S_hi.card := Nat.pow_le_pow_right (by omega) hgt
    have hlt : P ^ 6 < (P + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hhi_le : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + 32 / (P : ℝ) := by
    have hfac : ∀ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + 2 / (P : ℝ) := by
      intro p hp
      have hpP : (P : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by field_simp [hp2.ne']; ring]
      have : 1 / ((p : ℝ) - 2) ≤ 2 / (P : ℝ) := by rw [div_le_div_iff₀ hp2 hP0]; linarith
      linarith
    have h1 : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / (P : ℝ)) ^ S_hi.card := by
      calc _ ≤ ∏ _p ∈ S_hi, (1 + 2 / (P : ℝ)) :=
            Finset.prod_le_prod₀ (fun p hp => by
              have : (3 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
              exact div_nonneg (by linarith) (by linarith)) hfac
        _ = (1 + 2 / (P : ℝ)) ^ S_hi.card := by simp
    have h2 : (1 + 2 / (P : ℝ)) ^ S_hi.card ≤ (1 + 2 / (P : ℝ)) ^ 5 := by
      have h1le : (1 : ℝ) ≤ 1 + 2 / (P : ℝ) := by
        have h0 : (0 : ℝ) ≤ 2 / (P : ℝ) := by positivity
        linarith
      exact pow_le_pow_right₀ h1le hcard_hi
    have h3 : (1 + 2 / (P : ℝ)) ^ 5 ≤ 1 + 32 / (P : ℝ) := by
      -- Since `x = 2/P ≤ 1/8`, `(1 + x)^5 = 1 + 5x + 10x^2 + 10x^3 + 5x^4 + x^5 ≤ 1 + 16x = 1 + 32/P`
      set x := 2 / (P : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx8 : x ≤ 1 / 8 := by dsimp [x]; rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
      have hx2 : x ^ 2 ≤ x := by nlinarith
      have hx3 : x ^ 3 ≤ x := by nlinarith
      have hx4 : x ^ 4 ≤ x := by nlinarith
      have hx5 : x ^ 5 ≤ x := by nlinarith
      have hexp : (1 + x) ^ 5 = 1 + 5 * x + 10 * x ^ 2 + 10 * x ^ 3 + 5 * x ^ 4 + x ^ 5 := by ring
      have h32 : 32 / (P : ℝ) = 16 * x := by dsimp [x]; ring
      nlinarith
    exact h1.trans (h2.trans h3)
  -- Combine `2 * A1 * B1 - 2 * A2 * B2`
  have hA2_le1 : A2 ≤ 1 := by
    have hA1_le1 : A1 ≤ 1 := by
      calc A1 ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => by
              unfold twinFactor; split_ifs with h
              · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
                have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
                  one_div_le_one_div_of_le (by norm_num) (by nlinarith)
                linarith
              · norm_num)
              (fun p _ => by
                unfold twinFactor; split_ifs
                · have h0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
                  linarith
                · exact le_rfl)
        _ = 1 := by simp
    linarith [hA_diff.1]
  have hA2_nn : 0 ≤ A2 := by linarith [twinConst_ge_half]
  rw [hfact]
  change |2 * A1 * B1 - 2 * A2 * B2| ≤ _
  have hsplit_diff : 2 * A1 * B1 - 2 * A2 * B2 = 2 * (A1 - A2) * B1 + 2 * A2 * (B1 - B2) := by ring
  rw [hsplit_diff]
  have hB_diff : |B1 - B2| ≤ B1 * (32 / (P : ℝ)) := by
    rw [hB2_eq, show B1 - B1 * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      -(B1 * ((∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hB1_nn (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hB1_nn
  have hB1_bd : B1 ≤ C0 * (n : ℝ) ^ ε := hB1_le_B2.trans hB2_bd
  calc |2 * (A1 - A2) * B1 + 2 * A2 * (B1 - B2)|
      ≤ |2 * (A1 - A2) * B1| + |2 * A2 * (B1 - B2)| := abs_add_le _ _
    _ = 2 * (A1 - A2) * B1 + 2 * A2 * |B1 - B2| := by
        rw [abs_of_nonneg (by nlinarith [hA_diff.1, hB1_nn]), abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * A2)]
    _ ≤ 2 * (2 / (P : ℝ)) * (C0 * (n : ℝ) ^ ε) + 2 * 1 * ((C0 * (n : ℝ) ^ ε) * (32 / (P : ℝ))) := by
        have h1 := mul_le_mul hA_diff.2 hB1_bd hB1_nn (by positivity)
        have h2 := mul_le_mul hA2_le1 (hB_diff.trans (mul_le_mul_of_nonneg_right hB1_bd (by positivity)))
          (abs_nonneg _) zero_le_one
        linarith
    _ = 68 * C0 * (n : ℝ) ^ ε / (P : ℝ) := by ring
    _ ≤ 200 * C0 * (n : ℝ) ^ ε / (P : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP0.le
        have : 0 ≤ C0 * (n : ℝ) ^ ε := by positivity
        linarith

set_option maxHeartbeats 600000 in
/-- Master main-term error bound for the shifted low-modulus major-arc integral:
for `3000 ≤ N`, `16 ≤ Q0 ≤ Q`, `3 Q^2 ≤ N`, `Q ≥ √(N/3)/2`, `n ∈ [N, 2N]` even with `n ≤ Q0^6`,
`η1 = 1 / (4 Q0 Q)` with `1 ≤ σ η1`, `a ≤ b`, `b - a ≤ 3 N`:
`‖∫_{-η1}^{η1} smoothBoxHat(y) * (∫ J_1(x+y) J_1(x) e(-nx) dx) dy - exp(-n/N) * (∫_0^n smoothBox) * S(n)‖`
is bounded by `C * (N * n^(1/64) * exp(-π² (σ η1)²) + (N / Q) * Q0^(1/4) * n^(1/64) * (log 3N)² + N * n^(1/64) / Q0^(3/4))`. -/
theorem majorArcLow_shifted_main_term_error :
    ∃ C_main : ℝ, 0 < C_main ∧
      ∀ {N σ a b : ℝ} {Q0 Q n : ℕ},
        3000 ≤ N → 0 < σ → a ≤ b → b - a ≤ 3 * N →
        16 ≤ Q0 → Q0 ≤ Q → 3 * (Q : ℝ) ^ 2 ≤ N → Real.sqrt (N / 3) / 2 ≤ (Q : ℝ) →
        N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N → Even n → n ≤ Q0 ^ 6 →
        1 ≤ σ * (1 / (4 * (Q0 : ℝ) * (Q : ℝ))) →
        ‖(∫ y in -(1 / (4 * (Q0 : ℝ) * (Q : ℝ)))..(1 / (4 * (Q0 : ℝ) * (Q : ℝ))),
            smoothBoxHat σ a b y *
              (∫ x, arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
                arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle)) -
          Complex.exp (-(n : ℝ) / N) *
            ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) *
            (singularSeriesS n : ℂ)‖ ≤
          C_main * (N * (n : ℝ) ^ (1 / 64 : ℝ) *
              Real.exp (-(Real.pi ^ 2 * (σ * (1 / (4 * (Q0 : ℝ) * (Q : ℝ)))) ^ 2)) +
            (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
              (Real.log (3 * N)) ^ 2 +
            N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ := weighted_euler_bound_three_quarters (ε := 1 / 64) (by norm_num)
  obtain ⟨Ct, hCt, hCt_bd⟩ := truncated_singular_error_three_quarters (ε := 1 / 64) (by norm_num)
  obtain ⟨Cu, hCu, hCu_bd⟩ := euler_tail_even_error_pow6 (ε := 1 / 64) (by norm_num)
  refine ⟨64 * Ce + 4 * Real.pi * Ce + 3 * Ct + 3 * Cu + 1, by positivity, ?_⟩
  intro N σ a b Q0 Q n hN hσ hab hba hQ0 hQ0Q h3Q2 hQ_ge hn_lo hn_hi heven hnQ06 hση
  have hN0 : 0 < N := by linarith
  have hN3 : 3 ≤ N := by linarith
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let η1 : ℝ := 1 / (4 * (Q0 : ℝ) * (Q : ℝ))
  have hη1_pos : 0 < η1 := by dsimp [η1]; positivity
  -- Step 1: Rewrite inner circle integral on `[-η1, η1]` using `integral_arcModelLow_shifted_fourier`
  have hrew_in : ∫ y in -η1..η1, smoothBoxHat σ a b y *
        (∫ x, arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
          arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle) =
      ∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y
        else 0 := by
    have hcongr : ∫ y in -η1..η1, smoothBoxHat σ a b y *
          (∫ x, arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) *
            arcModelLow N Q0 Q x * fourier (-(n : ℤ)) x ∂haarAddCircle) =
        ∫ y in -η1..η1, ∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) * (smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y)
          else 0 := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith : -η1 ≤ η1)] at hy
      have hy_abs : |y| ≤ η1 := abs_le.mpr hy
      rw [integral_arcModelLow_shifted_fourier hN (by omega) hQ0Q h3Q2 hy_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [hcongr]
    have hint_s : ∀ s ∈ (primesThrough Q0).powerset,
        IntervalIntegrable (fun y : ℝ =>
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) * (smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y)
          else 0) volume (-η1) η1 := by
      intro s hs
      split_ifs with hms
      · have hq_pos : 0 < modulusOf s := Finset.prod_pos fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos
        have hdom := ((smoothBoxHat_integrable hσ hab).norm.const_mul
          (|localProduct n s| * (Real.pi * N))).intervalIntegrable (a := -η1) (b := η1)
        refine hdom.mono_fun' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · -- Measurability of `shiftedArcIntegral`
          have hhat_cont : Continuous (smoothBoxHat σ a b) := by
            unfold smoothBoxHat
            have h1 : Continuous (fun p : ℝ × ℝ =>
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)))) := by fun_prop
            exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 a b).mul
              (Complex.continuous_ofReal.comp (by fun_prop))
          have hsh_meas : AEStronglyMeasurable (shiftedArcIntegral N Q (modulusOf s) n) volume := by
            unfold shiftedArcIntegral
            let h := arcWidth N (Q : ℝ) (modulusOf s)
            have hh : 0 ≤ h := by unfold h arcWidth; positivity
            have heq : (fun y : ℝ => ∫ t in -h..h,
                (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) =
              fun y : ℝ => ∫ t in Set.Ioc (-h) h,
                (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
              ext y; rw [intervalIntegral.integral_of_le (by linarith)]
            rw [heq]
            have hm2 : Measurable (fun p : ℝ × ℝ =>
                (if |p.2 + p.1| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((p.2 + p.1 : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
              ((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
                (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
            exact hm2.aestronglyMeasurable.integral_prod_right'
          exact (continuous_const.aestronglyMeasurable.mul
            (hhat_cont.aestronglyMeasurable.mul hsh_meas)).restrict
        · dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := norm_shiftedArcIntegral_le (Q := Q) (n := n) hN0 hq_pos y
          have h2 : |localProduct n s| * (‖smoothBoxHat σ a b y‖ * ‖shiftedArcIntegral N Q (modulusOf s) n y‖) ≤
              |localProduct n s| * (‖smoothBoxHat σ a b y‖ * (Real.pi * N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (abs_nonneg _)
          linarith
      · exact intervalIntegrable_const
    rw [intervalIntegral.integral_of_le (by linarith : -η1 ≤ η1)]
    have hint_s' : ∀ s ∈ (primesThrough Q0).powerset,
        IntegrableOn (fun y : ℝ =>
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) * (smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y)
          else 0) (Set.Ioc (-η1) η1) volume := fun s hs =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -η1 ≤ η1)).mp (hint_s s hs)
    rw [integral_finsetSum _ hint_s']
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [← intervalIntegral.integral_of_le (by linarith : -η1 ≤ η1), intervalIntegral.integral_const_mul]
    · simp
  -- Step 2: Split total error into (A) tail `|y| > η1`, (B) archimedean error, (C) singular series error
  let main_val : ℂ := Complex.exp (-(n : ℝ) / N) *
    ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ)
  rw [hrew_in]
  have hdecomp :
      (∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y
        else 0) - main_val * (singularSeriesS n : ℂ) =
      (∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
             (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
        else 0) +
      (∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
        else 0) +
      ((truncatedSingular n Q0 : ℂ) - (singularSeriesS n : ℂ)) * main_val := by
    unfold truncatedSingular
    push_cast
    rw [sub_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    have h1 : ∀ s ∈ (primesThrough Q0).powerset,
        (if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
             (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
        else 0) +
        (if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
        else 0) =
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
        else 0 := fun s _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ s ∈ (primesThrough Q0).powerset,
          (if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
          else 0) +
        ∑ s ∈ (primesThrough Q0).powerset,
          ((if modulusOf s ≤ Q0 then localProduct n s else 0 : ℝ) : ℂ) * main_val =
        ∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> [ring; simp]
    linear_combination -h2
  rw [hdecomp]
  -- Useful shared bound: `∑_{s} (modulusOf s)^(3/4) * |localProduct n s| ≤ Ce * n^(1/64)`
  have hweight : ∑ s ∈ (primesThrough Q0).powerset,
        (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| ≤ Ce * (n : ℝ) ^ (1 / 64 : ℝ) := by
    rw [weighted_singular_sum_three_quarters n Q0]
    exact hCe_bd n Q0 hn_pos
  -- Bound (A): tail `|y| > η1`
  have hErrA : ‖∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
             (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
        else 0‖ ≤
      Real.pi * Ce * N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ s ∈ (primesThrough Q0).powerset,
        ‖if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
             (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
        else 0‖ ≤
        Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) *
          ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := by
      intro s hs
      split_ifs with hms
      · have hq_pos : 0 < modulusOf s := Finset.prod_pos fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos
        have hq_ge1 : (1 : ℝ) ≤ (modulusOf s : ℝ) ^ (3 / 4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hq_pos) (by norm_num)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hf_int : Integrable (fun y : ℝ => smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) := by
          have hhat_cont : Continuous (smoothBoxHat σ a b) := by
            unfold smoothBoxHat
            have h1 : Continuous (fun p : ℝ × ℝ =>
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)))) := by fun_prop
            exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 a b).mul
              (Complex.continuous_ofReal.comp (by fun_prop))
          have hsh_meas : AEStronglyMeasurable (shiftedArcIntegral N Q (modulusOf s) n) volume := by
            unfold shiftedArcIntegral
            let h := arcWidth N (Q : ℝ) (modulusOf s)
            have hh : 0 ≤ h := by unfold h arcWidth; positivity
            have heq : (fun y : ℝ => ∫ t in -h..h,
                (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) =
              fun y : ℝ => ∫ t in Set.Ioc (-h) h,
                (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
              ext y; rw [intervalIntegral.integral_of_le (by linarith)]
            rw [heq]
            have hm2 : Measurable (fun p : ℝ × ℝ =>
                (if |p.2 + p.1| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((p.2 + p.1 : ℝ) : ℂ) * Complex.I)
                 else 0) *
                (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
              ((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
                (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
            exact hm2.aestronglyMeasurable.integral_prod_right'
          refine ((smoothBoxHat_integrable hσ hab).norm.const_mul (Real.pi * N)).mono'
            (hhat_cont.aestronglyMeasurable.mul hsh_meas) (Filter.Eventually.of_forall fun y => ?_)
          rw [norm_mul]
          have := norm_shiftedArcIntegral_le (Q := Q) (n := n) hN0 hq_pos y
          nlinarith [norm_nonneg (smoothBoxHat σ a b y)]
        have htail_diff : ‖(∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
              (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y)‖ ≤
            Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by
          rw [intervalIntegral.integral_of_le (by linarith : -η1 ≤ η1)]
          have hcomp := integral_add_compl (s := Set.Ioc (-η1) η1) measurableSet_Ioc hf_int
          have heq : (∫ y in Set.Ioc (-η1) η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
                (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) =
              -(∫ y in (Set.Ioc (-η1) η1)ᶜ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) := by
            linear_combination hcomp
          rw [heq, norm_neg]
          have hset_ae : (Set.Ioc (-η1) η1)ᶜ =ᵐ[volume] {y : ℝ | η1 < |y|} := by
            rw [compl_Ioc]
            have h2 : {y : ℝ | η1 < |y|} = Set.Iio (-η1) ∪ Set.Ioi η1 := by
              ext y; simp [lt_abs, lt_neg]; tauto
            rw [h2]
            exact Iio_ae_eq_Iic.symm.union .rfl
          calc ‖∫ y in (Set.Ioc (-η1) η1)ᶜ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y‖
              ≤ ∫ y in (Set.Ioc (-η1) η1)ᶜ, ‖smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y‖ :=
                norm_integral_le_integral_norm _
            _ = ∫ y in {y : ℝ | η1 < |y|}, ‖smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y‖ :=
                setIntegral_congr_set hset_ae
            _ ≤ ∫ y in {y : ℝ | η1 < |y|}, (Real.pi * N) * ‖smoothBoxHat σ a b y‖ := by
                refine setIntegral_mono_on hf_int.norm.integrableOn
                  ((smoothBoxHat_integrable hσ hab).norm.const_mul _).integrableOn
                  (measurableSet_lt measurable_const measurable_id.abs) fun y _ => ?_
                rw [norm_mul]
                have := norm_shiftedArcIntegral_le (Q := Q) (n := n) hN0 hq_pos y
                nlinarith [norm_nonneg (smoothBoxHat σ a b y)]
            _ = (Real.pi * N) * ∫ y in {y : ℝ | η1 < |y|}, ‖smoothBoxHat σ a b y‖ :=
                integral_const_mul _ _
            _ ≤ Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) :=
                mul_le_mul_of_nonneg_left (smoothBoxHat_tail_integral hσ hη1_pos hση hab) (by positivity)
        calc |localProduct n s| * _
            ≤ |localProduct n s| * (Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))) :=
              mul_le_mul_of_nonneg_left htail_diff (abs_nonneg _)
          _ ≤ (Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))) *
              ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := by
              have h1 : |localProduct n s| ≤ (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| :=
                le_mul_of_one_le_left (abs_nonneg _) hq_ge1
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)))
              linarith
      · rw [norm_zero]; positivity
    calc ∑ s ∈ (primesThrough Q0).powerset, _
        ≤ ∑ s ∈ (primesThrough Q0).powerset,
            Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) *
              ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := Finset.sum_le_sum hpt
      _ = Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) *
            ∑ s ∈ (primesThrough Q0).powerset, (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) * (Ce * (n : ℝ) ^ (1 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = Real.pi * Ce * N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by ring
  -- Bound (B): archimedean error
  have hErrB : ‖∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
        else 0‖ ≤
      64 * Ce * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
        (Real.log (3 * N)) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ s ∈ (primesThrough Q0).powerset,
        ‖if modulusOf s ≤ Q0 then
          (localProduct n s : ℂ) *
            ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
        else 0‖ ≤
        64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 *
          ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := by
      intro s hs
      split_ifs with hms
      · have hq_pos : 0 < modulusOf s := Finset.prod_pos fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos
        have hq_posR : (0 : ℝ) < (modulusOf s : ℝ) := by exact_mod_cast hq_pos
        have hq_leQ0 : (modulusOf s : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hms
        have hq_leQ : (modulusOf s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hms.trans hQ0Q)
        let h := arcWidth N (Q : ℝ) (modulusOf s)
        have hh_pos : 0 < h := by dsimp [h]; unfold arcWidth; positivity
        have hinv_eq : h⁻¹ = (modulusOf s : ℝ) * N / (Q : ℝ) := by
          unfold h arcWidth; field_simp [hQ_pos.ne', hq_posR.ne', hN0.ne']
        have hinv_lo : 1 ≤ h⁻¹ := by
          rw [hinv_eq, one_le_div hQ_pos]
          have h1 : (1 : ℝ) ≤ (modulusOf s : ℝ) := by exact_mod_cast hq_pos
          have hQN : (Q : ℝ) ≤ N := by nlinarith
          nlinarith
        have hinv_hi : h⁻¹ ≤ N := by
          rw [hinv_eq, div_le_iff₀ hQ_pos]
          nlinarith
        have hNh : 1 + 2 * Real.pi * N * h ≤ (3 * N) ^ 2 := by
          have h1 : N * h = (Q : ℝ) / (modulusOf s : ℝ) := by
            unfold h arcWidth; field_simp [hN0.ne', hq_posR.ne']
          rw [mul_assoc, h1]
          have h2 : (Q : ℝ) / (modulusOf s : ℝ) ≤ N := by
            rw [div_le_iff₀ hq_posR]
            have h1' : (1 : ℝ) ≤ (modulusOf s : ℝ) := by exact_mod_cast hq_pos
            have hQN : (Q : ℝ) ≤ N := by nlinarith
            nlinarith
          have hq_nn : 0 ≤ (Q : ℝ) / (modulusOf s : ℝ) := by positivity
          nlinarith [Real.pi_lt_four, hN, h2, hq_nn]
        rw [integral_smoothBoxHat_shiftedArcIntegral hN0 hσ hab hq_pos, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
        have harch := norm_integral_smoothBox_archOne_prod_sub (n := n) hN3 hσ hab hba
          hh_pos hinv_lo hinv_hi hNh
        rw [hinv_eq] at harch
        have hq_split : (modulusOf s : ℝ) = (modulusOf s : ℝ) ^ (1 / 4 : ℝ) * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hq_posR]; norm_num
        have hq14 : (modulusOf s : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hq_posR.le hq_leQ0 (by norm_num)
        have hstep1 : 64 * ((modulusOf s : ℝ) * N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2 ≤
            64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 *
              (modulusOf s : ℝ) ^ (3 / 4 : ℝ) := by
          have hr : 64 * ((modulusOf s : ℝ) * N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2 =
              64 * (N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2 * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) *
                (modulusOf s : ℝ) ^ (1 / 4 : ℝ) := by
            conv_lhs => rw [hq_split]
            ring
          rw [hr]
          have hnn : 0 ≤ 64 * (N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2 * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) := by
            positivity
          calc _ ≤ 64 * (N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2 * (modulusOf s : ℝ) ^ (3 / 4 : ℝ) *
                (Q0 : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hq14 hnn
            _ = _ := by ring
        calc |localProduct n s| * _
            ≤ |localProduct n s| * (64 * ((modulusOf s : ℝ) * N / (Q : ℝ)) * (Real.log (3 * N)) ^ 2) :=
              mul_le_mul_of_nonneg_left harch (abs_nonneg _)
          _ ≤ |localProduct n s| * (64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
                (Real.log (3 * N)) ^ 2 * (modulusOf s : ℝ) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
          _ = _ := by ring
      · rw [norm_zero]; positivity
    calc ∑ s ∈ (primesThrough Q0).powerset, _
        ≤ ∑ s ∈ (primesThrough Q0).powerset,
            64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 *
              ((modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s|) := Finset.sum_le_sum hpt
      _ = 64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 *
            ∑ s ∈ (primesThrough Q0).powerset, (modulusOf s : ℝ) ^ (3 / 4 : ℝ) * |localProduct n s| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 *
            (Ce * (n : ℝ) ^ (1 / 64 : ℝ)) := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = 64 * Ce * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
            (Real.log (3 * N)) ^ 2 := by ring
  -- Bound (C): singular series truncation error
  have hErrC : ‖((truncatedSingular n Q0 : ℂ) - (singularSeriesS n : ℂ)) * main_val‖ ≤
      (3 * Ct + 3 * Cu) * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmain_bd : ‖main_val‖ ≤ 3 * N := by
      dsimp only [main_val]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp_le : ‖Complex.exp (-(n : ℝ) / N)‖ ≤ 1 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have hint_nn : 0 ≤ ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v :=
        intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun v _ => smoothBox_nonneg hσ hab v
      have hint_le : ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v ≤ 3 * N :=
        (integral_smoothBox_le_len hσ hab (Nat.cast_nonneg n)).trans hba
      rw [abs_of_nonneg hint_nn]
      nlinarith
    have hsing_diff : |truncatedSingular n Q0 - singularSeriesS n| ≤
        (Ct + Cu) * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := hCt_bd n Q0 hn_pos (by omega)
      have h2 := hCu_bd n Q0 hn_pos heven hQ0 hnQ06
      have hQ0_ge1 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q0)
      have hQ0_rpow : (Q0 : ℝ) ^ (3 / 4 : ℝ) ≤ (Q0 : ℝ) := by
        calc (Q0 : ℝ) ^ (3 / 4 : ℝ) ≤ (Q0 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hQ0_ge1 (by norm_num)
          _ = (Q0 : ℝ) := Real.rpow_one _
      have h2' : |(∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - singularSeriesS n| ≤
          Cu * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) :=
        h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ0_rpow)
      have htri : |truncatedSingular n Q0 - singularSeriesS n| ≤
          |(∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - truncatedSingular n Q0| +
          |(∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - singularSeriesS n| := by
        have : truncatedSingular n Q0 - singularSeriesS n =
            -((∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - truncatedSingular n Q0) +
            ((∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - singularSeriesS n) := by ring
        rw [this]
        calc _ ≤ |-((∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - truncatedSingular n Q0)| +
              |(∏ p ∈ primesThrough Q0, (1 + localTerm n p)) - singularSeriesS n| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      calc |truncatedSingular n Q0 - singularSeriesS n|
          ≤ Ct * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) +
            Cu * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by linarith
        _ = (Ct + Cu) * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by ring
    calc |truncatedSingular n Q0 - singularSeriesS n| * ‖main_val‖
        ≤ ((Ct + Cu) * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) * (3 * N) :=
          mul_le_mul hsing_diff hmain_bd (norm_nonneg _) (by positivity)
      _ = (3 * Ct + 3 * Cu) * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by ring
  -- Combine (A) + (B) + (C)
  have htri : ‖(∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
               (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
          else 0) +
        (∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
          else 0) +
        ((truncatedSingular n Q0 : ℂ) - (singularSeriesS n : ℂ)) * main_val‖ ≤
      Real.pi * Ce * N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      64 * Ce * (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
        (Real.log (3 * N)) ^ 2 +
      (3 * Ct + 3 * Cu) * (N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
    have h1 := norm_add_le
      ((∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
               (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
          else 0) +
        (∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
          else 0))
      (((truncatedSingular n Q0 : ℂ) - (singularSeriesS n : ℂ)) * main_val)
    have h2 := norm_add_le
      (∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) -
               (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y))
          else 0)
      (∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s ≤ Q0 then
            (localProduct n s : ℂ) *
              ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral N Q (modulusOf s) n y) - main_val)
          else 0)
    linarith
  have hT1_nn : 0 ≤ N * (n : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by positivity
  have hT2_nn : 0 ≤ (N / (Q : ℝ)) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) *
      (Real.log (3 * N)) ^ 2 := by positivity
  have hT3_nn : 0 ≤ N * (n : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  refine htri.trans ?_
  have hpi4 : Real.pi * Ce ≤ 64 * Ce + 4 * Real.pi * Ce + 3 * Ct + 3 * Cu + 1 := by
    nlinarith [Real.pi_pos]
  have h64 : 64 * Ce ≤ 64 * Ce + 4 * Real.pi * Ce + 3 * Ct + 3 * Cu + 1 := by
    nlinarith [Real.pi_pos]
  have h3 : 3 * Ct + 3 * Cu ≤ 64 * Ce + 4 * Real.pi * Ce + 3 * Ct + 3 * Cu + 1 := by
    nlinarith [Real.pi_pos]
  nlinarith

end

end KcFirstPrimePlace
