import Mathlib
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.MajorArcAB
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.EulerTail

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Asymmetric shifted archimedean integral `shiftedArcIntegral2` -/

def shiftedArcIntegral2 (N h1 h2 : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  ∫ t in -h2..h2,
    (if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
     else 0) *
    (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))

lemma norm_shiftedArcIntegral2_le {N h1 h2 : ℝ} {n : ℕ} (hN : 0 < N) (hh2 : 0 ≤ h2) (y : ℝ) :
    ‖shiftedArcIntegral2 N h1 h2 n y‖ ≤ Real.pi * N := by
  unfold shiftedArcIntegral2
  let g : ℝ → ℝ := fun t => (Real.sqrt ((N⁻¹) ^ 2 + (2 * Real.pi * t) ^ 2))⁻¹
  have hg_cont : Continuous g :=
    Continuous.inv₀ (by fun_prop) fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_sq_le : ∀ t : ℝ, g t ^ 2 ≤ N ^ 2 / (1 + (N * t) ^ 2) := fun t => by
    dsimp only [g]
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : N ^ 2 * (N⁻¹) ^ 2 = 1 := by field_simp [hN.ne']
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (N * t))]
  have hdom_int : Integrable (fun t : ℝ => N ^ 2 / (1 + (N * t) ^ 2)) :=
    ((integrable_inv_one_add_sq.comp_mul_left' hN.ne').const_mul (N ^ 2)).congr
      (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv])
  have hg_sq_int : Integrable (fun t : ℝ => g t ^ 2) :=
    hdom_int.mono' (hg_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le t)
  have hg_L2 : ∫ t : ℝ, g t ^ 2 ≤ Real.pi * N := by
    have hval : ∫ t : ℝ, N ^ 2 / (1 + (N * t) ^ 2) = Real.pi * N := by
      simp_rw [div_eq_mul_inv, integral_const_mul]
      rw [Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) N,
        abs_of_pos (inv_pos.mpr hN), smul_eq_mul, integral_univ_inv_one_add_sq]
      field_simp [hN.ne']
    exact (integral_mono hg_sq_int hdom_int hg_sq_le).trans_eq hval
  have hpt : ∀ t : ℝ,
      ‖(if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
        else 0) *
       (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
       Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖ ≤ g (t + y) * g t := fun t => by
    rw [norm_mul, norm_mul]
    have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) =
            ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    have hd : ∀ u : ℝ, ‖(1 : ℂ) / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)‖ = g u := fun u => by
      rw [norm_div, norm_one, one_div, ← Real.sqrt_sq (norm_nonneg _), norm_archDen_sq]
    rw [hexp, mul_one, hd t]
    split_ifs
    · rw [hd (t + y)]
    · rw [norm_zero, zero_mul]; exact mul_nonneg (by dsimp [g]; positivity) (by dsimp [g]; positivity)
  have hg_mem2 : MemLp g 2 volume := (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr hg_sq_int
  have hgy_mem2 : MemLp (fun t => g (t + y)) 2 volume :=
    hg_mem2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume y)
  have hprod_int : Integrable (fun t => g (t + y) * g t) := hgy_mem2.integrable_mul hg_mem2
  have hnorm_int : Integrable (fun t : ℝ =>
      ‖(if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
        else 0) *
       (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
       Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))‖) := by
    have hm : Measurable (fun t : ℝ =>
        (if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
         else 0) *
        (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) :=
      ((Measurable.ite (measurableSet_le (measurable_id.add measurable_const).abs measurable_const)
        (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
    exact hprod_int.mono' hm.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_norm]; exact hpt t)
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => by dsimp [g]; positivity)
    (Filter.Eventually.of_forall fun _ => by dsimp [g]; positivity) hgy_mem2 hg_mem2
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [MeasureTheory.integral_add_right_eq_self (μ := volume) (fun t => g t ^ 2) y,
    Real.mul_self_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hcs
  calc ‖∫ t in -h2..h2, _‖
      ≤ ∫ t in -h2..h2, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in Set.Ioc (-h2) h2, g (t + y) * g t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_mono_on hnorm_int.integrableOn hprod_int.integrableOn
          measurableSet_Ioc fun t _ => hpt t
    _ ≤ ∫ t : ℝ, g (t + y) * g t :=
        MeasureTheory.setIntegral_le_integral hprod_int (Filter.Eventually.of_forall fun _ => by dsimp [g]; positivity)
    _ ≤ Real.pi * N := hcs.trans hg_L2

lemma shiftedArcIntegral2_aestronglyMeasurable {N h1 h2 : ℝ} {n : ℕ} (hh2 : 0 ≤ h2) :
    AEStronglyMeasurable (shiftedArcIntegral2 N h1 h2 n) volume := by
  unfold shiftedArcIntegral2
  have heq : (fun y : ℝ => ∫ t in -h2..h2,
      (if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I) else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) =
    fun y : ℝ => ∫ t in Set.Ioc (-h2) h2,
      (if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I) else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
    ext y; rw [intervalIntegral.integral_of_le (by linarith)]
  rw [heq]
  have hm2 : Measurable (fun p : ℝ × ℝ =>
      (if |p.2 + p.1| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((p.2 + p.1 : ℝ) : ℂ) * Complex.I) else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
    ((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
      (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
  exact hm2.aestronglyMeasurable.integral_prod_right'

private def archP (N u : ℝ) : ℂ :=
  1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)

private lemma archP_continuous {N : ℝ} (hN : 0 < N) : Continuous (archP N) := by
  have heq : archP N = majorProfile N 1 := by ext u; simp [archP, majorProfile]
  rw [heq]; exact majorProfile_continuous hN 1

private lemma norm_archP_le {N : ℝ} (hN : 0 < N) (u : ℝ) : ‖archP N u‖ ≤ N := by
  dsimp only [archP]; rw [norm_div, norm_one]
  have hd : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
    have hsq : (N⁻¹) ^ 2 ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ ^ 2 := by
      rw [norm_archDen_sq]; linarith [sq_nonneg (2 * Real.pi * u)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  calc 1 / ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
      ≤ 1 / N⁻¹ := div_le_div_of_nonneg_left zero_le_one (inv_pos.mpr hN) hd
    _ = N := by rw [one_div, inv_inv]

private lemma integral_smoothBoxHat_shiftedArcIntegral2_step1 {N σ a b h1 h2 : ℝ} {n : ℕ}
    (hN : 0 < N) (hσ : 0 < σ) (hab : a ≤ b) (_hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) :
    ∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y =
      ∫ t in Set.Ioc (-h2) h2, ∫ u in Set.Ioc (-h1) h1,
        smoothBoxHat σ a b (u - t) * archP N u * archP N t *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
  let P : ℝ → ℂ := archP N
  have hP_cont : Continuous P := archP_continuous hN
  have hP_le : ∀ u : ℝ, ‖P u‖ ≤ N := norm_archP_le hN
  let K1 : ℝ × ℝ → ℂ := fun p =>
    smoothBoxHat σ a b p.1 *
      ((if |p.2 + p.1| ≤ h1 then P (p.2 + p.1) else 0) * P p.2 *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ))))
  have hK1_int : Integrable K1 (volume.prod (volume.restrict (Set.Ioc (-h2) h2))) := by
    have hexp_cont1 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)
    have hmeas : Measurable K1 :=
      (smoothBoxHat_continuous.measurable.comp measurable_fst).mul
        (((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
          (hP_cont.measurable.comp (measurable_snd.add measurable_fst)) measurable_const).mul
          (hP_cont.measurable.comp measurable_snd)).mul hexp_cont1.measurable)
    have hdom : Integrable (fun p : ℝ × ℝ => ‖smoothBoxHat σ a b p.1‖ * N ^ 2)
        (volume.prod (volume.restrict (Set.Ioc (-h2) h2))) :=
      (((smoothBoxHat_integrable hσ hab).norm.mul_const (N ^ 2)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)))
        |>.congr (Filter.Eventually.of_forall fun p => mul_one _)
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K1]; rw [norm_mul, norm_mul, norm_mul]
    have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)) =
            ((-(2 * Real.pi * n * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    rw [hexp, mul_one]
    have h1 : ‖if |p.2 + p.1| ≤ h1 then P (p.2 + p.1) else 0‖ ≤ N := by
      split_ifs; exact hP_le _; rw [norm_zero]; exact hN.le
    nlinarith [norm_nonneg (smoothBoxHat σ a b p.1), mul_le_mul h1 (hP_le p.2) (norm_nonneg _) hN.le]
  have hstep1 : ∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y =
      ∫ t in Set.Ioc (-h2) h2, ∫ y : ℝ, K1 (y, t) := by
    have hlhs : (fun y : ℝ => smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) =
        fun y : ℝ => ∫ t in Set.Ioc (-h2) h2, K1 (y, t) := by
      ext y; unfold shiftedArcIntegral2; rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]; rfl
    rw [hlhs, MeasureTheory.integral_integral_swap hK1_int]
  have hinner : ∀ t : ℝ, ∫ y : ℝ, K1 (y, t) =
      ∫ u in Set.Ioc (-h1) h1, smoothBoxHat σ a b (u - t) * P u * P t *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := fun t => by
    have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun u : ℝ => K1 (u, t)) t
    rw [← hsh]
    have hfun : (fun u : ℝ => K1 (u - t, t)) =
        (Set.Icc (-h1) h1).indicator (fun u : ℝ => smoothBoxHat σ a b (u - t) * P u * P t *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) := by
      ext u; dsimp only [K1]; rw [show t + (u - t) = u by ring]
      by_cases hu : |u| ≤ h1
      · rw [ite_eq_left hu, Set.indicator_of_mem (abs_le.mp hu)]; ring
      · rw [ite_eq_right hu, Set.indicator_of_notMem (fun hm => hu (abs_le.mpr hm))]; ring
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  rw [hstep1]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => hinner t

private def archK2 (N σ a b : ℝ) (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  ((smoothBox σ a b p.2 : ℝ) : ℂ) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ))) *
    archP N p.1.2 * archP N p.1.1 * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)))

private lemma archK2_integrable {N σ a b h1 h2 : ℝ} {n : ℕ}
    (hN : 0 < N) (hσ : 0 < σ) (hab : a ≤ b) :
    Integrable (archK2 N σ a b n)
      (((volume.restrict (Set.Ioc (-h2) h2)).prod (volume.restrict (Set.Ioc (-h1) h1))).prod volume) := by
  have hP_cont : Continuous (archP N) := archP_continuous hN
  have hP_le : ∀ u : ℝ, ‖archP N u‖ ≤ N := norm_archP_le hN
  have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => N ^ 2 * smoothBox σ a b p.2)
      (((volume.restrict (Set.Ioc (-h2) h2)).prod (volume.restrict (Set.Ioc (-h1) h1))).prod volume) :=
    ((((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)))).mul_prod
      ((smoothBox_integrable hσ hab).const_mul (N ^ 2)))
      |>.congr (Filter.Eventually.of_forall fun _ => by simp only [one_mul])
  have hK2_cont : Continuous (archK2 N σ a b n) := by
    unfold archK2
    have hce1 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * ((p.1.2 - p.1.1 : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)))).neg)
    have hce2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.1.1 : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).neg)
    exact ((((Complex.continuous_ofReal.comp ((smoothBox_continuous hσ).comp continuous_snd)).mul
      hce1).mul (hP_cont.comp (continuous_snd.comp continuous_fst))).mul
      (hP_cont.comp (continuous_fst.comp continuous_fst))).mul hce2
  refine hdom.mono' hK2_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  unfold archK2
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
  have hp2 := mul_le_mul (hP_le p.1.2) (hP_le p.1.1) (norm_nonneg _) hN.le
  nlinarith [smoothBox_nonneg hσ hab p.2]

lemma integral_smoothBoxHat_shiftedArcIntegral2 {N σ a b h1 h2 : ℝ} {n : ℕ}
    (hN : 0 < N) (hσ : 0 < σ) (hab : a ≤ b) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) :
    ∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y =
      ∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h1 * archOne N⁻¹ ((n : ℝ) - v) h2 := by
  rw [integral_smoothBoxHat_shiftedArcIntegral2_step1 hN hσ hab hh1 hh2]
  have hK2_int : Integrable (archK2 N σ a b n)
      (((volume.restrict (Set.Ioc (-h2) h2)).prod (volume.restrict (Set.Ioc (-h1) h1))).prod volume) :=
    archK2_integrable hN hσ hab
  have hsub : ∀ t u : ℝ,
      smoothBoxHat σ a b (u - t) * archP N u * archP N t *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∫ v : ℝ, archK2 N σ a b n ((t, u), v) := fun t u => by
    unfold archK2
    rw [← fourier_smoothBox_eq_hat hσ hab (u - t), ← integral_mul_const, ← integral_mul_const, ← integral_mul_const]
  simp_rw [hsub]
  rw [← MeasureTheory.integral_prod (fun q : ℝ × ℝ => ∫ v : ℝ, archK2 N σ a b n (q, v)) hK2_int.integral_prod_left,
    MeasureTheory.integral_integral_swap (f := fun q v => archK2 N σ a b n (q, v)) hK2_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hfact : ∀ q : ℝ × ℝ, archK2 N σ a b n (q, v) =
      (((smoothBox σ a b v : ℝ) : ℂ) *
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (q.1 : ℂ))) * archP N q.1)) *
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (q.2 : ℂ))) * archP N q.2) := fun q => by
    unfold archK2
    have h1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((q.2 - q.1 : ℝ) : ℂ))) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (q.1 : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (q.1 : ℂ))) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (q.2 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((smoothBox σ a b v : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((q.2 - q.1 : ℝ) : ℂ))) *
          archP N q.2 * archP N q.1 * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (q.1 : ℂ)))
        = ((smoothBox σ a b v : ℝ) : ℂ) * archP N q.2 * archP N q.1 *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((q.2 - q.1 : ℝ) : ℂ))) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (q.1 : ℂ)))) := by ring
      _ = _ := by rw [h1]; ring
  dsimp only
  rw [show (fun q : ℝ × ℝ => archK2 N σ a b n (q, v)) =
      fun q : ℝ × ℝ =>
        (((smoothBox σ a b v : ℝ) : ℂ) *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (q.1 : ℂ))) * archP N q.1)) *
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (q.2 : ℂ))) * archP N q.2) from funext hfact]
  rw [MeasureTheory.integral_prod_mul
    (f := fun t : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) *
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (t : ℂ))) * archP N t))
    (g := fun u : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) * archP N u),
    integral_const_mul]
  have hA1 : ∫ u in Set.Ioc (-h1) h1,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) * archP N u = archOne N⁻¹ v h1 := by
    unfold archOne archP; rw [intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
  have hA2 : ∫ t in Set.Ioc (-h2) h2,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - v : ℝ) : ℂ) * (t : ℂ))) * archP N t =
      archOne N⁻¹ ((n : ℝ) - v) h2 := by
    unfold archOne archP; rw [intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  rw [hA1, hA2]; ring

lemma norm_integral_smoothBox_archOne_prod_sub_asym {N σ a b h1 h2 : ℝ} {n : ℕ}
    (hN : 3 ≤ N) (hσ : 0 < σ) (hab : a ≤ b) (hba : b - a ≤ 3 * N)
    (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hinv1_lo : 1 ≤ h1⁻¹) (hinv1_hi : h1⁻¹ ≤ N) (hNh1 : 1 + 2 * Real.pi * N * h1 ≤ (3 * N) ^ 2)
    (hinv2_lo : 1 ≤ h2⁻¹) (hinv2_hi : h2⁻¹ ≤ N) (hNh2 : 1 + 2 * Real.pi * N * h2 ≤ (3 * N) ^ 2) :
    ‖(∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h1 * archOne N⁻¹ ((n : ℝ) - v) h2) -
      Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ)‖ ≤
      64 * max h1⁻¹ h2⁻¹ * (Real.log (3 * N)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hM_le : ∀ {h : ℝ}, 0 < h → 1 + 2 * Real.pi * N * h ≤ (3 * N) ^ 2 →
      1 + Real.log (1 + 2 * Real.pi * h / N⁻¹) ≤ 3 * Real.log (3 * N) := fun {h} hh hNh => by
    rw [div_inv_eq_mul, show 2 * Real.pi * h * N = 2 * Real.pi * N * h by ring]
    have hlg : Real.log (1 + 2 * Real.pi * N * h) ≤ 2 * Real.log (3 * N) := by
      calc Real.log (1 + 2 * Real.pi * N * h) ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) hNh
        _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; norm_num
    linarith
  have hM1 := hM_le hh1 hNh1
  have hM2 := hM_le hh2 hNh2
  have hmain : (∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)) =
      Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) := by
    have hpt : (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)) =
        (Set.Ioo (0 : ℝ) (n : ℝ)).indicator (fun v : ℝ => Complex.exp (-(n : ℝ) / N) * ((smoothBox σ a b v : ℝ) : ℂ)) := by
      ext v; unfold expRayVal
      by_cases h0 : 0 < v
      · by_cases hn : 0 < (n : ℝ) - v
        · have hv : v ∈ Set.Ioo (0 : ℝ) (n : ℝ) := ⟨h0, by linarith⟩
          rw [Set.indicator_of_mem hv, ite_eq_left h0, ite_eq_left hn]
          rw [mul_assoc, mul_comm ((smoothBox σ a b v : ℝ) : ℂ)]
          congr 1; rw [← Complex.exp_add]; congr 1
          have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
          push_cast; field_simp [hN_ne]; ring
        · have hv : v ∉ Set.Ioo (0 : ℝ) (n : ℝ) := fun h => hn (by linarith [h.2])
          rw [Set.indicator_of_notMem hv, ite_eq_right hn, mul_zero]
      · have hv : v ∉ Set.Ioo (0 : ℝ) (n : ℝ) := fun h => h0 h.1
        rw [Set.indicator_of_notMem hv, ite_eq_right h0, mul_zero, zero_mul]
    rw [hpt, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    congr 1
    exact Complex.ofRealCLM.integral_comp_comm (smoothBox_integrable hσ hab).integrableOn
  rw [← hmain]
  have hcont_arch : ∀ {h : ℝ}, Continuous (fun v : ℝ => archOne N⁻¹ v h) := fun {h} => by
    unfold archOne
    have h2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) /
          (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) :=
      (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp continuous_snd)).neg)).div
        (continuous_const.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
        fun p => archDen_ne_zero (inv_pos.mpr hN0) p.2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-h) h
  have hint1 : Integrable (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h1 * archOne N⁻¹ ((n : ℝ) - v) h2) := by
    refine ((smoothBox_integrable hσ hab).const_mul ((3 * Real.log (3 * N)) ^ 2)).mono'
      (((Complex.continuous_ofReal.comp (smoothBox_continuous hσ)).mul hcont_arch).mul
        (hcont_arch.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have hb1 := (norm_archOne_le (inv_pos.mpr hN0) hh1 v).trans hM1
    have hb2 := (norm_archOne_le (inv_pos.mpr hN0) hh2 ((n : ℝ) - v)).trans hM2
    nlinarith [smoothBox_nonneg hσ hab v, mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)]
  have hint2 : Integrable (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)) := by
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ v) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    refine (smoothBox_integrable hσ hab).mono'
      (((Complex.continuous_ofReal.comp (smoothBox_continuous hσ)).measurable.mul hmeas).mul
        (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have hb1 := norm_expRayVal_le_one (inv_pos.mpr hN0) v
    have hb2 := norm_expRayVal_le_one (inv_pos.mpr hN0) ((n : ℝ) - v)
    calc smoothBox σ a b v * ‖expRayVal N⁻¹ v‖ * ‖expRayVal N⁻¹ ((n : ℝ) - v)‖
        ≤ smoothBox σ a b v * 1 * 1 := by
          have hs0 := smoothBox_nonneg hσ hab v
          exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 hs0) hb2 (norm_nonneg _) (mul_nonneg hs0 zero_le_one)
      _ = smoothBox σ a b v := by ring
  rw [← integral_sub hint1 hint2]
  let e1 : ℝ → ℝ := fun v => smoothBox σ a b v * ‖archOne N⁻¹ (0 + 1 * v) h1 - expRayVal N⁻¹ (0 + 1 * v)‖
  let e2 : ℝ → ℝ := fun v => smoothBox σ a b v * ‖archOne N⁻¹ ((n : ℝ) + (-1) * v) h2 - expRayVal N⁻¹ ((n : ℝ) + (-1) * v)‖
  have he1_int : Integrable e1 := by
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ (0 + 1 * v)) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    refine ((smoothBox_integrable hσ hab).const_mul (3 * Real.log (3 * N) + 1)).mono'
      ((smoothBox_continuous hσ).aestronglyMeasurable.mul
        (((hcont_arch.comp (by fun_prop)).measurable.sub hmeas).norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (smoothBox_nonneg hσ hab v) (norm_nonneg _))]
    have hbd : ‖archOne N⁻¹ (0 + 1 * v) h1 - expRayVal N⁻¹ (0 + 1 * v)‖ ≤ 3 * Real.log (3 * N) + 1 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_archOne_le (inv_pos.mpr hN0) hh1 _).trans hM1) (norm_expRayVal_le_one (inv_pos.mpr hN0) _))
    nlinarith [smoothBox_nonneg hσ hab v]
  have he2_int : Integrable e2 := by
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ ((n : ℝ) + (-1) * v)) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    refine ((smoothBox_integrable hσ hab).const_mul (3 * Real.log (3 * N) + 1)).mono'
      ((smoothBox_continuous hσ).aestronglyMeasurable.mul
        (((hcont_arch.comp (by fun_prop)).measurable.sub hmeas).norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (smoothBox_nonneg hσ hab v) (norm_nonneg _))]
    have hbd : ‖archOne N⁻¹ ((n : ℝ) + (-1) * v) h2 - expRayVal N⁻¹ ((n : ℝ) + (-1) * v)‖ ≤ 3 * Real.log (3 * N) + 1 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_archOne_le (inv_pos.mpr hN0) hh2 _).trans hM2) (norm_expRayVal_le_one (inv_pos.mpr hN0) _))
    nlinarith [smoothBox_nonneg hσ hab v]
  have hpt_diff : ∀ v : ℝ,
      ‖((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h1 * archOne N⁻¹ ((n : ℝ) - v) h2 -
        ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)‖ ≤
      (3 * Real.log (3 * N)) * e1 v + e2 v := fun v => by
    have hfact : ((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h1 * archOne N⁻¹ ((n : ℝ) - v) h2 -
        ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v) =
        ((smoothBox σ a b v : ℝ) : ℂ) *
          ((archOne N⁻¹ v h1 - expRayVal N⁻¹ v) * archOne N⁻¹ ((n : ℝ) - v) h2 +
           expRayVal N⁻¹ v * (archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v))) := by ring
    rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have htri := norm_add_le
      ((archOne N⁻¹ v h1 - expRayVal N⁻¹ v) * archOne N⁻¹ ((n : ℝ) - v) h2)
      (expRayVal N⁻¹ v * (archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)))
    rw [norm_mul, norm_mul] at htri
    have hb2 := (norm_archOne_le (inv_pos.mpr hN0) hh2 ((n : ℝ) - v)).trans hM2
    have hb3 := norm_expRayVal_le_one (inv_pos.mpr hN0) v
    have hnn := smoothBox_nonneg hσ hab v
    have he1_eq : e1 v = smoothBox σ a b v * ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ := by dsimp [e1]; simp
    have he2_eq : e2 v = smoothBox σ a b v * ‖archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)‖ := by
      dsimp [e2]; rw [show (n : ℝ) + (-1) * v = (n : ℝ) - v by ring]
    rw [he1_eq, he2_eq]
    have hstep1 : ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h2‖ +
        ‖expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)‖ ≤
        3 * Real.log (3 * N) * ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ +
        ‖archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)‖ := by
      have ha_le : ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h2‖ ≤
          3 * Real.log (3 * N) * ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ := by
        rw [mul_comm (3 * Real.log (3 * N))]; exact mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
      have hb_le := mul_le_mul_of_nonneg_right hb3 (norm_nonneg (archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)))
      linarith
    calc smoothBox σ a b v * ‖_‖
        ≤ smoothBox σ a b v * (3 * Real.log (3 * N) * ‖archOne N⁻¹ v h1 - expRayVal N⁻¹ v‖ +
            ‖archOne N⁻¹ ((n : ℝ) - v) h2 - expRayVal N⁻¹ ((n : ℝ) - v)‖) :=
          mul_le_mul_of_nonneg_left (htri.trans hstep1) hnn
      _ = _ := by ring
  have hbd1 := integral_smoothBox_archOne_err hN hσ hab hba hh1 hinv1_lo hinv1_hi hNh1 0 1 (Or.inl rfl)
  have hbd2 := integral_smoothBox_archOne_err hN hσ hab hba hh2 hinv2_lo hinv2_hi hNh2 (n : ℝ) (-1) (Or.inr rfl)
  have hm1 : h1⁻¹ ≤ max h1⁻¹ h2⁻¹ := le_max_left _ _
  have hm2 : h2⁻¹ ≤ max h1⁻¹ h2⁻¹ := le_max_right _ _
  have hL2 : Real.log (3 * N) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [hL_ge1]
  calc ‖∫ v : ℝ, _‖
      ≤ ∫ v : ℝ, ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ, ((3 * Real.log (3 * N)) * e1 v + e2 v) :=
        integral_mono (hint1.sub hint2).norm ((he1_int.const_mul _).add he2_int) hpt_diff
    _ = (3 * Real.log (3 * N)) * (∫ v : ℝ, e1 v) + (∫ v : ℝ, e2 v) := by
        rw [integral_add (he1_int.const_mul _) he2_int, integral_const_mul]
    _ ≤ (3 * Real.log (3 * N)) * (16 * max h1⁻¹ h2⁻¹ * Real.log (3 * N)) + 16 * max h1⁻¹ h2⁻¹ * Real.log (3 * N) := by
        have h1' : ∫ v : ℝ, e1 v ≤ 16 * max h1⁻¹ h2⁻¹ * Real.log (3 * N) := hbd1.trans (by nlinarith [hL_ge1])
        have h2' : ∫ v : ℝ, e2 v ≤ 16 * max h1⁻¹ h2⁻¹ * Real.log (3 * N) := hbd2.trans (by nlinarith [hL_ge1])
        nlinarith [hL_ge1, h1', h2']
    _ ≤ 64 * max h1⁻¹ h2⁻¹ * (Real.log (3 * N)) ^ 2 := by
        have hpos_m : 0 ≤ max h1⁻¹ h2⁻¹ := le_trans (inv_nonneg.mpr hh1.le) hm1
        have h16 : 16 * max h1⁻¹ h2⁻¹ * Real.log (3 * N) ≤ 16 * max h1⁻¹ h2⁻¹ * (Real.log (3 * N)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
        linarith

/-! ### Part 2: Two-coefficient Ramanujan mass `ramMassAB` and exact `localProduct (A * B * n)` identity -/

def ramMassAB (A B n q : ℕ) : ℂ :=
  arithAmpLocal (q / Nat.gcd q A) * arithAmpLocal (q / Nat.gcd q B) *
    ∑ c ∈ (Finset.range q).filter (fun c => c.Coprime q), rationalPhase n q c

lemma arithAmpLocal_modulusOf {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    arithAmpLocal (modulusOf T) = ∏ p ∈ T, ((-1 : ℂ) / ((p : ℂ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [modulusOf, arithAmpLocal]
  | insert p T hp ih =>
    have hP := hT p (Finset.mem_insert_self ..)
    have hT' : ∀ q ∈ T, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (modulusOf T) := by
      unfold modulusOf
      exact Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hP (hT' q hq)).mpr (fun e => hp (e ▸ hq))
    have hmod : modulusOf (insert p T) = p * modulusOf T := Finset.prod_insert hp
    have hμ : moebius (p * modulusOf T) = -moebius (modulusOf T) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hP]; ring
    have hφ : (p * modulusOf T).totient = (p - 1) * (modulusOf T).totient := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hP]
    rw [Finset.prod_insert hp, ← ih hT']
    unfold arithAmpLocal
    rw [hmod, hμ, hφ]
    push_cast
    rw [Nat.cast_sub hP.one_le, Nat.cast_one]
    rw [div_mul_div_comm, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

lemma ramMassAB_eq_zero_of_not_squarefree {A B n q : ℕ}
    (hAB : Nat.Coprime A B) (hnsq : ¬ Squarefree q) :
    ramMassAB A B n q = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramMassAB, arithAmpLocal]
  · rw [Squarefree] at hnsq; push Not at hnsq
    obtain ⟨r, hrr, hrnu⟩ := hnsq
    have hr0 : r ≠ 0 := fun h0 => by subst h0; simp at hrr; exact hq0 hrr
    have hr1 : r ≠ 1 := fun h1 => hrnu (h1 ▸ isUnit_one)
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    have hpp : p * p ∣ q := (mul_dvd_mul hpr hpr).trans hrr
    have hnot : ¬ p ∣ A ∨ ¬ p ∣ B := by
      by_contra hboth; push Not at hboth
      exact hp.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hboth.1 hboth.2)
    have hdiv_nsq : ∀ M : ℕ, ¬ p ∣ M → ¬ Squarefree (q / Nat.gcd q M) := fun M hpM hsq => by
      have hcop : Nat.Coprime (p * p) (Nat.gcd q M) := by
        have hc : Nat.Coprime p (Nat.gcd q M) :=
          hp.coprime_iff_not_dvd.mpr fun h => hpM (h.trans (Nat.gcd_dvd_right q M))
        exact hc.mul_left hc
      have hqeq : q = Nat.gcd q M * (q / Nat.gcd q M) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q M)).symm
      have hpp' : p * p ∣ q / Nat.gcd q M := hcop.dvd_of_dvd_mul_left (hqeq ▸ hpp)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp'))
    unfold ramMassAB arithAmpLocal
    rcases hnot with hpA | hpB
    · rw [moebius_eq_zero_of_not_squarefree (hdiv_nsq A hpA)]; simp
    · rw [moebius_eq_zero_of_not_squarefree (hdiv_nsq B hpB)]; simp

private lemma modulusOf_div_gcd {S : Finset ℕ} {M : ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    modulusOf S / Nat.gcd (modulusOf S) M = modulusOf (S.filter (fun p => ¬ p ∣ M)) := by
  classical
  let SA := S.filter (fun p => p ∣ M)
  let S1 := S.filter (fun p => ¬ p ∣ M)
  have hpart : modulusOf S = modulusOf SA * modulusOf S1 := by
    unfold modulusOf; exact (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ M) id).symm
  have hSA_pos : 0 < modulusOf SA := Finset.prod_pos fun p hp => (hS p (Finset.mem_filter.mp hp).1).pos
  have hSA_dvd_M : modulusOf SA ∣ M := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p ∧ p ∣ M) → modulusOf T ∣ M := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; simp [modulusOf]
      | insert p T hp ih =>
        intro h
        have hP := (h p (Finset.mem_insert_self ..)).1
        have hpM := (h p (Finset.mem_insert_self ..)).2
        have hT' : ∀ q ∈ T, Nat.Prime q ∧ q ∣ M := fun q hq => h q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (modulusOf T) := by
          unfold modulusOf
          exact Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hP (hT' q hq).1).mpr (fun e => hp (e ▸ hq))
        change (∏ q ∈ insert p T, q) ∣ M
        rw [Finset.prod_insert hp]
        exact hcop.mul_dvd_of_dvd_of_dvd hpM (ih hT')
    exact hgen SA fun p hp => ⟨hS p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hS1_cop : Nat.Coprime (modulusOf S1) M := by
    unfold modulusOf
    exact Nat.coprime_prod_left_iff.mpr fun p hp =>
      (hS p (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2
  have hgcd_eq : Nat.gcd (modulusOf S) M = modulusOf SA := by
    have h1 : modulusOf SA ∣ Nat.gcd (modulusOf S) M :=
      Nat.dvd_gcd (hpart ▸ dvd_mul_right _ _) hSA_dvd_M
    have h2 : Nat.gcd (modulusOf S) M ∣ modulusOf SA := by
      have hd_q : Nat.gcd (modulusOf S) M ∣ modulusOf SA * modulusOf S1 := hpart ▸ Nat.gcd_dvd_left _ _
      have hcop_d : Nat.Coprime (Nat.gcd (modulusOf S) M) (modulusOf S1) :=
        (hS1_cop.symm).coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hcop_d.dvd_of_dvd_mul_right hd_q
    exact Nat.dvd_antisymm h2 h1
  rw [hgcd_eq, hpart, Nat.mul_div_cancel_left _ hSA_pos]

lemma ramMassAB_support {A B n : ℕ} (hAB : Nat.Coprime A B)
    (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ramMassAB A B n (modulusOf S) = (localProduct (A * B * n) S : ℂ) := by
  classical
  unfold ramMassAB
  rw [modulusOf_div_gcd hS, modulusOf_div_gcd hS,
    arithAmpLocal_modulusOf fun p hp => hS p (Finset.mem_filter.mp hp).1,
    arithAmpLocal_modulusOf fun p hp => hS p (Finset.mem_filter.mp hp).1]
  have hRam : ∑ c ∈ (Finset.range (modulusOf S)).filter (fun c => c.Coprime (modulusOf S)),
      rationalPhase n (modulusOf S) c = ∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0) - 1) :=
    squarefree_ramanujan_sum S hS n
  rw [hRam]
  have hA_prod : ∏ p ∈ S.filter (fun p => ¬ p ∣ A), ((-1 : ℂ) / ((p : ℂ) - 1)) =
      ∏ p ∈ S, (if p ∣ A then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  have hB_prod : ∏ p ∈ S.filter (fun p => ¬ p ∣ B), ((-1 : ℂ) / ((p : ℂ) - 1)) =
      ∏ p ∈ S, (if p ∣ B then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  rw [hA_prod, hB_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  unfold localProduct; push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hP := hS p hp
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hP.one_lt
    intro heq; have := congrArg Complex.re heq; simp at this; linarith
  by_cases hpA : p ∣ A
  · have hpB : ¬ p ∣ B := fun h => hP.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hpA h)
    have hpn : ¬ p ∣ n := fun h => hP.not_dvd_one (hAn.gcd_eq_one ▸ Nat.dvd_gcd hpA h)
    have hpABn : p ∣ A * B * n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA B) n
    simp only [ite_eq_left hpA, ite_eq_right hpB, ite_eq_right hpn, localTerm, ite_eq_left hpABn]
    push_cast; ring
  · by_cases hpB : p ∣ B
    · have hpn : ¬ p ∣ n := fun h => hP.not_dvd_one (hBn.gcd_eq_one ▸ Nat.dvd_gcd hpB h)
      have hpABn : p ∣ A * B * n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB A) n
      simp only [ite_eq_right hpA, ite_eq_left hpB, ite_eq_right hpn, localTerm, ite_eq_left hpABn]
      push_cast; ring
    · have hiff : p ∣ A * B * n ↔ p ∣ n := by
        constructor
        · intro h
          rcases hP.dvd_mul.mp h with hAB' | hn'
          · rcases hP.dvd_mul.mp hAB' with hA' | hB'
            · exact absurd hA' hpA
            · exact absurd hB' hpB
          · exact hn'
        · exact fun h => dvd_mul_of_dvd_right h (A * B)
      by_cases hpn : p ∣ n
      · have hpABn : p ∣ A * B * n := hiff.mpr hpn
        simp only [ite_eq_right hpA, ite_eq_right hpB, ite_eq_left hpn, localTerm, ite_eq_left hpABn]
        push_cast; field_simp [hp1]
      · have hpABn : ¬ p ∣ A * B * n := fun h => hpn (hiff.mp h)
        simp only [ite_eq_right hpA, ite_eq_right hpB, ite_eq_right hpn, localTerm, ite_eq_right hpABn]
        push_cast; field_simp [hp1]; ring

lemma sum_moduli_by_support_AB {A B n Q0 : ℕ}
    (hA : 0 < A) (hAB : Nat.Coprime A B) (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n)
    (I : ℕ → ℂ) :
    (∑ q ∈ (Finset.Icc 1 (A * Q0)).filter (fun q => q / Nat.gcd q A ≤ Q0 ∧ q / Nat.gcd q B ≤ Q0),
        ramMassAB A B n q * I q) =
      ∑ s ∈ (primesThrough Q0).powerset,
        if modulusOf s / Nat.gcd (modulusOf s) A ≤ Q0 ∧ modulusOf s / Nat.gcd (modulusOf s) B ≤ Q0
        then (localProduct (A * B * n) s : ℂ) * I (modulusOf s) else 0 := by
  classical
  let Qset := (Finset.Icc 1 (A * Q0)).filter (fun q => q / Nat.gcd q A ≤ Q0 ∧ q / Nat.gcd q B ≤ Q0)
  let T := Qset.filter Squarefree
  let U := ((primesThrough Q0).powerset).filter
    (fun s => modulusOf s / Nat.gcd (modulusOf s) A ≤ Q0 ∧ modulusOf s / Nat.gcd (modulusOf s) B ≤ Q0)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hqset, hsq⟩ := Finset.mem_filter.mp h
      obtain ⟨hIcc, hqA, hqB⟩ := Finset.mem_filter.mp hqset
      have hq_pos : 0 < q := (Finset.mem_Icc.mp hIcc).1
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        by rw [he]; exact ⟨hqA, hqB⟩⟩, he⟩
      intro p hp
      have hP := Nat.prime_of_mem_primeFactors hp
      have hpq := Nat.dvd_of_mem_primeFactors hp
      have hpQ0 : p ≤ Q0 := by
        by_cases hpA : p ∣ A
        · have hpB : ¬ p ∣ B := fun hB => hP.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hpA hB)
          have hcop : Nat.Coprime p (Nat.gcd q B) :=
            hP.coprime_iff_not_dvd.mpr fun h => hpB (h.trans (Nat.gcd_dvd_right q B))
          have hqeq : q = Nat.gcd q B * (q / Nat.gcd q B) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q B)).symm
          have hpd : p ∣ q / Nat.gcd q B := hcop.dvd_of_dvd_mul_left (hqeq ▸ hpq)
          have hpos : 0 < q / Nat.gcd q B :=
            Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q B)) (Nat.gcd_pos_of_pos_left B hq_pos)
          exact (Nat.le_of_dvd hpos hpd).trans hqB
        · have hcop : Nat.Coprime p (Nat.gcd q A) :=
            hP.coprime_iff_not_dvd.mpr fun h => hpA (h.trans (Nat.gcd_dvd_right q A))
          have hqeq : q = Nat.gcd q A * (q / Nat.gcd q A) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q A)).symm
          have hpd : p ∣ q / Nat.gcd q A := hcop.dvd_of_dvd_mul_left (hqeq ▸ hpq)
          have hpos : 0 < q / Nat.gcd q A :=
            Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q A)) (Nat.gcd_pos_of_pos_left A hq_pos)
          exact (Nat.le_of_dvd hpos hpd).trans hqA
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpQ0), hP⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      obtain ⟨_, hqA, hqB⟩ := Finset.mem_filter.mp hs
      have hpos : 1 ≤ modulusOf s := Finset.prod_pos fun p hp => (hprime hs p hp).pos
      have hle : modulusOf s ≤ A * Q0 := by
        have hqeq : modulusOf s = Nat.gcd (modulusOf s) A * (modulusOf s / Nat.gcd (modulusOf s) A) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        have hgcd_le : Nat.gcd (modulusOf s) A ≤ A := Nat.le_of_dvd hA (Nat.gcd_dvd_right _ _)
        rw [hqeq]; exact Nat.mul_le_mul hgcd_le hqA
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hqA, hqB⟩, hsqp⟩
  have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := fun s hs t ht he =>
    (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc ∑ q ∈ Qset, ramMassAB A B n q * I q
      = ∑ q ∈ T, ramMassAB A B n q * I q := by
        symm
        refine Finset.sum_subset (Finset.filter_subset ..) fun q hq hnq => ?_
        have hs : ¬ Squarefree q := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
        rw [ramMassAB_eq_zero_of_not_squarefree hAB hs, zero_mul]
    _ = ∑ s ∈ U, ramMassAB A B n (modulusOf s) * I (modulusOf s) := by rw [heq, Finset.sum_image hinj]
    _ = ∑ s ∈ U, (localProduct (A * B * n) s : ℂ) * I (modulusOf s) :=
        Finset.sum_congr rfl fun s hs => by rw [ramMassAB_support hAB hAn hBn (hprime hs)]
    _ = _ := Finset.sum_filter ..

/-! ### Part 3: Circle integral of `arcCore_A(A•(x+y)) * arcCore_B(B•x) * fourier(-n) x` -/

private lemma majorProfile_scaled_eq {N : ℝ} {A q : ℕ} (hA : 0 < A) (t : ℝ) :
    majorProfile (N / (A : ℝ)) q ((A : ℝ) * t) =
      ((1 / (A : ℝ) : ℝ) : ℂ) * arithAmpLocal q *
        (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) := by
  unfold majorProfile arithAmpLocal
  have hA' : ((A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hA.ne')
  have hden : (((N / (A : ℝ))⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (((A : ℝ) * t : ℝ) : ℂ) * Complex.I =
      ((A : ℝ) : ℂ) * ((((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) := by
    push_cast; field_simp [hA']
  rw [hden]; push_cast; field_simp [hA']

private lemma disjoint_joint_arcs_AB {A B Q0 Qmax : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hQ0 : 1 ≤ Q0) (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Qmax : ℝ))
    {q c q' c' : ℕ} (hq : 0 < q) (hqle : q ≤ A * Q0) (hc : c < q) (hcop : c.Coprime q)
    (hq' : 0 < q') (hq'le : q' ≤ A * Q0) (hc' : c' < q') (hcop' : c'.Coprime q')
    (x : AddCircle (1 : ℝ))
    (hx : |arcCoordinate (q, c) x| ≤ 1 / (16 * (A : ℝ) * (B : ℝ) * ((q / Nat.gcd q B : ℕ) : ℝ) * (Qmax : ℝ)))
    (hx' : |arcCoordinate (q', c') x| ≤ 1 / (16 * (A : ℝ) * (B : ℝ) * ((q' / Nat.gcd q' B : ℕ) : ℝ) * (Qmax : ℝ))) :
    (q, c) = (q', c') := by
  have hqB_ge : (q : ℝ) ≤ (B : ℝ) * ((q / Nat.gcd q B : ℕ) : ℝ) := by
    have h1 : q = Nat.gcd q B * (q / Nat.gcd q B) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q B)).symm
    have h2 : Nat.gcd q B ≤ B := Nat.le_of_dvd hB (Nat.gcd_dvd_right q B)
    have h3 : q ≤ B * (q / Nat.gcd q B) := by nth_rw 1 [h1]; exact Nat.mul_le_mul_right _ h2
    exact_mod_cast h3
  have hq'B_ge : (q' : ℝ) ≤ (B : ℝ) * ((q' / Nat.gcd q' B : ℕ) : ℝ) := by
    have h1 : q' = Nat.gcd q' B * (q' / Nat.gcd q' B) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q' B)).symm
    have h2 : Nat.gcd q' B ≤ B := Nat.le_of_dvd hB (Nat.gcd_dvd_right q' B)
    have h3 : q' ≤ B * (q' / Nat.gcd q' B) := by nth_rw 1 [h1]; exact Nat.mul_le_mul_right _ h2
    exact_mod_cast h3
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'_r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hQmax_r : (0 : ℝ) < (Qmax : ℝ) := by
    have : (0 : ℝ) < 4 * (A : ℝ) * (Q0 : ℝ) := by positivity
    linarith
  have hle1 : |arcCoordinate (q, c) x| ≤ 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ)) := by
    refine hx.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hmul := mul_le_mul_of_nonneg_left hqB_ge (by positivity : 0 ≤ 16 * (A : ℝ) * (Qmax : ℝ))
    linarith only [hmul]
  have hle2 : |arcCoordinate (q', c') x| ≤ 1 / (16 * (A : ℝ) * (q' : ℝ) * (Qmax : ℝ)) := by
    refine hx'.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hmul := mul_le_mul_of_nonneg_left hq'B_ge (by positivity : 0 ≤ 16 * (A : ℝ) * (Qmax : ℝ))
    linarith only [hmul]
  set s := arcCoordinate (q, c) x
  set t := arcCoordinate (q', c') x
  have heq_c : (((s + arcCenter (q, c)) - (t + arcCenter (q', c')) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, lift_arcCoordinate (q, c) x, lift_arcCoordinate (q', c') x, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at heq_c
  obtain ⟨k, hk⟩ := heq_c
  rw [zsmul_eq_mul, mul_one] at hk
  let D : ℤ := (c : ℤ) * (q' : ℤ) - (c' : ℤ) * (q : ℤ) - k * (q : ℤ) * (q' : ℤ)
  have hD_eq : (D : ℝ) = (t - s) * (q : ℝ) * (q' : ℝ) := by
    have h1 : (c : ℝ) / (q : ℝ) - (c' : ℝ) / (q' : ℝ) - (k : ℝ) = t - s := by
      dsimp only [arcCenter] at hk; linarith
    rw [← h1]; dsimp only [D]; push_cast; field_simp [hq_r.ne', hq'_r.ne']
  have hD_lt1 : |(D : ℝ)| < 1 := by
    rw [hD_eq, abs_mul, abs_mul, abs_of_pos hq_r, abs_of_pos hq'_r]
    have hts : |t - s| ≤ |t| + |s| := by
      have : t - s = t + (-s) := sub_eq_add_neg t s
      rw [this]; exact (abs_add_le t (-s)).trans_eq (by rw [abs_neg])
    have hq_le' : (q : ℝ) ≤ (A : ℝ) * (Q0 : ℝ) := by exact_mod_cast hqle
    have hq'_le' : (q' : ℝ) ≤ (A : ℝ) * (Q0 : ℝ) := by exact_mod_cast hq'le
    have ht_bd : |t| * (q : ℝ) * (q' : ℝ) ≤ 1 / 64 := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hQ01 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
      have hden_ge : 16 * (A : ℝ) * (4 * (A : ℝ) * (Q0 : ℝ)) ≤ 16 * (A : ℝ) * (Qmax : ℝ) :=
        mul_le_mul_of_nonneg_left h4A (by positivity)
      calc |t| * (q : ℝ) * (q' : ℝ)
          ≤ (1 / (16 * (A : ℝ) * (q' : ℝ) * (Qmax : ℝ))) * (q : ℝ) * (q' : ℝ) := by gcongr
        _ = (q : ℝ) / (16 * (A : ℝ) * (Qmax : ℝ)) := by field_simp [hq'_r.ne', hA'.ne', hQmax_r.ne']
        _ ≤ ((A : ℝ) * (Q0 : ℝ)) / (16 * (A : ℝ) * (4 * (A : ℝ) * (Q0 : ℝ))) :=
            div_le_div₀ (by positivity) hq_le' (by positivity) hden_ge
        _ ≤ 1 / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hAsq : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hA1]
            have : (A : ℝ) * (Q0 : ℝ) ≤ (A : ℝ) ^ 2 * (Q0 : ℝ) := by nlinarith only [hAsq, hQ01]
            linarith only [this]
    have hs_bd : |s| * (q : ℝ) * (q' : ℝ) ≤ 1 / 64 := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hQ01 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
      have hden_ge : 16 * (A : ℝ) * (4 * (A : ℝ) * (Q0 : ℝ)) ≤ 16 * (A : ℝ) * (Qmax : ℝ) :=
        mul_le_mul_of_nonneg_left h4A (by positivity)
      calc |s| * (q : ℝ) * (q' : ℝ)
          ≤ (1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))) * (q : ℝ) * (q' : ℝ) := by gcongr
        _ = (q' : ℝ) / (16 * (A : ℝ) * (Qmax : ℝ)) := by field_simp [hq_r.ne', hA'.ne', hQmax_r.ne']
        _ ≤ ((A : ℝ) * (Q0 : ℝ)) / (16 * (A : ℝ) * (4 * (A : ℝ) * (Q0 : ℝ))) :=
            div_le_div₀ (by positivity) hq'_le' (by positivity) hden_ge
        _ ≤ 1 / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hAsq : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hA1]
            have : (A : ℝ) * (Q0 : ℝ) ≤ (A : ℝ) ^ 2 * (Q0 : ℝ) := by nlinarith only [hAsq, hQ01]
            linarith only [this]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hts hq_r.le) hq'_r.le
    linarith only [hmul, ht_bd, hs_bd]
  have hD0 : D = 0 := by
    have h1 : ((|D| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa only [Int.cast_abs, Int.cast_one] using hD_lt1
    exact Int.abs_lt_one_iff.mp (Int.cast_lt.mp h1)
  have hts0 : t = s := by
    have h0 : (t - s) * (q : ℝ) * (q' : ℝ) = 0 := by rw [← hD_eq, hD0, Int.cast_zero]
    have h1 : t - s = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | hq'0
      · exact (mul_eq_zero.mp h2).resolve_right hq_r.ne'
      · exact absurd hq'0 hq'_r.ne'
    linarith
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) = (c : ℝ) / (q : ℝ) - (c' : ℝ) / (q' : ℝ) := by
      dsimp only [arcCenter] at hk; linarith
    have hc_lt : (c : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_r).mpr (by exact_mod_cast hc)
    have hc'_lt : (c' : ℝ) / (q' : ℝ) < 1 := (div_lt_one hq'_r).mpr (by exact_mod_cast hc')
    have hc_nn : 0 ≤ (c : ℝ) / (q : ℝ) := by positivity
    have hc'_nn : 0 ≤ (c' : ℝ) / (q' : ℝ) := by positivity
    have hk_lt1 : |(k : ℝ)| < 1 := by rw [h1, abs_lt]; constructor <;> linarith
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt1)
  have hcq : c * q' = c' * q := by
    have h1 : (c : ℤ) * (q' : ℤ) = (c' : ℤ) * (q : ℤ) := by dsimp only [D] at hD0; rw [hk0] at hD0; linarith
    exact_mod_cast h1
  have hqq' : q = q' := by
    have h1 : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left ⟨c', by linarith [hcq]⟩
    have h2 : q' ∣ q := hcop'.symm.dvd_of_dvd_mul_left ⟨c, by linarith [hcq]⟩
    exact Nat.dvd_antisymm h1 h2
  have hcc' : c = c' := by subst hqq'; exact Nat.eq_of_mul_eq_mul_right hq hcq
  exact Prod.ext hqq' hcc'

def jointArcIndicesAB (A B Q0 : ℕ) : Finset (ℕ × ℕ) :=
  (majorArcIndices (A * Q0)).filter (fun i => i.1 / Nat.gcd i.1 A ≤ Q0 ∧ i.1 / Nat.gcd i.1 B ≤ Q0)

private lemma scaled_arc_of_joint {M q c Q0 : ℕ} (hM : 0 < M) (hq : 0 < q)
    (_hc : c < q) (hcop : c.Coprime q) (hqM : q / Nat.gcd q M ≤ Q0) :
    ∃ a1 : ℕ, (q / Nat.gcd q M, a1) ∈ majorArcIndices Q0 ∧
      M • (arcCenter (q, c) : AddCircle (1 : ℝ)) = (arcCenter (q / Nat.gcd q M, a1) : AddCircle (1 : ℝ)) := by
  let d := Nat.gcd q M
  let q1 := q / d
  let a1 := ((M / d) * c) % q1
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right q hM
  have hq1_pos : 0 < q1 := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q M)) hd_pos
  have ha1_lt : a1 < q1 := Nat.mod_lt _ hq1_pos
  have ha1_cop : a1.Coprime q1 := by
    have hc1 : Nat.Coprime (M / d) q1 := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
    have hc2 : Nat.Coprime c q1 := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q M))
    have hc3 : Nat.Coprime ((M / d) * c) q1 := hc1.mul_left hc2
    rw [Nat.coprime_iff_gcd_eq_one]
    have hrec : Nat.gcd q1 ((M / d) * c) = Nat.gcd a1 q1 := Nat.gcd_rec q1 ((M / d) * c)
    rw [← hrec, Nat.gcd_comm]; exact hc3.gcd_eq_one
  refine ⟨a1, mem_majorArcIndices.mpr ⟨hq1_pos, hqM, ha1_lt, ha1_cop⟩, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hMd : M = d * (M / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q M)).symm
  have hqd : q = d * q1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q M)).symm
  have hdm : (M / d) * c = q1 * ((M / d) * c / q1) + a1 := (Nat.div_add_mod ((M / d) * c) q1).symm
  have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hq1_r : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
  have hq_r : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEq : (M : ℝ) * arcCenter (q, c) = ((((M / d) * c / q1 : ℕ) : ℝ) + arcCenter (q1, a1)) := by
    unfold arcCenter
    have hM_r : (M : ℝ) = (d : ℝ) * ((M / d : ℕ) : ℝ) := by exact_mod_cast hMd
    have hq_eq : (q : ℝ) = (d : ℝ) * (q1 : ℝ) := by exact_mod_cast hqd
    have hdm_r : ((M / d : ℕ) : ℝ) * (c : ℝ) = (q1 : ℝ) * (((M / d) * c / q1 : ℕ) : ℝ) + (a1 : ℝ) := by
      exact_mod_cast hdm
    rw [hM_r, hq_eq]
    field_simp [hd_r, hq1_r]
    linarith [hdm_r]
  rw [hEq, QuotientAddGroup.mk_add]
  have hzero : ((((M / d) * c / q1 : ℕ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨(((M / d) * c / q1 : ℕ) : ℤ), by rw [zsmul_eq_mul, mul_one, Int.cast_natCast]⟩
  rw [hzero, zero_add]

private lemma disjoint_arc_unique_local {N : ℝ} {Q : ℕ} (hN : 0 < N) (h3 : 3 * (Q : ℝ) ^ 2 ≤ N)
    {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices Q) (hj : j ∈ majorArcIndices Q)
    (x : AddCircle (1 : ℝ))
    (hxi : |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1)
    (hxj : |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1) : i = j :=
  unique_arc_of_equal_lifts hN (Nat.cast_nonneg Q) (by nlinarith) hi hj hxi hxj
    ((lift_arcCoordinate i x).trans (lift_arcCoordinate j x).symm)

private lemma norm_majorProfile_le_N {N : ℝ} {q : ℕ} (hN : 0 < N) (hq : 0 < q) (t : ℝ) :
    ‖majorProfile N q t‖ ≤ N := by
  unfold majorProfile
  rw [norm_div, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hmu : |(moebius q : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [moebius_apply_of_squarefree hsq]; simp
    · rw [moebius_eq_zero_of_not_squarefree hsq]; simp
  have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h1 : |(moebius q : ℝ)| / (q.totient : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr (hmu.trans hphi)
  have hre : ((((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)).re = N⁻¹ := by simp
  have hden : N⁻¹ ≤ ‖(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)‖ := by
    calc N⁻¹ = |((((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)).re| := by
          rw [hre, abs_of_pos (inv_pos.mpr hN)]
      _ ≤ ‖(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
  calc |(moebius q : ℝ)| / (q.totient : ℝ) /
        ‖(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)‖
      ≤ 1 / N⁻¹ := div_le_div₀ zero_le_one h1 (inv_pos.mpr hN) hden
    _ = N := by rw [one_div, inv_inv]

lemma arcCore_shifted_AB_mul_eq_sum {N y : ℝ} {A B Q0 Q_A Q_B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (x : AddCircle (1 : ℝ)) :
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
      arcCore (N / (B : ℝ)) Q0 wB (B • x) =
    ∑ p ∈ jointArcIndicesAB A B Q0,
      if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
         |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
      then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
           majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
      else 0 := by
  intro Qmax wA wB
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNA : 0 < N / (A : ℝ) := div_pos hN hA'
  have hNB : 0 < N / (B : ℝ) := div_pos hN hB'
  have h3QA : 3 * (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ) := (le_div_iff₀ hA').mpr (by linarith)
  have h3QB : 3 * (Q_B : ℝ) ^ 2 ≤ N / (B : ℝ) := (le_div_iff₀ hB').mpr (by linarith)
  have hQmax_geB : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
  have hQmax_geA : (Q_A : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_left Q_A Q_B
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    linarith
  have hwA_le : ∀ q, 1 ≤ q → wA q ≤ arcWidth (N / (A : ℝ)) (Q_A : ℝ) q := fun q hq => by
    dsimp only [wA]; unfold arcWidth
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hQA_pos : (0 : ℝ) < (Q_A : ℝ) := by exact_mod_cast (hQ0.trans hQ0A)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (q : ℝ) * (N / (A : ℝ)) = (q : ℝ) * N / (A : ℝ) := by ring
    rw [h1, div_le_iff₀ hA']
    have h2 : 16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ) * (Q_A : ℝ) * (A : ℝ) =
        (q : ℝ) * (16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * (Qmax : ℝ)) := by ring
    nlinarith
  have hwB_le : ∀ q, 1 ≤ q → wB q ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) q := fun q hq => by
    dsimp only [wB]; unfold arcWidth
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hQB_pos : (0 : ℝ) < (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (q : ℝ) * (N / (B : ℝ)) = (q : ℝ) * N / (B : ℝ) := by ring
    rw [h1, div_le_iff₀ hB']
    have h2 : 16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ) * (Q_B : ℝ) * (B : ℝ) =
        (q : ℝ) * (16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * (Qmax : ℝ)) := by ring
    nlinarith
  have hsubA : majorArcIndices Q0 ⊆ majorArcIndices Q_A := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0A, h3, h4⟩
  have hsubB : majorArcIndices Q0 ⊆ majorArcIndices Q_B := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
    exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0B, h3, h4⟩
  have hcoord_eq : ∀ (i : ℕ × ℕ) (u : ℝ), |u| < 1 / 2 →
      arcCoordinate i (((u : ℝ) : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = u := fun i u hu => by
    unfold arcCoordinate; rw [add_sub_cancel_right]
    have hmem : u ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      exact ⟨by linarith [(abs_lt.mp hu).1], (abs_lt.mp hu).2.le⟩
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
  have h4A_max : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Qmax : ℝ) := h4A.trans hQmax_geB
  by_cases hex : ∃ p ∈ jointArcIndicesAB A B Q0,
      |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
      |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
  · obtain ⟨p₀, hp₀, hxp₀A, hxp₀B⟩ := hex
    obtain ⟨hp₀m, hp₀A, hp₀B⟩ := Finset.mem_filter.mp hp₀
    obtain ⟨hq0, hq0le, hc0, hcop0⟩ := mem_majorArcIndices.mp hp₀m
    -- RHS collapses to the single term `p₀` by `disjoint_joint_arcs_AB`
    have hrhs_uniq : ∀ p ∈ jointArcIndicesAB A B Q0, p ≠ p₀ →
        (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
            |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
         then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
              majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
         else 0) = 0 := fun p hp hne => by
      rw [ite_eq_right]; rintro ⟨_, hxB⟩
      obtain ⟨hpm, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq, hqle, hc, hcop⟩ := mem_majorArcIndices.mp hpm
      have h1 : |arcCoordinate p x| ≤ 1 / (16 * (A : ℝ) * (B : ℝ) * ((p.1 / Nat.gcd p.1 B : ℕ) : ℝ) * (Qmax : ℝ)) := by
        dsimp only [wB] at hxB; convert hxB using 1; ring
      have h2 : |arcCoordinate p₀ x| ≤ 1 / (16 * (A : ℝ) * (B : ℝ) * ((p₀.1 / Nat.gcd p₀.1 B : ℕ) : ℝ) * (Qmax : ℝ)) := by
        dsimp only [wB] at hxp₀B; convert hxp₀B using 1; ring
      exact hne (disjoint_joint_arcs_AB hA hB hQ0 h4A_max hq hqle hc hcop hq0 hq0le hc0 hcop0 x h1 h2)
    rw [Finset.sum_eq_single p₀ hrhs_uniq (fun h => absurd hp₀ h), ite_eq_left ⟨hxp₀A, hxp₀B⟩]
    -- Show LHS equals the exact same product via `scaled_arc_of_joint`
    obtain ⟨a1, hi1, hA_cen⟩ := scaled_arc_of_joint hA hq0 hc0 hcop0 hp₀A
    obtain ⟨a2, hj2, hB_cen⟩ := scaled_arc_of_joint hB hq0 hc0 hcop0 hp₀B
    let u := arcCoordinate p₀ x
    have hx_lift : x = ((u : ℝ) : AddCircle (1 : ℝ)) + (arcCenter p₀ : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_add]; exact (lift_arcCoordinate p₀ x).symm
    have hAu_lt : |(A : ℝ) * (u + y)| < 1 / 2 := by
      have h1 : |(A : ℝ) * (u + y)| ≤ wA (p₀.1 / Nat.gcd p₀.1 A) := by
        rw [abs_mul, abs_of_pos hA']; exact (le_div_iff₀' hA').mp hxp₀A
      have hq1_ge1 : (1 : ℝ) ≤ ((p₀.1 / Nat.gcd p₀.1 A : ℕ) : ℝ) := by
        exact_mod_cast (mem_majorArcIndices.mp hi1).1
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by
        have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
        linarith
      have h2 : wA (p₀.1 / Nat.gcd p₀.1 A) < 1 / 2 := by
        dsimp only [wA]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul hB1 hq1_ge1 zero_le_one (by positivity)]
      exact h1.trans_lt h2
    have hBu_lt : |(B : ℝ) * u| < 1 / 2 := by
      have h1 : |(B : ℝ) * u| ≤ wB (p₀.1 / Nat.gcd p₀.1 B) := by
        rw [abs_mul, abs_of_pos hB']; exact (le_div_iff₀' hB').mp hxp₀B
      have hq2_ge1 : (1 : ℝ) ≤ ((p₀.1 / Nat.gcd p₀.1 B : ℕ) : ℝ) := by
        exact_mod_cast (mem_majorArcIndices.mp hj2).1
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by
        have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
        linarith
      have h2 : wB (p₀.1 / Nat.gcd p₀.1 B) < 1 / 2 := by
        dsimp only [wB]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul hA1 hq2_ge1 zero_le_one (by positivity)]
      exact h1.trans_lt h2
    have hcoordA : arcCoordinate (p₀.1 / Nat.gcd p₀.1 A, a1) (A • (x + (y : AddCircle (1 : ℝ)))) = (A : ℝ) * (u + y) := by
      have hptA : A • (x + (y : AddCircle (1 : ℝ))) =
          (((A : ℝ) * (u + y) : ℝ) : AddCircle (1 : ℝ)) + (arcCenter (p₀.1 / Nat.gcd p₀.1 A, a1) : AddCircle (1 : ℝ)) := by
        rw [hx_lift, add_right_comm, smul_add, hA_cen, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [hptA]; exact hcoord_eq _ _ hAu_lt
    have hcoordB : arcCoordinate (p₀.1 / Nat.gcd p₀.1 B, a2) (B • x) = (B : ℝ) * u := by
      have hptB : B • x = (((B : ℝ) * u : ℝ) : AddCircle (1 : ℝ)) + (arcCenter (p₀.1 / Nat.gcd p₀.1 B, a2) : AddCircle (1 : ℝ)) := by
        rw [hx_lift, smul_add, hB_cen, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [hptB]; exact hcoord_eq _ _ hBu_lt
    have hA_val : arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) =
        majorProfile (N / (A : ℝ)) (p₀.1 / Nat.gcd p₀.1 A) ((A : ℝ) * (u + y)) := by
      unfold arcCore
      rw [Finset.sum_eq_single (p₀.1 / Nat.gcd p₀.1 A, a1)]
      · unfold arcTermCore; rw [hcoordA, ite_eq_left]
        rw [abs_mul, abs_of_pos hA']; exact (le_div_iff₀' hA').mp hxp₀A
      · intro i hi hne; unfold arcTermCore; rw [ite_eq_right]; intro hxi
        have h1 := (mem_majorArcIndices.mp hi).1
        have h2 := (mem_majorArcIndices.mp hi1).1
        have hxi' : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| ≤ arcWidth (N / (A : ℝ)) (Q_A : ℝ) i.1 :=
          hxi.trans (hwA_le i.1 h1)
        have hxi1' : |arcCoordinate (p₀.1 / Nat.gcd p₀.1 A, a1) (A • (x + (y : AddCircle (1 : ℝ))))| ≤
            arcWidth (N / (A : ℝ)) (Q_A : ℝ) (p₀.1 / Nat.gcd p₀.1 A) := by
          rw [hcoordA]
          exact (by rw [abs_mul, abs_of_pos hA']; exact (le_div_iff₀' hA').mp hxp₀A : |(A : ℝ) * (u + y)| ≤ wA _).trans
            (hwA_le _ h2)
        exact hne (disjoint_arc_unique_local hNA h3QA (hsubA hi) (hsubA hi1) _ hxi' hxi1')
      · intro h; exact absurd hi1 h
    have hB_val : arcCore (N / (B : ℝ)) Q0 wB (B • x) =
        majorProfile (N / (B : ℝ)) (p₀.1 / Nat.gcd p₀.1 B) ((B : ℝ) * u) := by
      unfold arcCore
      rw [Finset.sum_eq_single (p₀.1 / Nat.gcd p₀.1 B, a2)]
      · unfold arcTermCore; rw [hcoordB, ite_eq_left]
        rw [abs_mul, abs_of_pos hB']; exact (le_div_iff₀' hB').mp hxp₀B
      · intro j hj hne; unfold arcTermCore; rw [ite_eq_right]; intro hxj
        have h1 := (mem_majorArcIndices.mp hj).1
        have h2 := (mem_majorArcIndices.mp hj2).1
        have hxj' : |arcCoordinate j (B • x)| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) j.1 :=
          hxj.trans (hwB_le j.1 h1)
        have hxj2' : |arcCoordinate (p₀.1 / Nat.gcd p₀.1 B, a2) (B • x)| ≤
            arcWidth (N / (B : ℝ)) (Q_B : ℝ) (p₀.1 / Nat.gcd p₀.1 B) := by
          rw [hcoordB]; exact (by rw [abs_mul, abs_of_pos hB']; exact (le_div_iff₀' hB').mp hxp₀B : |(B : ℝ) * u| ≤ wB _).trans (hwB_le _ h2)
        exact hne (disjoint_arc_unique_local hNB h3QB (hsubB hj) (hsubB hj2) _ hxj' hxj2')
      · intro h; exact absurd hj2 h
    rw [hA_val, hB_val]
  · -- Neither side is active: RHS = 0, and LHS ≠ 0 would give an active `p ∈ jointArcIndicesAB` via `unique_arc_shifted_AB`!
    push Not at hex
    have hrhs0 : ∑ p ∈ jointArcIndicesAB A B Q0,
        (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
            |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
         then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
              majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
         else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [ite_eq_right]; intro h; exact (not_le_of_gt (hex p hp h.1)) h.2
    rw [hrhs0]
    by_contra hlhs
    have hA_ne : arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) ≠ 0 := left_ne_zero_of_mul hlhs
    have hB_ne : arcCore (N / (B : ℝ)) Q0 wB (B • x) ≠ 0 := right_ne_zero_of_mul hlhs
    obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA_ne
    obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB_ne
    have hsi : |arcCoordinate i (A • (x + (y : AddCircle (1 : ℝ))))| ≤ wA i.1 := by
      by_contra h; exact hi_ne (by unfold arcTermCore; rw [ite_eq_right h])
    have htj : |arcCoordinate j (B • x)| ≤ wB j.1 := by
      by_contra h; exact hj_ne (by unfold arcTermCore; rw [ite_eq_right h])
    have htj_w : |arcCoordinate j (B • x)| ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) j.1 :=
      htj.trans (hwB_le j.1 (mem_majorArcIndices.mp hj).1)
    obtain ⟨q, c, hq_pos, hc_lt, hc_cop, hq1_eq, hq2_eq, _, _, hst_eq, hx_eq⟩ :=
      unique_arc_shifted_AB hA hB hN hQ0 hQ0A hQ0B h3A h3B h4A hy hi (hsubB hj) x hsi htj_w
    have hq1_le : q / Nat.gcd q A ≤ Q0 := hq1_eq ▸ (mem_majorArcIndices.mp hi).2.1
    have hq2_le : q / Nat.gcd q B ≤ Q0 := hq2_eq ▸ (mem_majorArcIndices.mp hj).2.1
    have hq_le_AQ0 : q ≤ A * Q0 := by
      have h1 : q = Nat.gcd q A * (q / Nat.gcd q A) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q A)).symm
      rw [h1]; exact Nat.mul_le_mul (Nat.le_of_dvd hA (Nat.gcd_dvd_right q A)) hq1_le
    have hpmem : (q, c) ∈ jointArcIndicesAB A B Q0 :=
      Finset.mem_filter.mpr ⟨mem_majorArcIndices.mpr ⟨hq_pos, hq_le_AQ0, hc_lt, hc_cop⟩, hq1_le, hq2_le⟩
    have htB_lt : |arcCoordinate j (B • x) / (B : ℝ)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hB']
      have h1 : |arcCoordinate j (B • x)| / (B : ℝ) ≤ wB j.1 / (B : ℝ) := div_le_div_of_nonneg_right htj hB'.le
      have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj).1
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by
        have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
        linarith
      have h2 : wB j.1 / (B : ℝ) < 1 / 2 := by
        dsimp only [wB]; rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h1' : (1 : ℝ) ≤ (A : ℝ) * (j.1 : ℝ) := by nlinarith only [hA1, hj1]
        have h2' : (1 : ℝ) ≤ (Qmax : ℝ) * (B : ℝ) := by nlinarith only [hQ1, hB1]
        nlinarith only [h1', h2']
      exact h1.trans_lt h2
    have hcoord_qc : arcCoordinate (q, c) x = arcCoordinate j (B • x) / (B : ℝ) := by
      nth_rw 1 [hx_eq]; rw [QuotientAddGroup.mk_add]; exact hcoord_eq (q, c) _ htB_lt
    have hcond1 : |arcCoordinate (q, c) x + y| ≤ wA (q / Nat.gcd q A) / (A : ℝ) := by
      rw [hcoord_qc, ← hst_eq, ← hq1_eq, abs_div, abs_of_pos hA']
      exact div_le_div_of_nonneg_right hsi hA'.le
    have hcond2 : |arcCoordinate (q, c) x| ≤ wB (q / Nat.gcd q B) / (B : ℝ) := by
      rw [hcoord_qc, ← hq2_eq, abs_div, abs_of_pos hB']
      exact div_le_div_of_nonneg_right htj hB'.le
    exact (not_le_of_gt (hex (q, c) hpmem hcond1)) hcond2

lemma integral_arcCore_shifted_AB_fourier {N y : ℝ} {A B Q0 Q_A Q_B n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B) (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n)
    (hN : 3000 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))) :
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    ∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle =
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
        ∑ s ∈ (primesThrough Q0).powerset,
          if modulusOf s / Nat.gcd (modulusOf s) A ≤ Q0 ∧ modulusOf s / Nat.gcd (modulusOf s) B ≤ Q0
          then (localProduct (A * B * n) s : ℂ) *
            shiftedArcIntegral2 N
              (wA (modulusOf s / Nat.gcd (modulusOf s) A) / (A : ℝ))
              (wB (modulusOf s / Nat.gcd (modulusOf s) B) / (B : ℝ)) n y
          else 0 := by
  intro Qmax wA wB
  have hN0 : 0 < N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNA : 0 < N / (A : ℝ) := div_pos hN0 hA'
  have hNB : 0 < N / (B : ℝ) := div_pos hN0 hB'
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith
  have hpt : ∀ x : AddCircle (1 : ℝ),
      arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
        arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x =
      ∑ p ∈ jointArcIndicesAB A B Q0,
        (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
            |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
         then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
              majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
         else 0) * fourier (-(n : ℤ)) x := fun x => by
    rw [arcCore_shifted_AB_mul_eq_sum hA hB hN0 hQ0 hQ0A hQ0B h3A h3B h4A hNA_w hNB_w hy x, Finset.sum_mul]
  simp_rw [hpt]
  have hint : ∀ p ∈ jointArcIndicesAB A B Q0, Integrable (fun x : AddCircle (1 : ℝ) =>
      (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
          |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
       then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
            majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
       else 0) * fourier (-(n : ℤ)) x) haarAddCircle := by
    intro p hp
    have hq_pos : 0 < p.1 := (mem_majorArcIndices.mp (Finset.mem_filter.mp hp).1).1
    have hq1_pos : 0 < p.1 / Nat.gcd p.1 A :=
      Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ hA)
    have hq2_pos : 0 < p.1 / Nat.gcd p.1 B :=
      Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ hB)
    have hmeas : Measurable (fun x : AddCircle (1 : ℝ) =>
        (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
            |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
         then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
              majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
         else 0) * fourier (-(n : ℤ)) x) := by
      have hm_c := measurable_arcCoordinate p
      refine (Measurable.ite ((measurableSet_le (hm_c.add measurable_const).abs measurable_const).inter
        (measurableSet_le hm_c.abs measurable_const))
        (((majorProfile_continuous hNA _).measurable.comp (measurable_const.mul (hm_c.add measurable_const))).mul
         ((majorProfile_continuous hNB _).measurable.comp (measurable_const.mul hm_c)))
        measurable_const).mul (fourier (-(n : ℤ))).continuous.measurable
    refine (integrable_const ((N / (A : ℝ)) * (N / (B : ℝ)))).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
    split_ifs
    · rw [norm_mul]
      have h1 : ‖majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y))‖ ≤ N / (A : ℝ) :=
        norm_majorProfile_le_N hNA hq1_pos _
      have h2 : ‖majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)‖ ≤ N / (B : ℝ) :=
        norm_majorProfile_le_N hNB hq2_pos _
      exact mul_le_mul h1 h2 (norm_nonneg _) hNA.le
    · rw [norm_zero]; positivity
  rw [MeasureTheory.integral_finsetSum _ hint]
  -- Evaluate each term `p = (q, c)`
  have hterm : ∀ p ∈ jointArcIndicesAB A B Q0,
      ∫ x, (if |arcCoordinate p x + y| ≤ wA (p.1 / Nat.gcd p.1 A) / (A : ℝ) ∧
               |arcCoordinate p x| ≤ wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
            then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
                 majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
            else 0) * fourier (-(n : ℤ)) x ∂haarAddCircle =
        ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
          (arithAmpLocal (p.1 / Nat.gcd p.1 A) * arithAmpLocal (p.1 / Nat.gcd p.1 B) *
            rationalPhase n p.1 p.2) *
          shiftedArcIntegral2 N
            (wA (p.1 / Nat.gcd p.1 A) / (A : ℝ)) (wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)) n y := by
    intro p hp
    have hq_pos : 0 < p.1 := (mem_majorArcIndices.mp (Finset.mem_filter.mp hp).1).1
    have hq2_pos : 0 < p.1 / Nat.gcd p.1 B :=
      Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ hB)
    let h1 := wA (p.1 / Nat.gcd p.1 A) / (A : ℝ)
    let h2 := wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)
    have hh2_nn : 0 ≤ h2 := by dsimp [h2, wB]; positivity
    have hh2_lt : h2 < 1 / 2 := by
      dsimp only [h2, wB]; rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hq2_1 : (1 : ℝ) ≤ ((p.1 / Nat.gcd p.1 B : ℕ) : ℝ) := by exact_mod_cast hq2_pos
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by
        have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
        have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
        linarith
      have h1' : (1 : ℝ) ≤ (A : ℝ) * ((p.1 / Nat.gcd p.1 B : ℕ) : ℝ) := by nlinarith only [hA1, hq2_1]
      have h2' : (1 : ℝ) ≤ (Qmax : ℝ) * (B : ℝ) := by nlinarith only [hQ1, hB1]
      nlinarith only [h1', h2']
    have hshift := (MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
      (fun x => (if |arcCoordinate p x + y| ≤ h1 ∧ |arcCoordinate p x| ≤ h2
        then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
             majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
        else 0) * fourier (-(n : ℤ)) x) (arcCenter p : AddCircle (1 : ℝ))).symm
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    change ∫ x, (if |arcCoordinate p x + y| ≤ h1 ∧ |arcCoordinate p x| ≤ h2
        then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A) ((A : ℝ) * (arcCoordinate p x + y)) *
             majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B) ((B : ℝ) * arcCoordinate p x)
        else 0) * fourier (-(n : ℤ)) x ∂haarAddCircle = _
    rw [hshift, ← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
    let Cfac : ℂ := ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
      (arithAmpLocal (p.1 / Nat.gcd p.1 A) * arithAmpLocal (p.1 / Nat.gcd p.1 B) * rationalPhase n p.1 p.2)
    have hfun : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        (if |arcCoordinate p ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))) + y| ≤ h1 ∧
            |arcCoordinate p ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ)))| ≤ h2
         then majorProfile (N / (A : ℝ)) (p.1 / Nat.gcd p.1 A)
                ((A : ℝ) * (arcCoordinate p ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))) + y)) *
              majorProfile (N / (B : ℝ)) (p.1 / Nat.gcd p.1 B)
                ((B : ℝ) * arcCoordinate p ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))))
         else 0) * fourier (-(n : ℤ)) ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))) =
        (Set.Icc (-h2) h2).indicator (fun t : ℝ =>
          Cfac * ((if |t + y| ≤ h1 then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I) else 0) *
            (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))))) t := fun t ht => by
      have hcoord_t : arcCoordinate p ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))) = t := by
        unfold arcCoordinate; rw [add_sub_cancel_right]
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (by rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]))
      rw [hcoord_t]
      by_cases hth : |t| ≤ h2
      · rw [Set.indicator_of_mem (abs_le.mp hth)]
        have hf_add : fourier (-(n : ℤ)) ((t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ))) =
            rationalPhase n p.1 p.2 * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
          have hcoe : (t : AddCircle (1 : ℝ)) + (arcCenter p : AddCircle (1 : ℝ)) =
              ((t + arcCenter p : ℝ) : AddCircle (1 : ℝ)) := by push_cast; rfl
          rw [hcoe, fourier_coe_apply, rationalPhase, arcCenter, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hf_add]
        by_cases hty : |t + y| ≤ h1
        · rw [ite_eq_left ⟨hty, hth⟩, ite_eq_left hty,
            majorProfile_scaled_eq hA (t + y), majorProfile_scaled_eq hB t]
          dsimp only [Cfac]
          simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
          ring
        · rw [ite_eq_right (fun h => hty h.1), ite_eq_right hty]; ring
      · rw [Set.indicator_of_notMem (fun hm => hth (abs_le.mpr hm)), ite_eq_right (fun h => hth h.2), zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Set.Icc (-h2) h2 = Set.Icc (-h2) h2 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨_, h⟩ => h, fun ⟨h1', h2'⟩ => ⟨⟨by linarith, by linarith⟩, ⟨h1', h2'⟩⟩⟩
    rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith : -h2 ≤ h2),
      intervalIntegral.integral_const_mul]
    rfl
  rw [Finset.sum_congr rfl hterm]
  -- Group by `q = p.1` and rewrite via `sum_moduli_by_support_AB`
  have hgrp : ∑ p ∈ jointArcIndicesAB A B Q0,
        ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
          (arithAmpLocal (p.1 / Nat.gcd p.1 A) * arithAmpLocal (p.1 / Nat.gcd p.1 B) *
            rationalPhase n p.1 p.2) *
          shiftedArcIntegral2 N (wA (p.1 / Nat.gcd p.1 A) / (A : ℝ)) (wB (p.1 / Nat.gcd p.1 B) / (B : ℝ)) n y =
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
        ∑ q ∈ (Finset.Icc 1 (A * Q0)).filter (fun q => q / Nat.gcd q A ≤ Q0 ∧ q / Nat.gcd q B ≤ Q0),
          ramMassAB A B n q *
            shiftedArcIntegral2 N (wA (q / Nat.gcd q A) / (A : ℝ)) (wB (q / Nat.gcd q B) / (B : ℝ)) n y := by
    unfold jointArcIndicesAB
    rw [Finset.sum_filter, sum_arcIndices (A * Q0), Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    split_ifs with hqcond
    · unfold ramMassAB
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · simp
  rw [hgrp, sum_moduli_by_support_AB hA hAB hAn hBn]

/-! ### Part 4: Master main-term error bound `majorArcCore_shifted_AB_main_term_error` -/

private lemma intervalIntegrable_finset_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y => ∑ i ∈ s, f i y) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ y in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in a..b, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self ..)
    have hft : ∀ j ∈ t, IntervalIntegrable (f j) volume a b := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi (intervalIntegrable_finset_sum_local t f hft), ih hft]

private lemma finset_prod_rpow_local {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self ..))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma shifted_tail_term_le {N σ a b η1 h1 h2 : ℝ} {n : ℕ}
    (hN0 : 0 < N) (hσ : 0 < σ) (hab : a ≤ b) (hη1_pos : 0 < η1) (hση : 1 ≤ σ * η1) (hh2_nn : 0 ≤ h2) :
    ‖(∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) -
      (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y)‖ ≤
      4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by
  have hf_int : Integrable (fun y : ℝ => smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) := by
    refine ((smoothBoxHat_integrable hσ hab).norm.const_mul (Real.pi * N)).mono'
      (smoothBoxHat_continuous.aestronglyMeasurable.mul (shiftedArcIntegral2_aestronglyMeasurable hh2_nn))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm (Real.pi * N)]
    exact mul_le_mul_of_nonneg_left (norm_shiftedArcIntegral2_le hN0 hh2_nn y) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le (by linarith : -η1 ≤ η1)]
  have hcomp := integral_add_compl (s := Set.Ioc (-η1) η1) measurableSet_Ioc hf_int
  have heq : (∫ y in Set.Ioc (-η1) η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) -
      (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) =
      -(∫ y in (Set.Ioc (-η1) η1)ᶜ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) := by
    linear_combination hcomp
  rw [heq, norm_neg]
  have hset_ae : (Set.Ioc (-η1) η1)ᶜ =ᵐ[volume] {y : ℝ | η1 < |y|} := by
    rw [compl_Ioc]
    have h2' : {y : ℝ | η1 < |y|} = Set.Iio (-η1) ∪ Set.Ioi η1 := by ext y; simp [lt_abs, lt_neg]; tauto
    rw [h2']; exact Iio_ae_eq_Iic.symm.union .rfl
  calc ‖∫ y in (Set.Ioc (-η1) η1)ᶜ, _‖
      ≤ ∫ y in (Set.Ioc (-η1) η1)ᶜ, ‖_‖ := norm_integral_le_integral_norm _
    _ = ∫ y in {y : ℝ | η1 < |y|}, ‖_‖ := setIntegral_congr_set hset_ae
    _ ≤ ∫ y in {y : ℝ | η1 < |y|}, (Real.pi * N) * ‖smoothBoxHat σ a b y‖ := by
        refine setIntegral_mono_on hf_int.norm.integrableOn
          ((smoothBoxHat_integrable hσ hab).norm.const_mul _).integrableOn
          (measurableSet_lt measurable_const measurable_id.abs) fun y _ => ?_
        rw [norm_mul, mul_comm (Real.pi * N)]
        exact mul_le_mul_of_nonneg_left (norm_shiftedArcIntegral2_le hN0 hh2_nn y) (norm_nonneg _)
    _ = (Real.pi * N) * ∫ y in {y : ℝ | η1 < |y|}, ‖smoothBoxHat σ a b y‖ := integral_const_mul _ _
    _ ≤ (Real.pi * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (smoothBoxHat_tail_integral hσ hη1_pos hση hab) (by positivity)
    _ ≤ 4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by
        have : 0 ≤ Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by positivity
        linarith

private lemma shifted_arch_term_le {N σ a b : ℝ} {A B Q0 Qmax q n : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN3 : 3 ≤ N) (hσ : 0 < σ) (hab : a ≤ b) (hba : b - a ≤ 3 * N)
    (hQ0 : 1 ≤ Q0) (hQmax : 1 ≤ Qmax)
    (hABQ0Q : 16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * (Qmax : ℝ) ≤ N)
    (hq_pos : 0 < q) (hq1_le : q / Nat.gcd q A ≤ Q0) (hq2_le : q / Nat.gcd q B ≤ Q0) :
    let h1 := 1 / (16 * (B : ℝ) * ((q / Nat.gcd q A : ℕ) : ℝ) * (Qmax : ℝ)) / (A : ℝ)
    let h2 := 1 / (16 * (A : ℝ) * ((q / Nat.gcd q B : ℕ) : ℝ) * (Qmax : ℝ)) / (B : ℝ)
    ‖(∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N h1 h2 n y) -
      Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ)‖ ≤
      1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
        (q : ℝ) ^ (3 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 := by
  intro h1 h2
  have hN0 : 0 < N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast hQmax
  have hq1_pos : 0 < q / Nat.gcd q A :=
    Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ hA)
  have hq2_pos : 0 < q / Nat.gcd q B :=
    Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ hB)
  have hh1_pos : 0 < h1 := by dsimp [h1]; positivity
  have hh2_pos : 0 < h2 := by dsimp [h2]; positivity
  have hq1_r_ne : ((q / Nat.gcd q A : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
  have hq2_r_ne : ((q / Nat.gcd q B : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
  have hinv1_eq : h1⁻¹ = 16 * (A : ℝ) * (B : ℝ) * ((q / Nat.gcd q A : ℕ) : ℝ) * (Qmax : ℝ) := by
    dsimp only [h1]; field_simp [hA'.ne', hB'.ne', hQmax_pos.ne', hq1_r_ne]
  have hinv2_eq : h2⁻¹ = 16 * (A : ℝ) * (B : ℝ) * ((q / Nat.gcd q B : ℕ) : ℝ) * (Qmax : ℝ) := by
    dsimp only [h2]; field_simp [hA'.ne', hB'.ne', hQmax_pos.ne', hq2_r_ne]
  have h1A : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have h1B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have h1Q : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQmax
  have h1AB : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by nlinarith only [h1A, h1B]
  have hinv1_lo : 1 ≤ h1⁻¹ := by
    rw [hinv1_eq]
    have h3 : (1 : ℝ) ≤ ((q / Nat.gcd q A : ℕ) : ℝ) := by exact_mod_cast hq1_pos
    have h34 : (1 : ℝ) ≤ ((q / Nat.gcd q A : ℕ) : ℝ) * (Qmax : ℝ) := by nlinarith only [h3, h1Q]
    nlinarith only [h1AB, h34]
  have hinv2_lo : 1 ≤ h2⁻¹ := by
    rw [hinv2_eq]
    have h3 : (1 : ℝ) ≤ ((q / Nat.gcd q B : ℕ) : ℝ) := by exact_mod_cast hq2_pos
    have h34 : (1 : ℝ) ≤ ((q / Nat.gcd q B : ℕ) : ℝ) * (Qmax : ℝ) := by nlinarith only [h3, h1Q]
    nlinarith only [h1AB, h34]
  have hinv1_hi : h1⁻¹ ≤ N := by
    rw [hinv1_eq]
    have hq1_le' : ((q / Nat.gcd q A : ℕ) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hq1_le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq1_le' (by positivity : 0 ≤ 16 * (A : ℝ) * (B : ℝ))) hQmax_pos.le
    linarith only [hmul, hABQ0Q]
  have hinv2_hi : h2⁻¹ ≤ N := by
    rw [hinv2_eq]
    have hq2_le' : ((q / Nat.gcd q B : ℕ) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hq2_le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq2_le' (by positivity : 0 ≤ 16 * (A : ℝ) * (B : ℝ))) hQmax_pos.le
    linarith only [hmul, hABQ0Q]
  have hNh1 : 1 + 2 * Real.pi * N * h1 ≤ (3 * N) ^ 2 := by
    have hh1_le1 : h1 ≤ 1 := by rw [← inv_inv h1]; exact inv_le_one_of_one_le₀ hinv1_lo
    have hpi := Real.pi_lt_four
    have hm := mul_le_mul_of_nonneg_left hh1_le1 (by positivity : 0 ≤ 2 * Real.pi * N)
    nlinarith only [hN3, hpi, hm]
  have hNh2 : 1 + 2 * Real.pi * N * h2 ≤ (3 * N) ^ 2 := by
    have hh2_le1 : h2 ≤ 1 := by rw [← inv_inv h2]; exact inv_le_one_of_one_le₀ hinv2_lo
    have hpi := Real.pi_lt_four
    have hm := mul_le_mul_of_nonneg_left hh2_le1 (by positivity : 0 ≤ 2 * Real.pi * N)
    nlinarith only [hN3, hpi, hm]
  rw [integral_smoothBoxHat_shiftedArcIntegral2 hN0 hσ hab hh1_pos.le hh2_pos.le]
  have hbd := norm_integral_smoothBox_archOne_prod_sub_asym (n := n) hN3 hσ hab hba
    hh1_pos hh2_pos hinv1_lo hinv1_hi hNh1 hinv2_lo hinv2_hi hNh2
  have hpow_le : ∀ r : ℕ, r ≤ Q0 → r ≤ q → (r : ℝ) ≤ (Q0 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := fun r hr1 hr2 => by
    have h1' : (r : ℝ) = (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add' (Nat.cast_nonneg r) (by norm_num)]; norm_num
    rw [h1']
    exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hr1) (by norm_num))
      (Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hr2) (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg r) _) (Real.rpow_nonneg hQ0_pos.le _)
  have hmax_le : max h1⁻¹ h2⁻¹ ≤
      16 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
    refine max_le ?_ ?_
    · rw [hinv1_eq]
      have h1' := hpow_le (q / Nat.gcd q A) hq1_le (Nat.div_le_self q _)
      have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 16 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ))
      linarith only [h2']
    · rw [hinv2_eq]
      have h1' := hpow_le (q / Nat.gcd q B) hq2_le (Nat.div_le_self q _)
      have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 16 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ))
      linarith only [h2']
  have hmul_max := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by norm_num : (0 : ℝ) ≤ 64))
    (sq_nonneg (Real.log (3 * N)))
  exact hbd.trans (by linarith only [hmul_max])

theorem majorArcCore_shifted_AB_main_term_error :
    ∃ C_main : ℝ, 0 < C_main ∧
      ∀ {N σ a b : ℝ} {A B Q0 Q_A Q_B n : ℕ},
        0 < A → 0 < B → Nat.Coprime A B → Nat.Coprime A n → Nat.Coprime B n →
        Even (A * B * n) →
        3000 ≤ N → 0 < σ → a ≤ b → b - a ≤ 3 * N →
        16 ≤ Q0 → Q0 ≤ Q_A → Q0 ≤ Q_B →
        3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N → 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N →
        4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ) →
        N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ) →
        N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ) →
        16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ) ≤ N →
        N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N → A * B * n ≤ Q0 ^ 6 →
        1 ≤ σ * (1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))) →
        let Qmax := max Q_A Q_B
        let η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
        let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
        let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
        ‖(∫ y in -η1..η1, smoothBoxHat σ a b y *
            (∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
              arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)) -
          ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * Complex.exp (-(n : ℝ) / N) *
            ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) *
            (singularSeriesS (A * B * n) : ℂ)‖ ≤
          C_main * (
            (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
              Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
            (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
              (Real.log (3 * N)) ^ 2 +
            (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) /
              (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ := weighted_euler_bound_three_quarters (ε := 1 / 64) (by norm_num)
  obtain ⟨Cu, hCu, hCu_bd⟩ := euler_tail_even_error_pow6 (ε := 1 / 64) (by norm_num)
  refine ⟨1024 * Ce + 4 * Real.pi * Ce + 3 * Ce + 3 * Cu + 1, by positivity, ?_⟩
  intro N σ a b A B Q0 Q_A Q_B n hA hB hAB hAn hBn heven hN hσ hab hba hQ0 hQ0A hQ0B
    h3A h3B h4A hNA_w hNB_w hABQ0Q hn_lo hn_hi hABnQ06 hση
  dsimp only
  set Qmax := max Q_A Q_B
  set η1 : ℝ := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  have hN0 : 0 < N := by linarith
  have hN3 : 3 ≤ N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAB_pos : 0 < (A : ℝ) * (B : ℝ) := mul_pos hA' hB'
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q_B)
    have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith
  have hη1_pos : 0 < η1 := by positivity
  have hn_pos : 0 < n := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (n : ℝ))
  have hABn_pos : 0 < A * B * n := Nat.mul_pos (Nat.mul_pos hA hB) hn_pos
  let condS : Finset ℕ → Prop := fun s =>
    modulusOf s / Nat.gcd (modulusOf s) A ≤ Q0 ∧ modulusOf s / Nat.gcd (modulusOf s) B ≤ Q0
  let h1f : ℕ → ℝ := fun q => wA (q / Nat.gcd q A) / (A : ℝ)
  let h2f : ℕ → ℝ := fun q => wB (q / Nat.gcd q B) / (B : ℝ)
  let M0 : ℂ := Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ)
  -- Step 1: Rewrite LHS integral over `[-η1, η1]` as sum over `s ∈ (primesThrough Q0).powerset`
  have hrew_in : ∫ y in -η1..η1, smoothBoxHat σ a b y *
        (∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle) =
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
        ∑ s ∈ (primesThrough Q0).powerset,
          if condS s then (localProduct (A * B * n) s : ℂ) *
            ∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y
          else 0 := by
    have hcongr : ∫ y in -η1..η1, smoothBoxHat σ a b y *
          (∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle) =
        ∫ y in -η1..η1, ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
          ∑ s ∈ (primesThrough Q0).powerset,
            if condS s then (localProduct (A * B * n) s : ℂ) *
              (smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y)
            else 0 := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith : -η1 ≤ η1)] at hy
      have hy_abs : |y| ≤ η1 := abs_le.mpr hy
      rw [integral_arcCore_shifted_AB_fourier hA hB hAB hAn hBn hN (by omega) hQ0A hQ0B
        h3A h3B h4A hNA_w hNB_w hy_abs]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hint_s : ∀ s ∈ (primesThrough Q0).powerset,
        IntervalIntegrable (fun y : ℝ => if condS s then (localProduct (A * B * n) s : ℂ) *
          (smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) else 0)
          volume (-η1) η1 := fun s _ => by
      split_ifs with hcs
      · have hh2_nn : 0 ≤ h2f (modulusOf s) := by dsimp [h2f, wB]; positivity
        have hdom := ((smoothBoxHat_integrable hσ hab).norm.const_mul
          (|localProduct (A * B * n) s| * (Real.pi * N))).intervalIntegrable (a := -η1) (b := η1)
        refine hdom.mono_fun' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · exact (aestronglyMeasurable_const.mul
            (smoothBoxHat_continuous.aestronglyMeasurable.mul
              (shiftedArcIntegral2_aestronglyMeasurable hh2_nn))).restrict
        · dsimp only
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := norm_shiftedArcIntegral2_le (h1 := h1f (modulusOf s)) (n := n) hN0 hh2_nn y
          have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (smoothBoxHat σ a b y))
          have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (localProduct (A * B * n) s))
          calc |localProduct (A * B * n) s| * (‖smoothBoxHat σ a b y‖ * ‖shiftedArcIntegral2 N _ _ n y‖)
              ≤ |localProduct (A * B * n) s| * (‖smoothBoxHat σ a b y‖ * (Real.pi * N)) := h3
            _ = _ := by ring
      · exact intervalIntegrable_const
    rw [intervalIntegral_finset_sum_local _ _ hint_s]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [intervalIntegral.integral_const_mul]
    · simp
  -- Step 2: Weighted Euler sum bound `∑_{s ⊆ primesThrough Q0} |localProduct (A*B*n) s| * (modulusOf s)^(3/4) ≤ Ce * (A*B*n)^(1/64)`
  have hEuler_wt : ∑ s ∈ (primesThrough Q0).powerset,
        |localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) ≤
      Ce * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
    have hprod_eq : ∑ s ∈ (primesThrough Q0).powerset,
          |localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) =
        ∏ p ∈ primesThrough Q0, (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm (A * B * n) p|) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold localProduct modulusOf
      rw [Finset.abs_prod, Nat.cast_prod, finset_prod_rpow_local _ _ _ (fun p _ => Nat.cast_nonneg p),
        Finset.prod_mul_distrib, mul_comm]
    rw [hprod_eq]
    exact hCe_bd (A * B * n) Q0 hABn_pos
  have hEuler_abs : ∑ s ∈ (primesThrough Q0).powerset, |localProduct (A * B * n) s| ≤
      Ce * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
    refine (Finset.sum_le_sum fun s hs => ?_).trans hEuler_wt
    have hm1 : (1 : ℝ) ≤ (modulusOf s : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos
    have hpow1 : (1 : ℝ) ≤ ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    exact le_mul_of_one_le_right (abs_nonneg _) hpow1
  -- Step 3: Per-term tail + archimedean errors for `s` with `condS s`
  have hQmax_ge1 : 1 ≤ Qmax := le_trans (by omega : 1 ≤ Q_B) (le_max_right Q_A Q_B)
  have hterm_tail : ∀ s ∈ (primesThrough Q0).powerset, condS s →
      ‖(∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) -
        (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y)‖ ≤
        4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := fun s _ _ =>
    shifted_tail_term_le hN0 hσ hab hη1_pos hση (by dsimp [h2f, wB]; positivity)
  have hterm_arch : ∀ s ∈ (primesThrough Q0).powerset, condS s →
      ‖(∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) - M0‖ ≤
        1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
          ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 := fun s hs hcs =>
    shifted_arch_term_le hA hB hN3 hσ hab hba (by omega) hQmax_ge1 hABQ0Q
      (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.pos) hcs.1 hcs.2
  -- Step 4: Combine all four error contributions
  have hM0_bd : ‖M0‖ ≤ 3 * N := by
    dsimp only [M0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-(n : ℝ) / N)‖ ≤ 1 := by
      have hre : (-(n : ℝ) / N : ℂ).re = -(n : ℝ) / N := by simp
      rw [Complex.norm_exp, hre]; exact Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hint_nn : 0 ≤ ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v :=
      intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun v _ => smoothBox_nonneg hσ hab v
    have hint_le : ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v ≤ (n : ℝ) := by
      calc ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v
          ≤ ∫ _v in (0 : ℝ)..(n : ℝ), (1 : ℝ) := intervalIntegral.integral_mono_on (Nat.cast_nonneg n)
            ((smoothBox_continuous hσ).intervalIntegrable _ _) intervalIntegrable_const
            fun v _ => smoothBox_le_one hσ hab v
        _ = (n : ℝ) := by simp
    rw [abs_of_nonneg hint_nn]
    calc ‖Complex.exp (-(n : ℝ) / N)‖ * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v)
        ≤ 1 * (2 * N) := mul_le_mul hexp (hint_le.trans hn_hi) hint_nn zero_le_one
      _ ≤ 3 * N := by linarith
  have htrunc_err : ‖(∑ s ∈ (primesThrough Q0).powerset, if condS s then (localProduct (A * B * n) s : ℂ) else 0) -
      ((∏ p ∈ primesThrough Q0, (1 + localTerm (A * B * n) p) : ℝ) : ℂ)‖ ≤
      Ce * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
    have hprod_sum : ((∏ p ∈ primesThrough Q0, (1 + localTerm (A * B * n) p) : ℝ) : ℂ) =
        ∑ s ∈ (primesThrough Q0).powerset, (localProduct (A * B * n) s : ℂ) := by
      rw [Finset.prod_one_add, Complex.ofReal_sum]; rfl
    rw [hprod_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ s ∈ (primesThrough Q0).powerset, ((if condS s then (localProduct (A * B * n) s : ℂ) else 0) -
            (localProduct (A * B * n) s : ℂ))‖
        ≤ ∑ s ∈ (primesThrough Q0).powerset, ‖(if condS s then (localProduct (A * B * n) s : ℂ) else 0) -
            (localProduct (A * B * n) s : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ (primesThrough Q0).powerset,
            (|localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ)) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hcs : condS s
          · rw [ite_eq_left hcs, sub_self, norm_zero]; positivity
          · rw [ite_eq_right hcs, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            have hQ0_lt : (Q0 : ℝ) ≤ (modulusOf s : ℝ) := by
              have hnot : Q0 < modulusOf s / Nat.gcd (modulusOf s) A ∨ Q0 < modulusOf s / Nat.gcd (modulusOf s) B := by
                dsimp only [condS] at hcs; omega
              have hlt : Q0 < modulusOf s := by
                rcases hnot with h1 | h2
                · exact lt_of_lt_of_le h1 (Nat.div_le_self _ _)
                · exact lt_of_lt_of_le h2 (Nat.div_le_self _ _)
              exact_mod_cast hlt.le
            have h1 : (1 : ℝ) ≤ ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) :=
              (one_le_div (Real.rpow_pos_of_pos hQ0_pos _)).mpr
                (Real.rpow_le_rpow hQ0_pos.le hQ0_lt (by norm_num))
            calc |localProduct (A * B * n) s|
                ≤ |localProduct (A * B * n) s| * (((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) :=
                  le_mul_of_one_le_right (abs_nonneg _) h1
              _ = _ := by ring
      _ = (∑ s ∈ (primesThrough Q0).powerset, |localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ)) /
            (Q0 : ℝ) ^ (3 / 4 : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ Ce * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hEuler_wt (Real.rpow_nonneg hQ0_pos.le _)
  have heuler_err : ‖((∏ p ∈ primesThrough Q0, (1 + localTerm (A * B * n) p) : ℝ) : ℂ) -
        (singularSeriesS (A * B * n) : ℂ)‖ ≤
      Cu * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hCu_bd (A * B * n) Q0 hABn_pos heven hQ0 hABnQ06
    have hQ0_ge1 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q0)
    have hpow : (Q0 : ℝ) ^ (3 / 4 : ℝ) ≤ (Q0 : ℝ) := by
      calc (Q0 : ℝ) ^ (3 / 4 : ℝ) ≤ (Q0 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ0_ge1 (by norm_num)
        _ = (Q0 : ℝ) := Real.rpow_one _
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hQ0_pos _) hpow)
  -- Final triangle inequality!
  rw [hrew_in]
  let S_tr : ℂ := ∑ s ∈ (primesThrough Q0).powerset, if condS s then (localProduct (A * B * n) s : ℂ) else 0
  let S_eu : ℂ := ((∏ p ∈ primesThrough Q0, (1 + localTerm (A * B * n) p) : ℝ) : ℂ)
  let I_sum : ℂ := ∑ s ∈ (primesThrough Q0).powerset,
    if condS s then (localProduct (A * B * n) s : ℂ) *
      ∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y
    else 0
  have hsplit : ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * I_sum -
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * Complex.exp (-(n : ℝ) / N) *
        ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) * (singularSeriesS (A * B * n) : ℂ) =
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) *
        ((I_sum - S_tr * M0) + M0 * (S_tr - S_eu) + M0 * (S_eu - (singularSeriesS (A * B * n) : ℂ))) := by
    dsimp only [M0]; ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hAB_pos)]
  have hI_err : ‖I_sum - S_tr * M0‖ ≤
      4 * Real.pi * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      1024 * Ce * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
        ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 := by
    have hdiff_eq : I_sum - S_tr * M0 = ∑ s ∈ (primesThrough Q0).powerset,
        if condS s then (localProduct (A * B * n) s : ℂ) *
          ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) - M0)
        else 0 := by
      dsimp only [I_sum, S_tr]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hdiff_eq]
    calc ‖∑ s ∈ (primesThrough Q0).powerset, _‖
        ≤ ∑ s ∈ (primesThrough Q0).powerset, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ (primesThrough Q0).powerset,
            (|localProduct (A * B * n) s| * (4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))) +
             (|localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ)) *
               (1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          by_cases hcs : condS s
          · rw [ite_eq_left hcs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have htri : ‖(∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) - M0‖ ≤
                4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
                1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
                  ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ) * (Real.log (3 * N)) ^ 2 := by
              have h1 := hterm_tail s hs hcs
              have h2 := hterm_arch s hs hcs
              have h3 := norm_add_le
                ((∫ y in -η1..η1, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) -
                  (∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y))
                ((∫ y : ℝ, smoothBoxHat σ a b y * shiftedArcIntegral2 N (h1f (modulusOf s)) (h2f (modulusOf s)) n y) - M0)
              rw [sub_add_sub_cancel] at h3
              linarith
            have hm := mul_le_mul_of_nonneg_left htri (abs_nonneg (localProduct (A * B * n) s))
            linarith
          · rw [ite_eq_right hcs, norm_zero]; positivity
      _ = (∑ s ∈ (primesThrough Q0).powerset, |localProduct (A * B * n) s|) *
            (4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))) +
          (∑ s ∈ (primesThrough Q0).powerset, |localProduct (A * B * n) s| * ((modulusOf s : ℝ)) ^ (3 / 4 : ℝ)) *
            (1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_right hEuler_abs
            (by positivity : 0 ≤ 4 * Real.pi * N * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)))
          have h2 := mul_le_mul_of_nonneg_right hEuler_wt
            (by positivity : 0 ≤ 1024 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ 2)
          linarith
  have htri_all : ‖(I_sum - S_tr * M0) + M0 * (S_tr - S_eu) + M0 * (S_eu - (singularSeriesS (A * B * n) : ℂ))‖ ≤
      ‖I_sum - S_tr * M0‖ + ‖M0‖ * ‖S_tr - S_eu‖ + ‖M0‖ * ‖S_eu - (singularSeriesS (A * B * n) : ℂ)‖ := by
    have h1 := norm_add_le ((I_sum - S_tr * M0) + M0 * (S_tr - S_eu)) (M0 * (S_eu - (singularSeriesS (A * B * n) : ℂ)))
    have h2 := norm_add_le (I_sum - S_tr * M0) (M0 * (S_tr - S_eu))
    have hm1 : ‖M0 * (S_eu - (singularSeriesS (A * B * n) : ℂ))‖ =
        ‖M0‖ * ‖S_eu - (singularSeriesS (A * B * n) : ℂ)‖ := norm_mul _ _
    have hm2 : ‖M0 * (S_tr - S_eu)‖ = ‖M0‖ * ‖S_tr - S_eu‖ := norm_mul _ _
    linarith only [h1, h2, hm1, hm2]
  have h2_bd : ‖M0‖ * ‖S_tr - S_eu‖ ≤ 3 * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
    have h := mul_le_mul hM0_bd htrunc_err (norm_nonneg _) (by positivity)
    linarith [show 3 * N * (Ce * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) =
      3 * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) by ring]
  have h3_bd : ‖M0‖ * ‖S_eu - (singularSeriesS (A * B * n) : ℂ)‖ ≤
      3 * Cu * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
    have h := mul_le_mul hM0_bd heuler_err (norm_nonneg _) (by positivity)
    linarith [show 3 * N * (Cu * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) =
      3 * Cu * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) by ring]
  have hsum_all : ‖(I_sum - S_tr * M0) + M0 * (S_tr - S_eu) + M0 * (S_eu - (singularSeriesS (A * B * n) : ℂ))‖ ≤
      4 * Real.pi * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      1024 * Ce * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
        ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
      (3 * Ce + 3 * Cu) * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by
    have hcomb3 : 3 * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) +
        3 * Cu * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) =
        (3 * Ce + 3 * Cu) * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ) := by ring
    linarith only [htri_all, hI_err, h2_bd, h3_bd, hcomb3]
  have hmul_AB := mul_le_mul_of_nonneg_left hsum_all (one_div_nonneg.mpr hAB_pos.le)
  have hT1_nn : 0 ≤ (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
      Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by positivity
  have hT2_nn : 0 ≤ (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
      (Real.log (3 * N)) ^ 2 := by positivity
  have hT3_nn : 0 ≤ (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) /
      (Q0 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hrhs_eq : 1 / ((A : ℝ) * (B : ℝ)) *
      (4 * Real.pi * Ce * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
       1024 * Ce * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) *
         ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
       (3 * Ce + 3 * Cu) * N * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) =
      (4 * Real.pi * Ce) * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2))) +
      (1024 * Ce) * ((Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) *
        (Real.log (3 * N)) ^ 2) +
      (3 * Ce + 3 * Cu) * ((N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) /
        (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
    field_simp [hA'.ne', hB'.ne']
  rw [hrhs_eq] at hmul_AB
  refine hmul_AB.trans ?_
  have hc1 : 4 * Real.pi * Ce ≤ 1024 * Ce + 4 * Real.pi * Ce + 3 * Ce + 3 * Cu + 1 := by linarith only [hCe, hCu, Real.pi_pos]
  have hc2 : 1024 * Ce ≤ 1024 * Ce + 4 * Real.pi * Ce + 3 * Ce + 3 * Cu + 1 := by
    have : 0 ≤ 4 * Real.pi * Ce := by positivity
    linarith only [hCe, hCu, this]
  have hc3 : 3 * Ce + 3 * Cu ≤ 1024 * Ce + 4 * Real.pi * Ce + 3 * Ce + 3 * Cu + 1 := by
    have : 0 ≤ 4 * Real.pi * Ce := by positivity
    linarith only [hCe, hCu, this]
  have ha1 := mul_le_mul_of_nonneg_right hc1 hT1_nn
  have ha2 := mul_le_mul_of_nonneg_right hc2 hT2_nn
  have ha3 := mul_le_mul_of_nonneg_right hc3 hT3_nn
  linarith only [ha1, ha2, ha3]

end

end KcTwoCoeff
