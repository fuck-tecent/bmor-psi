import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Mellin

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Mellin

lemma measurable_W (B : ℝ) : Measurable (W B (1 / 2)) := by
  unfold W
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  have hg : Measurable (g B) := (continuous_g B).measurable
  have h1 : Measurable (fun x : ℝ => (x / (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ))) :=
    (measurable_id.div_const _).pow_const _
  have h2 : Measurable (fun x : ℝ => (g B (Real.log (x / (1 / 2 : ℝ)))) ^ 2) :=
    (hg.comp (Real.measurable_log.comp (measurable_id.div_const _))).pow_const 2
  exact (h1.mul h2).div_const _

lemma measurable_Pwin (B : ℝ) : Measurable (Function.uncurry (Pwin B)) := by
  have hW := measurable_W B
  exact (hW.comp (measurable_fst.mul measurable_snd)).mul
    (hW.comp (measurable_fst.mul (measurable_const.sub measurable_snd)))

lemma Mod_nonneg {B : ℝ} (hM : 0 < M B (1 / 2)) (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Mod B v := by
  unfold Mod
  exact mul_nonneg hv (setIntegral_nonneg measurableSet_Icc fun _ _ =>
    mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _))

lemma Mod_bounds {B C_W : ℝ} (hB : 1 ≤ B) (hCW : 0 < C_W) (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2) :
    IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * Mod B v) (Ioi (0 : ℝ)) ∧
    (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mod B v) ≤ 4 * C_W ^ 2 ∧
    IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v) (Ioi (0 : ℝ)) ∧
    (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v) ≤
      8 * C_W ^ 2 * Real.log (1 + B) / B ∧
    (∀ u : ℝ, ModC B u = ∫ r in Ioo (0 : ℝ) 1, Hc B r u) ∧
    (∀ u t : ℝ, |t| ≤ 1 → ‖ModC B (u + t) - ModC B u‖ ≤ 8 * C_W ^ 2 * Real.log (1 + B) / B) := by
  have hB0 : 0 < B := by linarith
  -- Show joint integrability on (Ioi 0) × (Ioo 0 1) for both weight 1 and weight |log v|
  let μv : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μr : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hF0_int : Integrable (Function.uncurry (fun v r : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v r))
      (μv.prod μr) := by
    have hmeas_fn : Measurable (fun p : ℝ × ℝ => p.1 ^ (101 / 100 : ℝ) * Pwin B p.1 p.2) :=
      (measurable_fst.pow_const _).mul (measurable_Pwin B)
    change Integrable (fun p : ℝ × ℝ => p.1 ^ (101 / 100 : ℝ) * Pwin B p.1 p.2) (μv.prod μr)
    rw [integrable_prod_iff' hmeas_fn.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_, ?_⟩
    · exact (H0_integrable_and_bound hB hCW hM hW hr.1 hr.2).1
    · have hcont : Continuous (fun r : ℝ => 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2) :=
        continuous_const.div (((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).pow 2))
          (fun r => pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
        (hmeas_fn.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
      have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v ^ (101 / 100 : ℝ) * Pwin B v r := fun v hv =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _)
      have heq_norm : (∫ v : ℝ, ‖v ^ (101 / 100 : ℝ) * Pwin B v r‖ ∂μv) = H0 B r := by
        unfold H0 μv
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => Real.norm_of_nonneg (hnn v hv)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq_norm]
      exact (H0_integrable_and_bound hB hCW hM hW hr.1 hr.2).2
  have hFL_int : Integrable (Function.uncurry (fun v r : ℝ => v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r))
      (μv.prod μr) := by
    have hmeas_fn : Measurable (fun p : ℝ × ℝ => p.1 ^ (101 / 100 : ℝ) * |Real.log p.1| * Pwin B p.1 p.2) :=
      ((measurable_fst.pow_const _).mul (Real.measurable_log.comp measurable_fst).abs).mul
        (measurable_Pwin B)
    change Integrable (fun p : ℝ × ℝ => p.1 ^ (101 / 100 : ℝ) * |Real.log p.1| * Pwin B p.1 p.2) (μv.prod μr)
    rw [integrable_prod_iff' hmeas_fn.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_, ?_⟩
    · exact (Hlog_integrable_and_bound hB hCW hM hW hr.1 hr.2).1
    · have hcont : Continuous (fun r : ℝ => 8 * C_W ^ 2 / (1 + 2 * B * |r - 1 / 2|)) :=
        continuous_const.div (continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const).abs))
          (fun r => (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
        (hmeas_fn.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
      have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r := fun v hv =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (abs_nonneg _))
          (Pwin_nonneg hM _ _)
      have heq_norm : (∫ v : ℝ, ‖v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r‖ ∂μv) = Hlog B r := by
        unfold Hlog μv
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => Real.norm_of_nonneg (hnn v hv)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq_norm]
      exact (Hlog_integrable_and_bound hB hCW hM hW hr.1 hr.2).2
  have hMod_eq : ∀ v ∈ Ioi (0 : ℝ),
      v ^ (1 / 100 : ℝ) * Mod B v = ∫ r : ℝ, v ^ (101 / 100 : ℝ) * Pwin B v r ∂μr := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    unfold Mod μr
    rw [integral_Icc_eq_integral_Ioo, ← mul_assoc, ← integral_const_mul]
    have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
      rw [← Real.rpow_add_one hv0.ne']; norm_num
    rw [hpow]
  have hModL_eq : ∀ v ∈ Ioi (0 : ℝ),
      v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v =
        ∫ r : ℝ, v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r ∂μr := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    unfold Mod μr
    rw [integral_Icc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul]
    have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
      rw [← Real.rpow_add_one hv0.ne']; norm_num
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    calc v ^ (1 / 100 : ℝ) * |Real.log v| * (v * Pwin B v r)
        = (v ^ (1 / 100 : ℝ) * v) * |Real.log v| * Pwin B v r := by ring
      _ = v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r := by rw [hpow]
  have hInt0 : IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * Mod B v) (Ioi (0 : ℝ)) :=
    hF0_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => (hMod_eq v hv).symm)
  have hIntL : IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v) (Ioi (0 : ℝ)) :=
    hFL_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => (hModL_eq v hv).symm)
  have hBound0 : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mod B v) ≤ 4 * C_W ^ 2 := by
    have hswap := MeasureTheory.integral_integral_swap hF0_int
    have h1 : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mod B v) = ∫ r in Ioo (0 : ℝ) 1, H0 B r := by
      calc (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mod B v)
          = ∫ v : ℝ, (∫ r : ℝ, v ^ (101 / 100 : ℝ) * Pwin B v r ∂μr) ∂μv :=
            setIntegral_congr_fun measurableSet_Ioi hMod_eq
        _ = ∫ r : ℝ, (∫ v : ℝ, v ^ (101 / 100 : ℝ) * Pwin B v r ∂μv) ∂μr := hswap
        _ = ∫ r in Ioo (0 : ℝ) 1, H0 B r := rfl
    rw [h1]
    have hcont : Continuous (fun r : ℝ => 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2) :=
      continuous_const.div (((continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const).abs)).pow 2))
        (fun r => pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
    calc (∫ r in Ioo (0 : ℝ) 1, H0 B r)
        ≤ ∫ r in Ioo (0 : ℝ) 1, 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2 :=
          setIntegral_mono_on hF0_int.integral_prod_right (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo fun r hr => (H0_integrable_and_bound hB hCW hM hW hr.1 hr.2).2
      _ = 4 * C_W ^ 2 * ∫ r in Icc (0 : ℝ) 1, B / (1 + 2 * B * |r - 1 / 2|) ^ 2 := by
          rw [← integral_Icc_eq_integral_Ioo, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
      _ ≤ 4 * C_W ^ 2 * 1 := mul_le_mul_of_nonneg_left (integral_H0_kernel_full hB0) (by positivity)
      _ = 4 * C_W ^ 2 := mul_one _
  have hBoundL : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v) ≤
      8 * C_W ^ 2 * Real.log (1 + B) / B := by
    have hswap := MeasureTheory.integral_integral_swap hFL_int
    have h1 : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v) =
        ∫ r in Ioo (0 : ℝ) 1, Hlog B r := by
      calc (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |Real.log v| * Mod B v)
          = ∫ v : ℝ, (∫ r : ℝ, v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r ∂μr) ∂μv :=
            setIntegral_congr_fun measurableSet_Ioi hModL_eq
        _ = ∫ r : ℝ, (∫ v : ℝ, v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r ∂μv) ∂μr := hswap
        _ = ∫ r in Ioo (0 : ℝ) 1, Hlog B r := rfl
    rw [h1]
    have hcont : Continuous (fun r : ℝ => 8 * C_W ^ 2 / (1 + 2 * B * |r - 1 / 2|)) :=
      continuous_const.div (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const).abs))
        (fun r => (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
    calc (∫ r in Ioo (0 : ℝ) 1, Hlog B r)
        ≤ ∫ r in Ioo (0 : ℝ) 1, 8 * C_W ^ 2 / (1 + 2 * B * |r - 1 / 2|) :=
          setIntegral_mono_on hFL_int.integral_prod_right (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo fun r hr => (Hlog_integrable_and_bound hB hCW hM hW hr.1 hr.2).2
      _ = 8 * C_W ^ 2 * ∫ r in Icc (0 : ℝ) 1, 1 / (1 + 2 * B * |r - 1 / 2|) := by
          rw [← integral_Icc_eq_integral_Ioo, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
      _ = 8 * C_W ^ 2 * Real.log (1 + B) / B := by
          rw [integral_Hlog_kernel_full hB0]; ring
  have hModC_eq : ∀ u : ℝ, ModC B u = ∫ r in Ioo (0 : ℝ) 1, Hc B r u := by
    intro u
    let F2 : ℝ → ℝ → ℂ := fun v r =>
      (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
        ((v * Pwin B v r : ℝ) : ℂ)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F2) (μv.prod μr) := by
      have h1 : Measurable (fun p : ℝ × ℝ =>
          (p.1 : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1)) :=
        (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _
      have h2 : Measurable (fun p : ℝ × ℝ => ((p.1 * Pwin B p.1 p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_fst.mul (measurable_Pwin B))
      exact (h1.mul h2).aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F2) (μv.prod μr) := by
      refine hF0_int.mono' hF_meas ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(μv.prod μr), p.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      refine hmem.mono fun p hp => ?_
      have hv0 : 0 < p.1 := mem_Ioi.mp hp
      dsimp only [Function.uncurry, F2]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hv0.le (Pwin_nonneg hM _ _))]
      have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1).re = 1 / 100 := by
        simp; norm_num
      rw [hre, ← mul_assoc]
      have hpow : p.1 ^ (1 / 100 : ℝ) * p.1 = p.1 ^ (101 / 100 : ℝ) := by
        rw [← Real.rpow_add_one hv0.ne']; norm_num
      rw [hpow]
    have hswap := MeasureTheory.integral_integral_swap hF_int
    unfold ModC
    calc (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
            ((Mod B v : ℝ) : ℂ))
        = ∫ v : ℝ, (∫ r : ℝ, F2 v r ∂μr) ∂μv := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
          unfold Mod F2 μr
          have hof : ((∫ r in Ioo (0 : ℝ) 1, Pwin B v r : ℝ) : ℂ) =
              ∫ r in Ioo (0 : ℝ) 1, ((Pwin B v r : ℝ) : ℂ) :=
            (integral_ofReal (𝕜 := ℂ)).symm
          rw [integral_Icc_eq_integral_Ioo, Complex.ofReal_mul, hof,
            ← mul_assoc, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
          rw [Complex.ofReal_mul]; ring
      _ = ∫ r : ℝ, (∫ v : ℝ, F2 v r ∂μv) ∂μr := hswap
      _ = ∫ r in Ioo (0 : ℝ) 1, Hc B r u := rfl
  have hModC_sub : ∀ u t : ℝ, |t| ≤ 1 →
      ‖ModC B (u + t) - ModC B u‖ ≤ 8 * C_W ^ 2 * Real.log (1 + B) / B := by
    intro u t ht
    have hint_mod (u' : ℝ) : IntegrableOn (fun v : ℝ =>
        (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u' : ℂ) * Complex.I) - 1) *
          ((Mod B v : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun v : ℝ =>
          (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u' : ℂ) * Complex.I) - 1) *
            ((Mod B v : ℝ) : ℂ)) (volume.restrict (Ioi (0 : ℝ))) := by
        have h1 : Measurable (fun v : ℝ =>
            (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u' : ℂ) * Complex.I) - 1)) :=
          Complex.continuous_ofReal.measurable.pow_const _
        have h2 : Measurable (fun v : ℝ => ((Mod B v : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_id.mul
            ((measurable_Pwin B).stronglyMeasurable.integral_prod_right.measurable))
        exact (h1.mul h2).aestronglyMeasurable
      refine hInt0.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
      have hv0 : 0 < v := mem_Ioi.mp hv
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
        Real.norm_of_nonneg (Mod_nonneg hM v hv0.le)]
      have hre : ((((101 / 100 : ℝ) : ℂ) + (u' : ℂ) * Complex.I) - 1).re = 1 / 100 := by
        simp; norm_num
      rw [hre]
    unfold ModC
    rw [← integral_sub (hint_mod (u + t)) (hint_mod u)]
    refine (norm_integral_le_of_norm_le hIntL ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)).trans hBoundL
    have hv0 : 0 < v := mem_Ioi.mp hv
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Mod_nonneg hM v hv0.le)]
    set z : ℂ := (((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1
    have hcpow : (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I) - 1) =
        (v : ℂ) ^ z * Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hv0.le]
      congr 1; unfold z; push_cast; ring
    rw [hcpow, show (v : ℂ) ^ z * Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - (v : ℂ) ^ z =
        (v : ℂ) ^ z * (Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1) by ring,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have hre : z.re = 1 / 100 := by unfold z; simp; norm_num
    rw [hre]
    have he : ‖Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |Real.log v| := by
      calc ‖Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ |t * Real.log v| := norm_cexp_I_mul_sub_one_le _
        _ = |t| * |Real.log v| := abs_mul _ _
        _ ≤ 1 * |Real.log v| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        _ = |Real.log v| := one_mul _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (Mod_nonneg hM v hv0.le)
  exact ⟨hInt0, hBound0, hIntL, hBoundL, hModC_eq, hModC_sub⟩

/-!
### Model Mellin limit `ModC (B n) (u n) → (max (1 - |α|/2) 0)^2`
-/

private lemma ModC_eq_double_integral {B C_W : ℝ} (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    (u : ℝ) :
    ModC B u =
      ∫ p : ℝ × ℝ,
        ((((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2 : ℝ) : ℂ) ^
          (((1 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
        (((Real.exp (p.1 / (2 * B)) * (g B (p.1 / B) / B) ^ 2 / (M B (1 / 2) / B)) *
          (Real.exp (p.2 / (2 * B)) * (g B (p.2 / B) / B) ^ 2 / (M B (1 / 2) / B)) : ℝ) : ℂ) := by
  have hB0 : 0 < B := by linarith
  -- First express ModC B u as ∫ x in Ioi 0, ∫ y in Ioi 0, ((x+y):ℂ)^(1/100 + iu) * (W x * W y)
  set z : ℂ := ((1 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hz_eq : (((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1 = z := by
    unfold z; push_cast; ring
  have hMod_x : ∀ v ∈ Ioi (0 : ℝ), Mod B v = ∫ x in Ioo (0 : ℝ) v, W B (1 / 2) x * W B (1 / 2) (v - x) := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    unfold Mod Pwin
    rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ => (Ioo (0 : ℝ) v).indicator (fun x => W B (1 / 2) x * W B (1 / 2) (v - x)) x) v
    rw [smul_eq_mul, abs_inv, abs_of_pos hv0] at hsub
    have hmul : v * (∫ r : ℝ, (Ioo (0 : ℝ) v).indicator
        (fun x => W B (1 / 2) x * W B (1 / 2) (v - x)) (v * r)) =
        ∫ x : ℝ, (Ioo (0 : ℝ) v).indicator (fun x => W B (1 / 2) x * W B (1 / 2) (v - x)) x := by
      rw [hsub]; field_simp [hv0.ne']
    rw [← hmul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have hmem : v * r ∈ Ioo (0 : ℝ) v ↔ r ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨mul_pos hv0 h1, by nlinarith⟩
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · dsimp only; rw [indicator_of_mem hr, indicator_of_mem (hmem.mpr hr), show v - v * r = v * (1 - r) by ring]
    · dsimp only; rw [indicator_of_notMem hr, indicator_of_notMem (mt hmem.mp hr)]
  -- Show joint integrability on Ioi 0 × Ioi 0 of (x + y)^(1/100) * W x * W y
  have hW_int : IntegrableOn (fun x : ℝ => (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x) (Ioi (0 : ℝ)) := by
    rw [integrableOn_Ioi_zero_iff_exp]
    have hcont : Continuous (fun τ : ℝ =>
        Real.exp τ • ((1 + (Real.exp τ) ^ (1 / 100 : ℝ)) * W B (1 / 2) (Real.exp τ))) := by
      have h1 : Continuous (fun τ : ℝ => (Real.exp τ) ^ (1 / 100 : ℝ)) :=
        Real.continuous_exp.rpow_const (fun τ => Or.inl (Real.exp_pos τ).ne')
      have h2 : Continuous (fun τ : ℝ => W B (1 / 2) (Real.exp τ)) := by
        have hWcont : ContinuousOn (W B (1 / 2)) (Ioi (0 : ℝ)) := by
          have heq : EqOn (W B (1 / 2))
              (fun x => (x / (1 / 2)) ^ (-(1 / 2 : ℝ)) * (g B (Real.log (x / (1 / 2)))) ^ 2 /
                ((1 / 2) * M B (1 / 2))) (Ioi (0 : ℝ)) := fun x hx => by
            unfold W; rw [ite_eq_left (mem_Ioi.mp hx)]
          refine ContinuousOn.congr ?_ heq
          have hpos : ∀ x ∈ Ioi (0 : ℝ), x / (1 / 2 : ℝ) ≠ 0 := fun x hx => by
            have := mem_Ioi.mp hx; positivity
          exact (((continuousOn_id.div_const _).rpow_const (fun x hx => Or.inl (hpos x hx))).mul
            (((continuous_g B).comp_continuousOn ((continuousOn_id.div_const _).log hpos)).pow 2)).div_const _
        exact hWcont.comp_continuous Real.continuous_exp (fun τ => Real.exp_pos τ)
      exact Real.continuous_exp.smul ((continuous_const.add h1).mul h2)
    -- Bound by 8 * C_W * B * exp(-|τ|) using W_decay_large!
    have hdom_int : Integrable (fun τ : ℝ => 8 * C_W * B * Real.exp (-|τ|)) :=
      integrable_exp_neg_abs.const_mul _
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    have heτ : 0 < Real.exp τ := Real.exp_pos τ
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg heτ.le (mul_nonneg (by positivity) (W_nonneg hM.le _)))]
    have hdec := W_decay_large hB0 hCW hW (Real.exp τ) heτ
    rcases le_total 0 τ with hτ | hτ
    · have h1le : 1 ≤ (Real.exp τ) ^ (1 / 100 : ℝ) := Real.one_le_rpow (Real.one_le_exp hτ) (by norm_num)
      have hW_hi := hdec.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      have h2le : (2 * Real.exp τ) ^ (-(204 / 100 : ℝ)) ≤ (Real.exp τ) ^ (-(204 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos heτ (by linarith) (by norm_num)
      have hpow : Real.exp τ * (Real.exp τ) ^ (1 / 100 : ℝ) * (Real.exp τ) ^ (-(204 / 100 : ℝ)) ≤
          Real.exp (-|τ|) := by
        rw [abs_of_nonneg hτ, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_exp]
        linarith
      calc Real.exp τ * ((1 + (Real.exp τ) ^ (1 / 100 : ℝ)) * W B (1 / 2) (Real.exp τ))
          ≤ Real.exp τ * ((2 * (Real.exp τ) ^ (1 / 100 : ℝ)) * (C_W * B * (Real.exp τ) ^ (-(204 / 100 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (hW_hi.trans (mul_le_mul_of_nonneg_left h2le (by positivity)))
                (W_nonneg hM.le _) (by positivity)) heτ.le
        _ = 2 * C_W * B * (Real.exp τ * (Real.exp τ) ^ (1 / 100 : ℝ) * (Real.exp τ) ^ (-(204 / 100 : ℝ))) := by ring
        _ ≤ 2 * C_W * B * Real.exp (-|τ|) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 8 * C_W * B * Real.exp (-|τ|) := by gcongr; norm_num
    · have hle1 : (Real.exp τ) ^ (1 / 100 : ℝ) ≤ 1 :=
        Real.rpow_le_one heτ.le (Real.exp_le_one_iff.mpr hτ) (by norm_num)
      have hW_lo := hdec.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      have h2r : (2 * Real.exp τ) ^ (104 / 100 : ℝ) ≤ 4 * (Real.exp τ) ^ (104 / 100 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) heτ.le]
        have h2p : (2 : ℝ) ^ (104 / 100 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (104 / 100 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        gcongr
      have hpow : Real.exp τ * (Real.exp τ) ^ (104 / 100 : ℝ) ≤ Real.exp (-|τ|) := by
        rw [abs_of_nonpos hτ, neg_neg, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
        linarith
      calc Real.exp τ * ((1 + (Real.exp τ) ^ (1 / 100 : ℝ)) * W B (1 / 2) (Real.exp τ))
          ≤ Real.exp τ * (2 * (C_W * B * (4 * (Real.exp τ) ^ (104 / 100 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (hW_lo.trans (mul_le_mul_of_nonneg_left h2r (by positivity)))
                (W_nonneg hM.le _) (by positivity)) heτ.le
        _ = 8 * C_W * B * (Real.exp τ * (Real.exp τ) ^ (104 / 100 : ℝ)) := by ring
        _ ≤ 8 * C_W * B * Real.exp (-|τ|) := mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Helper: (x + y)^(1/100) ≤ 2 * (1 + x^(1/100)) * (1 + y^(1/100)) for x, y > 0
  have hxy_rpow : ∀ x y : ℝ, 0 < x → 0 < y →
      (x + y) ^ (1 / 100 : ℝ) ≤ 2 * (1 + x ^ (1 / 100 : ℝ)) * (1 + y ^ (1 / 100 : ℝ)) := by
    intro x y hx hy
    have hmax : x + y ≤ 2 * max x y := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2le : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hmle : (max x y) ^ (1 / 100 : ℝ) ≤ (1 + x ^ (1 / 100 : ℝ)) * (1 + y ^ (1 / 100 : ℝ)) := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        nlinarith [Real.rpow_nonneg hx.le (1 / 100 : ℝ), Real.rpow_nonneg hy.le (1 / 100 : ℝ)]
      · rw [max_eq_left h]
        nlinarith [Real.rpow_nonneg hx.le (1 / 100 : ℝ), Real.rpow_nonneg hy.le (1 / 100 : ℝ)]
    calc (x + y) ^ (1 / 100 : ℝ)
        ≤ (2 * max x y) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hmax (by norm_num)
      _ = (2 : ℝ) ^ (1 / 100 : ℝ) * (max x y) ^ (1 / 100 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((1 + x ^ (1 / 100 : ℝ)) * (1 + y ^ (1 / 100 : ℝ))) :=
          mul_le_mul h2le hmle (by positivity) (by norm_num)
      _ = 2 * (1 + x ^ (1 / 100 : ℝ)) * (1 + y ^ (1 / 100 : ℝ)) := by ring
  -- Joint integrability of G(v, x) = (Ioo 0 v).indicator (fun x => (v:ℂ)^z * (W x * W (v-x) : ℂ)) x on Ioi 0 × Ioi 0
  let μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G2 : ℝ → ℝ → ℂ := fun v x =>
    if x < v then (v : ℂ) ^ z * ((W B (1 / 2) x * W B (1 / 2) (v - x) : ℝ) : ℂ) else 0
  have hG_meas : Measurable (Function.uncurry G2) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ z) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const z
    have h2 : Measurable (fun p : ℝ × ℝ => ((W B (1 / 2) p.2 * W B (1 / 2) (p.1 - p.2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((measurable_W B).comp measurable_snd).mul ((measurable_W B).comp (measurable_fst.sub measurable_snd)))
    exact h1.mul h2
  have hG_int : Integrable (Function.uncurry G2) (μ0.prod μ0) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    have hslice : ∀ x : ℝ, 0 < x →
        Integrable (fun v : ℝ => G2 v x) μ0 ∧
        (∫ v : ℝ, ‖G2 v x‖ ∂μ0) ≤
          2 * (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x *
            (∫ y in Ioi (0 : ℝ), (1 + y ^ (1 / 100 : ℝ)) * W B (1 / 2) y) := by
      intro x hx
      have hW_int_shift : IntegrableOn (fun v : ℝ => (1 + (v - x) ^ (1 / 100 : ℝ)) * W B (1 / 2) (v - x))
          (Ioi x) := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have h1 : Integrable (fun v : ℝ => (Ioi (0 : ℝ)).indicator
            (fun y => (1 + y ^ (1 / 100 : ℝ)) * W B (1 / 2) y) (v - x)) :=
          ((integrable_indicator_iff measurableSet_Ioi).mpr hW_int).comp_sub_right x
        refine h1.congr (Eventually.of_forall fun v => ?_)
        dsimp only
        have hm : v - x ∈ Ioi (0 : ℝ) ↔ v ∈ Ioi x := by simp [sub_pos]
        by_cases hv : v ∈ Ioi x
        · rw [indicator_of_mem hv, indicator_of_mem (hm.mpr hv)]
        · rw [indicator_of_notMem hv, indicator_of_notMem (mt hm.mp hv)]
      have hnorm_eq : ∀ v ∈ Ioi (0 : ℝ),
          ‖G2 v x‖ = (Ioi x).indicator (fun v => v ^ (1 / 100 : ℝ) * (W B (1 / 2) x * W B (1 / 2) (v - x))) v := by
        intro v hv
        have hv0 : 0 < v := mem_Ioi.mp hv
        unfold G2
        by_cases hxv : x < v
        · rw [ite_eq_left hxv, indicator_of_mem (mem_Ioi.mpr hxv), norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _))]
          have hzre : z.re = 1 / 100 := by unfold z; simp
          rw [hzre]
        · rw [ite_eq_right hxv, indicator_of_notMem (fun h => hxv (mem_Ioi.mp h)), norm_zero]
      have hdom_v : IntegrableOn
          ((Ioi x).indicator (fun v => 2 * (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x *
            ((1 + (v - x) ^ (1 / 100 : ℝ)) * W B (1 / 2) (v - x)))) (Ioi (0 : ℝ)) := by
        have h1 : Integrable ((Ioi x).indicator (fun v =>
            (1 + (v - x) ^ (1 / 100 : ℝ)) * W B (1 / 2) (v - x))) :=
          (integrable_indicator_iff measurableSet_Ioi).mpr hW_int_shift
        exact (h1.const_mul (2 * (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x)).integrableOn.congr
          (Eventually.of_forall fun v => by by_cases hv : v ∈ Ioi x <;> simp [hv])
      have hle_v : ∀ v ∈ Ioi (0 : ℝ), ‖G2 v x‖ ≤
          (Ioi x).indicator (fun v => 2 * (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x *
            ((1 + (v - x) ^ (1 / 100 : ℝ)) * W B (1 / 2) (v - x))) v := by
        intro v hv
        rw [hnorm_eq v hv]
        by_cases hxv : v ∈ Ioi x
        · rw [indicator_of_mem hxv, indicator_of_mem hxv]
          have hsub_pos : 0 < v - x := sub_pos.mpr (mem_Ioi.mp hxv)
          have hrp := hxy_rpow x (v - x) hx hsub_pos
          rw [add_sub_cancel] at hrp
          calc v ^ (1 / 100 : ℝ) * (W B (1 / 2) x * W B (1 / 2) (v - x))
              ≤ (2 * (1 + x ^ (1 / 100 : ℝ)) * (1 + (v - x) ^ (1 / 100 : ℝ))) *
                  (W B (1 / 2) x * W B (1 / 2) (v - x)) :=
                mul_le_mul_of_nonneg_right hrp (mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _))
            _ = 2 * (1 + x ^ (1 / 100 : ℝ)) * W B (1 / 2) x *
                  ((1 + (v - x) ^ (1 / 100 : ℝ)) * W B (1 / 2) (v - x)) := by ring
        · rw [indicator_of_notMem hxv, indicator_of_notMem hxv]
      have hint_v : Integrable (fun v : ℝ => G2 v x) μ0 :=
        hdom_v.mono' (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono hle_v)
      refine ⟨hint_v, ?_⟩
      have hmono := setIntegral_mono_on hint_v.norm hdom_v measurableSet_Ioi hle_v
      refine hmono.trans_eq ?_
      have hsub_eq : (Ioi (0 : ℝ) ∩ Ioi x) = Ioi x := inter_eq_right.mpr (Ioi_subset_Ioi hx.le)
      rw [setIntegral_indicator measurableSet_Ioi, hsub_eq, integral_const_mul]
      congr 1
      have htr := integral_sub_right_eq_self (μ := volume)
        (fun y => (Ioi (0 : ℝ)).indicator (fun y => (1 + y ^ (1 / 100 : ℝ)) * W B (1 / 2) y) y) x
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← htr]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hm : v - x ∈ Ioi (0 : ℝ) ↔ v ∈ Ioi x := by simp [sub_pos]
      dsimp only
      by_cases hv : v ∈ Ioi x
      · rw [indicator_of_mem hv, indicator_of_mem (hm.mpr hv)]
      · rw [indicator_of_notMem hv, indicator_of_notMem (mt hm.mp hv)]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hslice x (mem_Ioi.mp hx)).1, ?_⟩
    set I_W : ℝ := ∫ y in Ioi (0 : ℝ), (1 + y ^ (1 / 100 : ℝ)) * W B (1 / 2) y
    refine (hW_int.const_mul (2 * I_W)).mono'
      (hG_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hslice x (mem_Ioi.mp hx)).2.trans_eq (by ring)
  have hModC_xy : ModC B u =
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (((x + y : ℝ) : ℂ) ^ z) * ((W B (1 / 2) x * W B (1 / 2) y : ℝ) : ℂ) := by
    have h1 : ModC B u = ∫ v : ℝ, (∫ x : ℝ, G2 v x ∂μ0) ∂μ0 := by
      unfold ModC
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hof : ((∫ x in Ioo (0 : ℝ) v, W B (1 / 2) x * W B (1 / 2) (v - x) : ℝ) : ℂ) =
          ∫ x in Ioo (0 : ℝ) v, ((W B (1 / 2) x * W B (1 / 2) (v - x) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hz_eq, hMod_x v hv, hof, ← integral_const_mul]
      have hsub_eq : (Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) v) = Ioo (0 : ℝ) v :=
        inter_eq_right.mpr (fun x hx => mem_Ioi.mpr hx.1)
      rw [← hsub_eq, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      unfold G2
      by_cases hxv : x < v
      · rw [indicator_of_mem (show x ∈ Ioo (0 : ℝ) v from ⟨hx0, hxv⟩), ite_eq_left hxv]
      · rw [indicator_of_notMem (show x ∉ Ioo (0 : ℝ) v from fun h => hxv h.2), ite_eq_right hxv]
    rw [h1, MeasureTheory.integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hsub_eq : (Ioi (0 : ℝ) ∩ Ioi x) = Ioi x := inter_eq_right.mpr (Ioi_subset_Ioi hx0.le)
    have hG_ind : (∫ v in Ioi (0 : ℝ), G2 v x) =
        ∫ v in Ioi x, (v : ℂ) ^ z * ((W B (1 / 2) x * W B (1 / 2) (v - x) : ℝ) : ℂ) := by
      rw [← hsub_eq, ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      unfold G2
      by_cases hxv : x < v
      · rw [ite_eq_left hxv, indicator_of_mem (mem_Ioi.mpr hxv)]
      · rw [ite_eq_right hxv, indicator_of_notMem (fun h => hxv (mem_Ioi.mp h))]
    rw [hG_ind, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have htr := integral_add_left_eq_self (μ := volume)
      (fun y : ℝ => (Ioi x).indicator (fun v => (v : ℂ) ^ z * ((W B (1 / 2) x * W B (1 / 2) (v - x) : ℝ) : ℂ)) y) x
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hm : x + y ∈ Ioi x ↔ y ∈ Ioi (0 : ℝ) := by simp
    dsimp only
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy, indicator_of_mem (hm.mpr hy), add_sub_cancel_left]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hm.mp hy)]
  have hsub_1d : ∀ F : ℝ → ℂ, (∫ x in Ioi (0 : ℝ), F x) =
      ∫ a : ℝ, ((1 / (2 * B) * Real.exp (a / B)) : ℝ) • F ((1 / 2) * Real.exp (a / B)) := by
    intro F
    let ψ : ℝ → ℝ := fun a => (1 / 2) * Real.exp (a / B)
    have himg : ψ '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_image, mem_univ, true_and, mem_Ioi, ψ]
      constructor
      · rintro ⟨a, rfl⟩; positivity
      · intro hx; refine ⟨B * Real.log (2 * x), ?_⟩
        rw [mul_div_cancel_left₀ _ hB0.ne', Real.exp_log (by positivity)]; ring
    have hinj : InjOn ψ univ := fun a₁ _ a₂ _ h => by
      have h1 : Real.exp (a₁ / B) = Real.exp (a₂ / B) := by
        simp only [ψ] at h; linarith
      have h2 := Real.exp_injective h1
      exact (div_left_inj₀ hB0.ne').mp h2
    have hder : ∀ a ∈ (univ : Set ℝ), HasDerivWithinAt ψ (1 / (2 * B) * Real.exp (a / B)) univ a := by
      intro a _
      have hd1 : HasDerivAt (fun t : ℝ => t / B) (1 / B) a := by
        simpa using (hasDerivAt_id a).div_const B
      have hd2 := (hd1.exp).const_mul (1 / 2 : ℝ)
      exact (hd2.congr_deriv (by ring)).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder hinj,
      setIntegral_univ]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [abs_of_pos (by positivity : 0 < 1 / (2 * B) * Real.exp (a / B))]
  have hW_sub (a : ℝ) :
      (1 / (2 * B) * Real.exp (a / B)) * W B (1 / 2) ((1 / 2) * Real.exp (a / B)) =
        Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 / (M B (1 / 2) / B) := by
    unfold W
    rw [ite_eq_left (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (a / B)),
      show (1 / 2 : ℝ) * Real.exp (a / B) / (1 / 2 : ℝ) = Real.exp (a / B) by ring,
      Real.log_exp, ← Real.exp_mul]
    have hexp : Real.exp (a / B) * Real.exp (a / B * -(1 / 2)) = Real.exp (a / (2 * B)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hMne : M B (1 / 2) ≠ 0 := hM.ne'
    have hBne : B ≠ 0 := hB0.ne'
    calc 1 / (2 * B) * Real.exp (a / B) *
            (Real.exp (a / B * -(1 / 2)) * g B (a / B) ^ 2 / (1 / 2 * M B (1 / 2)))
        = (Real.exp (a / B) * Real.exp (a / B * -(1 / 2))) *
            (g B (a / B) ^ 2 / (B * M B (1 / 2))) := by field_simp [hBne, hMne]
      _ = Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 / (M B (1 / 2) / B) := by
          rw [hexp]; field_simp [hBne, hMne]
  let H2 : ℝ × ℝ → ℂ := fun p =>
    ((((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2 : ℝ) : ℂ) ^ z) *
      (((Real.exp (p.1 / (2 * B)) * (g B (p.1 / B) / B) ^ 2 / (M B (1 / 2) / B)) *
        (Real.exp (p.2 / (2 * B)) * (g B (p.2 / B) / B) ^ 2 / (M B (1 / 2) / B)) : ℝ) : ℂ)
  have hH2_int : Integrable H2 (volume.prod volume) := by
    obtain ⟨C_g, hCg_pos, hCg⟩ := g_master_bound
    have hcont_g : Continuous (g B) := continuous_g B
    have hH2_cont : Continuous H2 := by
      have h1 : Continuous (fun p : ℝ × ℝ =>
          ((((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2 : ℝ) : ℂ) ^ z)) := by
        refine Continuous.cpow (Complex.continuous_ofReal.comp ?_) continuous_const ?_
        · fun_prop
        · intro p
          exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
            rw [Complex.ofReal_re]
            positivity))
      have h2 : Continuous (fun p : ℝ × ℝ =>
          (((Real.exp (p.1 / (2 * B)) * (g B (p.1 / B) / B) ^ 2 / (M B (1 / 2) / B)) *
            (Real.exp (p.2 / (2 * B)) * (g B (p.2 / B) / B) ^ 2 / (M B (1 / 2) / B)) : ℝ) : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        have hc1 : Continuous (fun a : ℝ => Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 / (M B (1 / 2) / B)) := by
          have : Continuous (fun a : ℝ => g B (a / B)) := hcont_g.comp (continuous_id.div_const B)
          fun_prop
        exact (hc1.comp continuous_fst).mul (hc1.comp continuous_snd)
      exact h1.mul h2
    have h1d : Integrable (fun a : ℝ => (1 + |a|)⁻¹ ^ 2) := by
      simpa using integrable_inv_one_add_B_abs_sq zero_lt_one
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        (C_g ^ 2 / (M B (1 / 2) / B)) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2))
        (volume.prod volume) :=
      (h1d.mul_prod h1d).const_mul _
    refine hprod_int.mono' hH2_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hpos_avg : 0 < (Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2 := by positivity
    unfold H2
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos_avg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hzre : z.re = 1 / 100 := by unfold z; simp
    rw [hzre]
    have havg_le : ((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2) ^ (1 / 100 : ℝ) ≤
        Real.exp ((|p.1| + |p.2|) / (100 * B)) := by
      have h1 : (Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2 ≤ Real.exp ((|p.1| + |p.2|) / B) := by
        have ha : Real.exp (p.1 / B) ≤ Real.exp ((|p.1| + |p.2|) / B) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [le_abs_self p.1, abs_nonneg p.2]) hB0.le)
        have hb : Real.exp (p.2 / B) ≤ Real.exp ((|p.1| + |p.2|) / B) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [le_abs_self p.2, abs_nonneg p.1]) hB0.le)
        linarith
      calc ((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2) ^ (1 / 100 : ℝ)
          ≤ (Real.exp ((|p.1| + |p.2|) / B)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow hpos_avg.le h1 (by norm_num)
        _ = Real.exp ((|p.1| + |p.2|) / (100 * B)) := by
            rw [← Real.exp_mul]; congr 1; ring
    have hgb (x : ℝ) : (g B (x / B) / B) ^ 2 ≤ C_g ^ 2 * Real.exp (-2 * η₀ * (|x| / B)) / (1 + |x|) ^ 2 := by
      have hg := hCg B hB (x / B)
      rw [abs_div, abs_of_pos hB0, mul_div_cancel₀ _ hB0.ne'] at hg
      have hg' : |g B (x / B) / B| ≤ C_g * Real.exp (-η₀ * (|x| / B)) / (1 + |x|) := by
        rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
        linarith [show C_g * Real.exp (-η₀ * (|x| / B)) / (1 + |x|) * B =
          C_g * B * Real.exp (-η₀ * (|x| / B)) / (1 + |x|) by ring]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hg' 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp_le : Real.exp ((|p.1| + |p.2|) / (100 * B)) *
        Real.exp (p.1 / (2 * B)) * Real.exp (-2 * η₀ * (|p.1| / B)) *
        Real.exp (p.2 / (2 * B)) * Real.exp (-2 * η₀ * (|p.2| / B)) ≤ 1 := by
      simp only [← Real.exp_add]
      rw [Real.exp_le_one_iff]
      have h1 : p.1 / (2 * B) ≤ |p.1| / (2 * B) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      have h2 : p.2 / (2 * B) ≤ |p.2| / (2 * B) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      have hcomb : (|p.1| + |p.2|) / (100 * B) + |p.1| / (2 * B) + -2 * η₀ * (|p.1| / B) +
          |p.2| / (2 * B) + -2 * η₀ * (|p.2| / B) = (51 / 100 - 2 * η₀) * ((|p.1| + |p.2|) / B) := by ring
      have hneg : 51 / 100 - 2 * η₀ ≤ 0 := by unfold η₀; norm_num
      nlinarith [div_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2)) hB0.le]
    have hga := hgb p.1
    have hgb' := hgb p.2
    have hMdiv : 0 < M B (1 / 2) / B := div_pos hM hB0
    calc ((Real.exp (p.1 / B) + Real.exp (p.2 / B)) / 2) ^ (1 / 100 : ℝ) *
            (Real.exp (p.1 / (2 * B)) * (g B (p.1 / B) / B) ^ 2 / (M B (1 / 2) / B) *
             (Real.exp (p.2 / (2 * B)) * (g B (p.2 / B) / B) ^ 2 / (M B (1 / 2) / B)))
        ≤ Real.exp ((|p.1| + |p.2|) / (100 * B)) *
            (Real.exp (p.1 / (2 * B)) * (C_g ^ 2 * Real.exp (-2 * η₀ * (|p.1| / B)) / (1 + |p.1|) ^ 2) /
              (M B (1 / 2) / B) *
             (Real.exp (p.2 / (2 * B)) * (C_g ^ 2 * Real.exp (-2 * η₀ * (|p.2| / B)) / (1 + |p.2|) ^ 2) /
              (M B (1 / 2) / B))) := by gcongr
      _ = (Real.exp ((|p.1| + |p.2|) / (100 * B)) *
            Real.exp (p.1 / (2 * B)) * Real.exp (-2 * η₀ * (|p.1| / B)) *
            Real.exp (p.2 / (2 * B)) * Real.exp (-2 * η₀ * (|p.2| / B))) *
            ((C_g ^ 2 / (M B (1 / 2) / B)) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2)) := by
          rw [inv_pow, inv_pow]; field_simp [hMdiv.ne']
      _ ≤ 1 * ((C_g ^ 2 / (M B (1 / 2) / B)) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = _ := one_mul _
  change ModC B u = ∫ p : ℝ × ℝ, H2 p
  rw [hModC_xy, Measure.volume_eq_prod, MeasureTheory.integral_prod H2 hH2_int, hsub_1d]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [hsub_1d, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  rw [Complex.real_smul, Complex.real_smul]
  have hsum_eq : (1 / 2 : ℝ) * Real.exp (a / B) + (1 / 2 : ℝ) * Real.exp (b / B) =
      (Real.exp (a / B) + Real.exp (b / B)) / 2 := by ring
  rw [hsum_eq]
  unfold H2
  have hreal : (1 / (2 * B) * Real.exp (a / B)) * ((1 / (2 * B) * Real.exp (b / B)) *
      (W B (1 / 2) ((1 / 2) * Real.exp (a / B)) * W B (1 / 2) ((1 / 2) * Real.exp (b / B)))) =
      (Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 / (M B (1 / 2) / B)) *
      (Real.exp (b / (2 * B)) * (g B (b / B) / B) ^ 2 / (M B (1 / 2) / B)) := by
    rw [← hW_sub a, ← hW_sub b]; ring
  calc ((1 / (2 * B) * Real.exp (a / B) : ℝ) : ℂ) *
        (((1 / (2 * B) * Real.exp (b / B) : ℝ) : ℂ) *
          ((((Real.exp (a / B) + Real.exp (b / B)) / 2 : ℝ) : ℂ) ^ z *
            ((W B (1 / 2) ((1 / 2) * Real.exp (a / B)) * W B (1 / 2) ((1 / 2) * Real.exp (b / B)) : ℝ) : ℂ)))
      = ((((Real.exp (a / B) + Real.exp (b / B)) / 2 : ℝ) : ℂ) ^ z) *
        (((1 / (2 * B) * Real.exp (a / B)) * ((1 / (2 * B) * Real.exp (b / B)) *
          (W B (1 / 2) ((1 / 2) * Real.exp (a / B)) * W B (1 / 2) ((1 / 2) * Real.exp (b / B)))) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul]; ring
    _ = ((((Real.exp (a / B) + Real.exp (b / B)) / 2 : ℝ) : ℂ) ^ z) *
        (((Real.exp (a / (2 * B)) * (g B (a / B) / B) ^ 2 / (M B (1 / 2) / B)) *
          (Real.exp (b / (2 * B)) * (g B (b / B) / B) ^ 2 / (M B (1 / 2) / B)) : ℝ) : ℂ) := by
        rw [hreal]

lemma tendsto_ModC {B u : ℕ → ℝ} {α : ℝ}
    (hB : Tendsto B atTop atTop)
    (hu : Tendsto (fun n => u n / B n) atTop (𝓝 α)) :
    Tendsto (fun n => ModC (B n) (u n)) atTop (𝓝 (((max (1 - |α| / 2) 0) ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨B₁, C_W, hB₁, hCW, hW_all⟩ := W_pointwise_bound
  obtain ⟨B₁', hB₁', hM_all⟩ := exists_B1_M_bounds
  obtain ⟨C_g, hCg_pos, hCg⟩ := g_master_bound
  let F : ℕ → ℝ × ℝ → ℂ := fun n p =>
    ((((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 : ℝ) : ℂ) ^
      (((1 / 100 : ℝ) : ℂ) + (u n : ℂ) * Complex.I)) *
    (((Real.exp (p.1 / (2 * B n)) * (g (B n) (p.1 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n)) *
      (Real.exp (p.2 / (2 * B n)) * (g (B n) (p.2 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n)) : ℝ) : ℂ)
  let Flim : ℝ × ℝ → ℂ := fun p =>
    (Complex.exp (((α / 2 * p.1 : ℝ) : ℂ) * Complex.I) *
      (((Real.sinc (p.1 / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ)) *
    (Complex.exp (((α / 2 * p.2 : ℝ) : ℂ) * Complex.I) *
      (((Real.sinc (p.2 / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ))
  have h1d : Integrable (fun a : ℝ => (1 + |a|)⁻¹ ^ 2) := by
    simpa using integrable_inv_one_add_B_abs_sq zero_lt_one
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      (4 * Real.pi * C_g ^ 2) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2))
      (volume.prod volume) :=
    (h1d.mul_prod h1d).const_mul _
  have htend_F : Tendsto (fun n => ∫ p : ℝ × ℝ, F n p) atTop (𝓝 (∫ p : ℝ × ℝ, Flim p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => (4 * Real.pi * C_g ^ 2) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2))
      ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun n => ?_
      have hcont_g : Continuous (g (B n)) := continuous_g (B n)
      have h1 : Continuous (fun p : ℝ × ℝ =>
          ((((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 : ℝ) : ℂ) ^
            (((1 / 100 : ℝ) : ℂ) + (u n : ℂ) * Complex.I))) := by
        refine Continuous.cpow (Complex.continuous_ofReal.comp (by fun_prop)) continuous_const ?_
        intro p
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
          rw [Complex.ofReal_re]
          positivity))
      have h2 : Continuous (fun p : ℝ × ℝ =>
          (((Real.exp (p.1 / (2 * B n)) * (g (B n) (p.1 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n)) *
            (Real.exp (p.2 / (2 * B n)) * (g (B n) (p.2 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n)) : ℝ) : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        have hc1 : Continuous (fun a : ℝ => Real.exp (a / (2 * B n)) * (g (B n) (a / B n) / B n) ^ 2 /
            (M (B n) (1 / 2) / B n)) := by
          have : Continuous (fun a : ℝ => g (B n) (a / B n)) := hcont_g.comp (continuous_id.div_const _)
          fun_prop
        exact (hc1.comp continuous_fst).mul (hc1.comp continuous_snd)
      exact (h1.mul h2).aestronglyMeasurable
    · filter_upwards [hB.eventually (eventually_ge_atTop (max B₁ B₁'))] with n hn
      have hBn1 : 1 ≤ B n := by linarith [le_trans (le_max_left _ _) hn, hB₁]
      have hBn0 : 0 < B n := by linarith
      have hMlo : B n / (4 * Real.pi) ≤ M (B n) (1 / 2) := (hM_all (B n) (le_trans (le_max_right _ _) hn)).1
      have hMdiv_ge : 1 / (4 * Real.pi) ≤ M (B n) (1 / 2) / B n := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hMlo
        rw [div_le_div_iff₀ (by positivity) hBn0]; linarith
      have hMdiv_pos : 0 < M (B n) (1 / 2) / B n := lt_of_lt_of_le (by positivity) hMdiv_ge
      refine Eventually.of_forall fun p => ?_
      have hpos_avg : 0 < (Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 := by positivity
      unfold F
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos_avg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hzre : (((1 / 100 : ℝ) : ℂ) + (u n : ℂ) * Complex.I).re = 1 / 100 := by simp
      rw [hzre]
      have havg_le : ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) ^ (1 / 100 : ℝ) ≤
          Real.exp ((|p.1| + |p.2|) / (100 * B n)) := by
        have h1 : (Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 ≤ Real.exp ((|p.1| + |p.2|) / B n) := by
          have ha : Real.exp (p.1 / B n) ≤ Real.exp ((|p.1| + |p.2|) / B n) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [le_abs_self p.1, abs_nonneg p.2]) hBn0.le)
          have hb : Real.exp (p.2 / B n) ≤ Real.exp ((|p.1| + |p.2|) / B n) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [le_abs_self p.2, abs_nonneg p.1]) hBn0.le)
          linarith
        calc ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) ^ (1 / 100 : ℝ)
            ≤ (Real.exp ((|p.1| + |p.2|) / B n)) ^ (1 / 100 : ℝ) :=
              Real.rpow_le_rpow hpos_avg.le h1 (by norm_num)
          _ = Real.exp ((|p.1| + |p.2|) / (100 * B n)) := by
              rw [← Real.exp_mul]; congr 1; ring
      have hgb (x : ℝ) : (g (B n) (x / B n) / B n) ^ 2 ≤
          C_g ^ 2 * Real.exp (-2 * η₀ * (|x| / B n)) / (1 + |x|) ^ 2 := by
        have hg := hCg (B n) hBn1 (x / B n)
        rw [abs_div, abs_of_pos hBn0, mul_div_cancel₀ _ hBn0.ne'] at hg
        have hg' : |g (B n) (x / B n) / B n| ≤ C_g * Real.exp (-η₀ * (|x| / B n)) / (1 + |x|) := by
          rw [abs_div, abs_of_pos hBn0, div_le_iff₀ hBn0]
          linarith [show C_g * Real.exp (-η₀ * (|x| / B n)) / (1 + |x|) * B n =
            C_g * B n * Real.exp (-η₀ * (|x| / B n)) / (1 + |x|) by ring]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hg' 2
        rw [sq_abs] at hsq
        refine hsq.trans_eq ?_
        rw [div_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      have hexp_le : Real.exp ((|p.1| + |p.2|) / (100 * B n)) *
          Real.exp (p.1 / (2 * B n)) * Real.exp (-2 * η₀ * (|p.1| / B n)) *
          Real.exp (p.2 / (2 * B n)) * Real.exp (-2 * η₀ * (|p.2| / B n)) ≤ 1 := by
        simp only [← Real.exp_add]
        rw [Real.exp_le_one_iff]
        have h1 : p.1 / (2 * B n) ≤ |p.1| / (2 * B n) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        have h2 : p.2 / (2 * B n) ≤ |p.2| / (2 * B n) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        have hcomb : (|p.1| + |p.2|) / (100 * B n) + |p.1| / (2 * B n) + -2 * η₀ * (|p.1| / B n) +
            |p.2| / (2 * B n) + -2 * η₀ * (|p.2| / B n) = (51 / 100 - 2 * η₀) * ((|p.1| + |p.2|) / B n) := by ring
        have hneg : 51 / 100 - 2 * η₀ ≤ 0 := by unfold η₀; norm_num
        nlinarith [div_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2)) hBn0.le]
      have hga := hgb p.1
      have hgb' := hgb p.2
      have hinvM : (M (B n) (1 / 2) / B n)⁻¹ ≤ 4 * Real.pi := by
        rw [inv_le_comm₀ hMdiv_pos (by positivity)]
        simpa [one_div] using hMdiv_ge
      calc ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) ^ (1 / 100 : ℝ) *
              (Real.exp (p.1 / (2 * B n)) * (g (B n) (p.1 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n) *
               (Real.exp (p.2 / (2 * B n)) * (g (B n) (p.2 / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n)))
          ≤ Real.exp ((|p.1| + |p.2|) / (100 * B n)) *
              (Real.exp (p.1 / (2 * B n)) * (C_g ^ 2 * Real.exp (-2 * η₀ * (|p.1| / B n)) / (1 + |p.1|) ^ 2) /
                (M (B n) (1 / 2) / B n) *
               (Real.exp (p.2 / (2 * B n)) * (C_g ^ 2 * Real.exp (-2 * η₀ * (|p.2| / B n)) / (1 + |p.2|) ^ 2) /
                (M (B n) (1 / 2) / B n))) := by gcongr
        _ = (Real.exp ((|p.1| + |p.2|) / (100 * B n)) *
              Real.exp (p.1 / (2 * B n)) * Real.exp (-2 * η₀ * (|p.1| / B n)) *
              Real.exp (p.2 / (2 * B n)) * Real.exp (-2 * η₀ * (|p.2| / B n))) *
              ((C_g ^ 2 * (M (B n) (1 / 2) / B n)⁻¹) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2)) := by
            rw [inv_pow, inv_pow]; field_simp [hMdiv_pos.ne']
        _ ≤ 1 * ((C_g ^ 2 * (4 * Real.pi)) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2)) := by gcongr
        _ = (4 * Real.pi * C_g ^ 2) ^ 2 * ((1 + |p.1|)⁻¹ ^ 2 * (1 + |p.2|)⁻¹ ^ 2) := by ring
    · refine Eventually.of_forall fun p => ?_
      have hlog_slope : Tendsto (fun n => B n * Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2))
          atTop (𝓝 ((p.1 + p.2) / 2)) := by
        let φ : ℝ → ℝ := fun t => Real.log ((Real.exp (p.1 * t) + Real.exp (p.2 * t)) / 2)
        have hφ0 : φ 0 = 0 := by simp [φ]
        have hderiv : HasDerivAt φ ((p.1 + p.2) / 2) 0 := by
          have hd1 : HasDerivAt (fun t : ℝ => Real.exp (p.1 * t)) (p.1 * 1) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_mul p.1).exp
            simpa [mul_comm] using this
          have hd2 : HasDerivAt (fun t : ℝ => Real.exp (p.2 * t)) (p.2 * 1) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_mul p.2).exp
            simpa [mul_comm] using this
          have hsum := (hd1.add hd2).div_const 2
          have hlog := hsum.log (by norm_num : (Real.exp (p.1 * 0) + Real.exp (p.2 * 0)) / 2 ≠ 0)
          refine hlog.congr_deriv ?_
          norm_num
        have hinv : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hB
        have hds := (continuousAt_dslope_same.mpr hderiv.differentiableAt).tendsto.comp hinv
        rw [dslope_same, hderiv.deriv] at hds
        refine hds.congr' ?_
        filter_upwards [hB.eventually (eventually_gt_atTop (0 : ℝ))] with n hBn
        simp only [Function.comp_apply, dslope_of_ne _ (inv_ne_zero hBn.ne'), slope_def_field,
          sub_zero, hφ0, φ, div_inv_eq_mul, ← div_eq_mul_inv]
        ring
      have hlog0 : Tendsto (fun n => Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2))
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hB
        have h1 : Tendsto (fun n => (Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) atTop (𝓝 1) := by
          have ha : Tendsto (fun n => Real.exp (p.1 / B n)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n => p.1 / B n) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using hinv.const_mul p.1
            simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
          have hb : Tendsto (fun n => Real.exp (p.2 / B n)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n => p.2 / B n) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using hinv.const_mul p.2
            simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
          simpa using (ha.add hb).div_const 2
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      have harg_im : Tendsto (fun n => u n * Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2))
          atTop (𝓝 (α * ((p.1 + p.2) / 2))) := by
        have hprod := hu.mul hlog_slope
        refine hprod.congr' ?_
        filter_upwards [hB.eventually (eventually_gt_atTop (0 : ℝ))] with n hBn
        field_simp [hBn.ne']
      have hpow_lim : Tendsto (fun n =>
          ((((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 : ℝ) : ℂ) ^
            (((1 / 100 : ℝ) : ℂ) + (u n : ℂ) * Complex.I))) atTop
          (𝓝 (Complex.exp (((α / 2 * p.1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((α / 2 * p.2 : ℝ) : ℂ) * Complex.I))) := by
        have hexp_arg : Tendsto (fun n =>
            (((1 / 100 : ℝ) * Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) : ℝ) : ℂ) +
            ((u n * Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) : ℝ) : ℂ) * Complex.I)
            atTop (𝓝 (((0 : ℝ) : ℂ) + ((α * ((p.1 + p.2) / 2) : ℝ) : ℂ) * Complex.I)) := by
          have h1 : Tendsto (fun n => (((1 / 100 : ℝ) *
              Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) : ℝ) : ℂ))
              atTop (𝓝 ((0 : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp (by simpa using hlog0.const_mul (1 / 100 : ℝ))
          have h2 : Tendsto (fun n => ((u n *
              Real.log ((Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2) : ℝ) : ℂ) * Complex.I)
              atTop (𝓝 (((α * ((p.1 + p.2) / 2) : ℝ) : ℂ) * Complex.I)) :=
            ((Complex.continuous_ofReal.tendsto _).comp harg_im).mul_const Complex.I
          exact h1.add h2
        have hcexp := (Complex.continuous_exp.tendsto _).comp hexp_arg
        have hlim_eq : Complex.exp (((0 : ℝ) : ℂ) + ((α * ((p.1 + p.2) / 2) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((α / 2 * p.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((α / 2 * p.2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hlim_eq] at hcexp
        refine hcexp.congr' (Eventually.of_forall fun n => ?_)
        have hpos : 0 < (Real.exp (p.1 / B n) + Real.exp (p.2 / B n)) / 2 := by positivity
        simp only [Function.comp_apply]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
          ← Complex.ofReal_log hpos.le]
        congr 1; push_cast; ring
      have hdens (x : ℝ) : Tendsto (fun n =>
          Real.exp (x / (2 * B n)) * (g (B n) (x / B n) / B n) ^ 2 / (M (B n) (1 / 2) / B n))
          atTop (𝓝 ((Real.sinc (x / 2)) ^ 2 / (2 * Real.pi))) := by
        have he : Tendsto (fun n => Real.exp (x / (2 * B n))) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n => x / (2 * B n)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (hB.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
        have hg_lim : Tendsto (fun n => g (B n) (x / B n) / B n) atTop
            (𝓝 (Real.sinc (x / 2) / (2 * Real.pi))) :=
          (tendsto_g_div_B x).comp hB
        have hM_lim : Tendsto (fun n => M (B n) (1 / 2) / B n) atTop (𝓝 (1 / (2 * Real.pi))) :=
          tendsto_M_div_B.comp hB
        have hcomb := (he.mul (hg_lim.pow 2)).div hM_lim (by positivity)
        have hval : 1 * (Real.sinc (x / 2) / (2 * Real.pi)) ^ 2 / (1 / (2 * Real.pi)) =
            (Real.sinc (x / 2)) ^ 2 / (2 * Real.pi) := by
          field_simp [Real.pi_pos.ne']
        rwa [hval] at hcomb
      have hprod_dens := (Complex.continuous_ofReal.tendsto _).comp ((hdens p.1).mul (hdens p.2))
      have hfull := hpow_lim.mul hprod_dens
      have hEqLim : Complex.exp (((α / 2 * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((α / 2 * p.2 : ℝ) : ℂ) * Complex.I) *
          (((Real.sinc (p.1 / 2)) ^ 2 / (2 * Real.pi) *
            ((Real.sinc (p.2 / 2)) ^ 2 / (2 * Real.pi)) : ℝ) : ℂ) = Flim p := by
        unfold Flim; push_cast; ring
      rw [hEqLim] at hfull
      exact hfull
  have hFlim_val : (∫ p : ℝ × ℝ, Flim p) = (((max (1 - |α| / 2) 0) ^ 2 : ℝ) : ℂ) := by
    let f1 : ℝ → ℂ := fun a =>
      Complex.exp (((α / 2 * a : ℝ) : ℂ) * Complex.I) *
        (((Real.sinc (a / 2)) ^ 2 / (2 * Real.pi) : ℝ) : ℂ)
    have hEq : (∫ p : ℝ × ℝ, Flim p) = (∫ a : ℝ, f1 a) * (∫ b : ℝ, f1 b) :=
      MeasureTheory.integral_prod_mul f1 f1
    rw [hEq, show (∫ a : ℝ, f1 a) = ((max (1 - |α| / 2) 0 : ℝ) : ℂ) from fejer_fourier α]
    push_cast; ring
  rw [hFlim_val] at htend_F
  refine htend_F.congr' ?_
  filter_upwards [hB.eventually (eventually_ge_atTop B₁)] with n hn
  obtain ⟨hM, hW⟩ := hW_all (B n) hn
  exact (ModC_eq_double_integral (by linarith [hB₁] : 1 ≤ B n) hCW hM hW (u n)).symm

end FixedEvenDirectSpectrumBudgetCentralCount.Mellin

