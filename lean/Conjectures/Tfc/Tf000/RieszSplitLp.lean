import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf000.LocalIntegrability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Near/far Lp inputs in the original TfcTf000 parameter domain

Claim TfcTf000-F013. The literal original Gamma-Riesz kernel is split at unit
radius. Its two pieces belong to suitable finite Lp spaces, and the original
L2/Lq profile supplies both density powers by whole-space interpolation.
This file supplies inputs to the independently owned Young-energy consumer;
it does not assume universal interaction finiteness or rederive that consumer.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000

def rieszNearKernel (N : ℕ) (alpha : ℝ) : Space N → ℝ :=
  (Metric.ball 0 1).indicator (rieszKernel N alpha)

def rieszFarKernel (N : ℕ) (alpha : ℝ) : Space N → ℝ :=
  (Metric.ball 0 1)ᶜ.indicator (rieszKernel N alpha)

theorem rieszKernel_eq_near_add_far (N : ℕ) (alpha : ℝ) :
    rieszKernel N alpha = fun x => rieszNearKernel N alpha x + rieszFarKernel N alpha x := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1 <;>
    simp [rieszNearKernel, rieszFarKernel, hx]

theorem rieszNearKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszNearKernel N alpha) :=
  (rieszKernel_measurable N alpha).indicator measurableSet_ball

theorem rieszFarKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszFarKernel N alpha) :=
  (rieszKernel_measurable N alpha).indicator measurableSet_ball.compl

theorem norm_rieszKernel_rpow {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (t : ℝ) (x : Space N) :
    ‖rieszKernel N alpha x‖ ^ t = (rieszConstant N alpha) ^ t *
      ‖x‖ ^ ((alpha - (N : ℝ)) * t) := by
  rw [norm_rieszKernel ha haN,
    Real.mul_rpow (rieszConstant_pos ha haN).le (Real.rpow_nonneg (norm_nonneg x) _),
    ← Real.rpow_mul (norm_nonneg x)]

theorem rieszNearKernel_memLp {N : ℕ} (hN : 1 ≤ N) {alpha t : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ht : 0 < t)
    (hnear : ((N : ℝ) - alpha) * t < (N : ℝ)) :
    MemLp (rieszNearKernel N alpha) (ENNReal.ofReal t) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : ((N : ℝ) - alpha) * t < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using hnear
  have hpow : IntegrableOn (fun x : Space N => ‖rieszKernel N alpha x‖ ^ t)
      (Metric.ball 0 1) (lebesgue N) := by
    apply integrableOn_ball_of_norm_le_rpow hdim hsing
      (C := (rieszConstant N alpha) ^ t) ?_
      (((rieszKernel_measurable N alpha).norm.pow measurable_const).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        norm_rieszKernel_rpow ha haN]
      have he : (alpha - (N : ℝ)) * t = -(((N : ℝ) - alpha) * t) := by ring
      simp only [he, le_refl])
  have hi := hpow.integrable_indicator measurableSet_ball
  have hp : Integrable (fun x : Space N => ‖rieszNearKernel N alpha x‖ ^ t)
      (lebesgue N) := by
    apply hi.congr
    filter_upwards [] with x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1 <;>
      simp [rieszNearKernel, hx, Real.zero_rpow ht.ne']
  apply (integrable_norm_rpow_iff (rieszNearKernel_measurable N alpha).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal ht.le] using hp

theorem rieszFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {alpha t : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - alpha) * t) :
    MemLp (rieszFarKernel N alpha) (ENNReal.ofReal t) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let e : ℝ := (alpha - (N : ℝ)) * t
  let c : ℝ := (rieszConstant N alpha) ^ t
  let f : ℝ → ℝ := (Ici 1).indicator (fun y => c * y ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by dsimp [e]; nlinarith [hfar]
  have htail : IntegrableOn (fun y : ℝ => y ^ ((N : ℝ) - 1 + e)) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one)
  have hscalar : Integrable ((Ici 1).indicator
      (fun y : ℝ => c * y ^ ((N : ℝ) - 1 + e))) volume := by
    have hscaled : IntegrableOn (fun y : ℝ => c * y ^ ((N : ℝ) - 1 + e))
        (Ici 1) volume := htail.const_mul c
    exact hscaled.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun y : ℝ => y ^ (N - 1) * f y) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hy1 : y ∈ Ici (1 : ℝ)
    · simp only [f, indicator_of_mem hy1]
      rw [← Real.rpow_natCast y (N - 1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add (mem_Ioi.mp hy)]
      ring
    · simp [f, indicator_of_notMem hy1]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  have hp : Integrable (fun x : Space N => ‖rieszFarKernel N alpha x‖ ^ t)
      (lebesgue N) := by
    apply hradial.congr
    filter_upwards [] with x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hx1 : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hn : ‖x‖ ∉ Ici (1 : ℝ) := not_le.mpr hx1
      simp [f, hn, rieszFarKernel, hx, Real.zero_rpow ht.ne']
    · have hx1 : 1 ≤ ‖x‖ := by
        have : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact le_of_not_gt this
      have hn : ‖x‖ ∈ Ici (1 : ℝ) := hx1
      have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
      simp only [f, indicator_of_mem hn, rieszFarKernel,
        indicator_of_mem hxc, norm_rieszKernel_rpow ha haN, c, e]
  apply (integrable_norm_rpow_iff (rieszFarKernel_measurable N alpha).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal ht.le] using hp

private theorem power_between_bound {a s q : ℝ} (ha : 0 ≤ a) (hs : 2 ≤ s)
    (hsq : s ≤ q) : a ^ s ≤ a ^ 2 + a ^ q := by
  by_cases ha1 : a ≤ 1
  · have hpow := Real.rpow_le_rpow_of_exponent_ge' ha ha1 (by norm_num : (0 : ℝ) ≤ 2) hs
    rw [Real.rpow_two] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg ha q))
  · have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge ha1)) hsq
    exact hpow.trans (le_add_of_nonneg_left (sq_nonneg a))

theorem AdmissibleFunction.absPow_integrable_between {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    Integrable (absPow s u) (lebesgue params.N) := by
  have hmeas : AEStronglyMeasurable (absPow s u) (lebesgue params.N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ s) (lebesgue params.N)
    simpa only [Real.norm_eq_abs] using
      (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const s).aestronglyMeasurable
  apply (hu.massL2_integrable.add (hu.localLq_integrable hp.q_pos)).mono' hmeas
  exact Filter.Eventually.of_forall (fun x => by
    rw [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact power_between_bound (abs_nonneg (u x)) hs hsq)

theorem AdmissibleFunction.density_memLp {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible) {r : ℝ}
    (hr : 0 < r) (hlo : 2 ≤ params.p * r) (hhi : params.p * r ≤ params.q) :
    MemLp (absPow params.p u) (ENNReal.ofReal r) (lebesgue params.N) := by
  have hmeas : AEStronglyMeasurable (absPow params.p u) (lebesgue params.N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ params.p) (lebesgue params.N)
    simpa only [Real.norm_eq_abs] using
      (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const params.p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).1
  have hi := hu.absPow_integrable_between hp hlo hhi
  apply hi.congr
  filter_upwards [] with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (u x))]

/-- Choose opposite sides of the critical density exponent inside the original L2/Lq range. -/
theorem Parameters.IsAdmissible.exists_split_exponents {params : Parameters}
    (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        2 ≤ params.p * rn ∧ params.p * rn ≤ params.q ∧
        ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        2 ≤ params.p * rf ∧ params.p * rf ≤ params.q ∧
        (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) := by
  let crit : ℝ := 2 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha)
  have hc1 : 1 < crit := by
    dsimp [crit]
    apply (lt_div_iff₀ hp.N_add_alpha_pos).2
    linarith [hp.alpha_lt_N]
  have hc2 : crit < 2 := by
    dsimp [crit]
    apply (div_lt_iff₀ hp.N_add_alpha_pos).2
    linarith [hp.alpha_pos]
  have hclo : 2 / params.p < crit := by
    dsimp [crit]
    apply (div_lt_div_iff₀ hp.p_pos hp.N_add_alpha_pos).2
    have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
    nlinarith [hbase]
  have hchi : crit < params.q / params.p := by
    have hbase := (div_lt_iff₀ hp.N_add_alpha_pos).1 hp.2.2.2.2
    dsimp [crit]
    apply (div_lt_div_iff₀ hp.N_add_alpha_pos hp.p_pos).2
    nlinarith [hbase]
  obtain ⟨rf, hfl, hfc⟩ := exists_between (max_lt hc1 hclo)
  obtain ⟨rn, hnc, hnu⟩ := exists_between (lt_min hc2 hchi)
  have hf1 : 1 < rf := lt_of_le_of_lt (le_max_left _ _) hfl
  have hf2 : rf < 2 := hfc.trans hc2
  have hn1 : 1 < rn := hc1.trans hnc
  have hn2 : rn < 2 := lt_of_lt_of_le hnu (min_le_left _ _)
  have hfrlo : 2 / params.p < rf := lt_of_le_of_lt (le_max_right _ _) hfl
  have hnrlo : 2 / params.p < rn := hclo.trans hnc
  have hfrhi : rf < params.q / params.p := hfc.trans hchi
  have hnrhi : rn < params.q / params.p := lt_of_lt_of_le hnu (min_le_right _ _)
  have hplo_f : 2 ≤ params.p * rf := by
    have := (div_lt_iff₀ hp.p_pos).1 hfrlo
    nlinarith
  have hplo_n : 2 ≤ params.p * rn := by
    have := (div_lt_iff₀ hp.p_pos).1 hnrlo
    nlinarith
  have hphi_f : params.p * rf ≤ params.q := by
    have := (lt_div_iff₀ hp.p_pos).1 hfrhi
    nlinarith
  have hphi_n : params.p * rn ≤ params.q := by
    have := (lt_div_iff₀ hp.p_pos).1 hnrhi
    nlinarith
  let tn : ℝ := rn / (2 * (rn - 1))
  let tf : ℝ := rf / (2 * (rf - 1))
  have hdn : 0 < 2 * (rn - 1) := mul_pos two_pos (sub_pos.mpr hn1)
  have hdf : 0 < 2 * (rf - 1) := mul_pos two_pos (sub_pos.mpr hf1)
  have htn : 1 < tn := by dsimp [tn]; exact (lt_div_iff₀ hdn).2 (by linarith)
  have htf : 1 < tf := by dsimp [tf]; exact (lt_div_iff₀ hdf).2 (by linarith)
  have hbn : 2 / rn + 1 / tn = 2 := by
    dsimp [tn]
    field_simp [ne_of_gt (lt_trans zero_lt_one hn1), (sub_pos.mpr hn1).ne'] <;> ring
  have hbf : 2 / rf + 1 / tf = 2 := by
    dsimp [tf]
    field_simp [ne_of_gt (lt_trans zero_lt_one hf1), (sub_pos.mpr hf1).ne'] <;> ring
  have hn : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) := by
    dsimp [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdn).2
    have hh := (div_lt_iff₀ hp.N_add_alpha_pos).1 hnc
    nlinarith [hh]
  have hf : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf := by
    dsimp [tf]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hdf).2
    have hh := (lt_div_iff₀ hp.N_add_alpha_pos).1 hfc
    nlinarith [hh]
  exact ⟨rn, rf, tn, tf, ⟨hn1, hn2, htn, hbn, hplo_n, hphi_n, hn⟩,
    ⟨hf1, hf2, htf, hbf, hplo_f, hphi_f, hf⟩⟩

/-- Both Young-consumer input packages follow from the unchanged original assumptions. -/
theorem AdmissibleFunction.exists_riesz_split_memLp {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        MemLp (absPow params.p u) (ENNReal.ofReal rn) (lebesgue params.N) ∧
        MemLp (rieszNearKernel params.N params.alpha) (ENNReal.ofReal tn) (lebesgue params.N)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        MemLp (absPow params.p u) (ENNReal.ofReal rf) (lebesgue params.N) ∧
        MemLp (rieszFarKernel params.N params.alpha) (ENNReal.ofReal tf) (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hp.exists_split_exponents
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  exact ⟨rn, rf, tn, tf,
    ⟨hn1, hn2, htn, hbn, hu.density_memLp hp (lt_trans zero_lt_one hn1) hnlo hnhi,
      rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (lt_trans zero_lt_one htn) hnker⟩,
    ⟨hf1, hf2, htf, hbf, hu.density_memLp hp (lt_trans zero_lt_one hf1) hflo hfhi,
      rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (lt_trans zero_lt_one htf) hfker⟩⟩

end TfcTf000
