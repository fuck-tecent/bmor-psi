import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux1

/-!
Helpers for the MAIN TERM family, part 2: the Mellin transform of the weight,
`mellin wt s = Γ(s) Efun(s)` for `Re s > 0`, its holomorphy, and the Mellin inversion for
`Fw x = x wt x`.
-/

namespace GouB2

open MeasureTheory Set Filter
open scoped Topology

/-- The complex Laplace transform of `t^(s-1)`: `∫_0^∞ t^(s-1) e^(-c t) dt = Γ(s) c^(-s)`,
`Re s > 0`, `Re c > 0` (holomorphic continuation in `c` from the real case). -/
theorem mt_gamma_laplace {s c : ℂ} (hs : 0 < s.re) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)) =
      Complex.Gamma s * c ^ (-s) := by
  let F := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t))
  let D := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)) * (-(t : ℂ))
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := Complex.continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hnorm (w : ℂ) (t : ℝ) (ht : 0 < t) : ‖F w t‖ = t ^ (s.re - 1) * Real.exp (-(w.re * t)) := by
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hmeas (w : ℂ) : Measurable (F w) := by dsimp [F]; fun_prop
  have hgi : ∀ (r : ℝ) (b : ℝ), -1 < r → 0 < b →
      IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-(b * t))) (Ioi 0) := by
    intro r b hr hb
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := b) hr one_pos hb
    simpa only [Real.rpow_one, neg_mul] using h
  have hInt (w : ℂ) (hw : 0 < w.re) : IntegrableOn (F w) (Ioi 0) := by
    apply (hgi (s.re - 1) w.re (by linarith) hw).mono' (hmeas w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [hnorm w t ht]
  have hAnal : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi 0, F w t) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw' : 0 < w.re := hw
    have hm := (Complex.continuous_re.isOpen_preimage (Ioi (w.re / 2)) isOpen_Ioi).mem_nhds
      (show w.re / 2 < w.re by linarith)
    have hd (w : ℂ) (t : ℝ) : HasDerivAt (fun v => F v t) (D w t) w := by
      simpa [F, D, mul_assoc] using
        ((((hasDerivAt_id w).mul_const (t : ℂ)).neg.cexp).const_mul ((t : ℂ) ^ (s - 1)))
    have hDb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ u ∈ {v : ℂ | w.re / 2 < v.re},
        ‖D u t‖ ≤ t ^ s.re * Real.exp (-(w.re / 2 * t)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht u hu
      change ‖F u t * -(t : ℂ)‖ ≤ _
      rw [norm_mul, hnorm u t ht, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hu) ht.le))
      have hpow : t ^ (s.re - 1) * t = t ^ s.re := by
        rw [← Real.rpow_add_one ht.ne']; ring_nf
      calc t ^ (s.re - 1) * Real.exp (-(u.re * t)) * t
          = t ^ s.re * Real.exp (-(u.re * t)) := by rw [← hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.le _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hm
      (Eventually.of_forall (fun v => (hmeas v).aestronglyMeasurable)) (hInt w hw')
      (show AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) by dsimp [D]; fun_prop)
      hDb (hgi s.re (w.re / 2) (by linarith) (half_pos hw'))
      (Eventually.of_forall (fun t u _ => hd u t))).2.differentiableAt.differentiableWithinAt
  have hRight : AnalyticOnNhd ℂ (fun w : ℂ => Complex.Gamma s * w ^ (-s)) U := by
    intro w hw
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (Or.inl hw))
  have hreal {v : ℝ} (hv : 0 < v) :
      (∫ t in Ioi (0 : ℝ), F (v : ℂ) t) = Complex.Gamma s * (v : ℂ) ^ (-s) := by
    dsimp only [F]
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hv, one_div,
      Complex.inv_cpow_ofReal_nonneg hv.le, Complex.cpow_neg, mul_comm]
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), (∫ t in Ioi (0 : ℝ), F w t) =
      Complex.Gamma s * w ^ (-s) := by
    have hreal' : ∃ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v :=
      (show ∀ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v from
        nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)).frequently
    rw [frequently_iff_seq_forall] at hreal' ⊢
    obtain ⟨v, hv, h⟩ := hreal'
    refine ⟨fun n => (v n : ℂ), ?_, fun n => hreal (h n)⟩
    rw [tendsto_nhdsWithin_iff] at hv ⊢
    exact ⟨by simpa using Filter.tendsto_ofReal_iff.mpr hv.1, by simpa using hv.2⟩
  exact hAnal.eqOn_of_preconnected_of_frequently_eq hRight
    (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ U by simp [U]) hfreq hc

theorem mt_rpow_exp_integrable (r b : ℝ) (hr : -1 < r) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := b) hr one_pos hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem mt_continuous_wt : Continuous wt := by
  unfold wt
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by unfold cxi; fun_prop) _ _

theorem mt_wt_top : wt =O[atTop] fun t => Real.exp (-20 * t) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 20) (Eventually.of_forall fun t => ?_)
  refine ((wt_props_aux.2 t).trans (le_of_eq ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

theorem mt_wt_bot : wt =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 20) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  refine (wt_props_aux.2 t).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

theorem mt_wt_loc : LocallyIntegrableOn wt (Ioi 0) :=
  mt_continuous_wt.continuousOn.locallyIntegrableOn measurableSet_Ioi

theorem mt_mellin_wt_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin wt) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (a := 20) (b := 0) (by norm_num) mt_wt_loc
    mt_wt_top mt_wt_bot hs

theorem mt_mellinConv_wt {s : ℂ} (hs : 0 < s.re) : MellinConvergent wt s :=
  mellinConvergent_of_isBigO_rpow_exp (a := 20) (b := 0) (by norm_num) mt_wt_loc
    mt_wt_top mt_wt_bot hs

/-- `Γ(s) Efun(s)` is the Mellin transform of the weight. -/
theorem mt_mellin_wt {s : ℂ} (hs : 0 < s.re) : mellin wt s = Complex.Gamma s * Efun s := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hInt : Integrable (Function.uncurry fun (t : ℝ) (ξ : ℝ) =>
      (t : ℂ) ^ (s - 1) * (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (t : ℂ)))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    have hg1 : Integrable (fun t : ℝ => Real.exp 20 * (t ^ (s.re - 1) * Real.exp (-(20 * t))))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (mt_rpow_exp_integrable (s.re - 1) 20 (by linarith) (by norm_num)).const_mul _
    have hg2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      (continuous_const.integrableOn_Icc (a := (-1 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
    refine (hg1.mul_prod hg2).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold cxi
      fun_prop
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      obtain ⟨ht, hξ⟩ := hp
      have ht0 : 0 < p.1 := ht
      have hξ1 : |p.2| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
      show ‖(p.1 : ℂ) ^ (s - 1) * (((1 - |p.2| : ℝ) : ℂ) *
        Complex.exp (cxi p.2 * (1 - (p.1 : ℂ))))‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have e1 : (1 - (p.1 : ℂ)) = ((1 - p.1 : ℝ) : ℂ) := by push_cast; ring
      rw [e1, norm_exp_cxi_mul]
      have h1 : ‖((1 - |p.2| : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [abs_nonneg p.2]
      have e2 : Real.exp (20 * (1 - p.1)) = Real.exp 20 * Real.exp (-(20 * p.1)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e2, Complex.sub_re, Complex.one_re]
      have hp1 : 0 ≤ p.1 ^ (s.re - 1) := Real.rpow_nonneg ht0.le _
      calc p.1 ^ (s.re - 1) * (‖((1 - |p.2| : ℝ) : ℂ)‖ *
            (Real.exp 20 * Real.exp (-(20 * p.1))))
          ≤ p.1 ^ (s.re - 1) * (1 * (Real.exp 20 * Real.exp (-(20 * p.1)))) := by
            gcongr
        _ = Real.exp 20 * (p.1 ^ (s.re - 1) * Real.exp (-(20 * p.1))) * 1 := by ring
  unfold mellin wt Efun
  simp_rw [intervalIntegral.integral_of_le hle, smul_eq_mul]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hInt]
  refine setIntegral_congr_fun measurableSet_Ioc (fun ξ _ => ?_)
  have e : ∀ t : ℝ, (t : ℂ) ^ (s - 1) * (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (t : ℂ)))) =
      (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ)) *
        ((t : ℂ) ^ (s - 1) * Complex.exp (-(cxi ξ * t))) := by
    intro t
    rw [show cxi ξ * (1 - (t : ℂ)) = cxi ξ + -(cxi ξ * t) by ring, Complex.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, mt_gamma_laplace hs (by rw [mt_cxi_re]; norm_num)]
  ring

theorem mt_Fw_eq : Fw = fun t : ℝ => (t : ℂ) ^ (1 : ℂ) • wt t := by
  funext t
  simp [Fw, Complex.cpow_one]

theorem mt_mellin_Fw (s : ℂ) : mellin Fw s = mellin wt (s + 1) := by
  rw [mt_Fw_eq, mellin_cpow_smul]

theorem mt_continuous_Fw : Continuous Fw := by
  unfold Fw
  exact Complex.continuous_ofReal.mul mt_continuous_wt

end GouB2
