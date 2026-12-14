import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Kernels

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace AquilaSpline

theorem qDensity_mass {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    Integrable (qDensity c a) ∧ (∫ x, qDensity c a x) = 1 := by
  let G := fun x : ℝ ↦ -cumulative (-a) (x/c)
  have hcont : Continuous G := ((cumulative_continuous _).comp (continuous_id.div_const c)).neg
  have hd (x : ℝ) (hx : x ∈ Ioi c) : HasDerivAt G (qDensity c a x) x :=
    (cumulative_scale_deriv hc (-a) hx).neg
  have hl : Tendsto G atTop (𝓝 0) := by
    simpa only [G,Function.comp_apply,id_eq,neg_zero] using ((negative_cumulative_tendsto ha hb).comp (tendsto_id.atTop_div_const hc)).neg
  have hn (x : ℝ) (_ : x ∈ Ioi c) := qDensity_nonneg hc ha hb x
  have hI := integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hd hn hl
  have he := integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hd hn hl
  have hz (x : ℝ) (hx : x ∉ Ici c) : qDensity c a x = 0 := by
    simp [qDensity,hardDensity,show ¬ c ≤ x from hx]
  refine ⟨(integrableOn_iff_integrable_of_support_subset (s := Ici c) (fun x hx ↦
    by by_contra h; exact hx (hz x h))).mp (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hI), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Ici_eq_integral_Ioi,he]
  simp [G,div_self hc.ne',cumulative_initial (-a) (le_refl 1)]

theorem qDensity_tail {c a r : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (hr : c ≤ r) :
    (∫ t in Ioi r, qDensity c a t) = cumulative (-a) (r/c) := by
  have hI := (qDensity_mass hc ha hb).1
  have he := integral_add_compl measurableSet_Ioi (f := qDensity c a) hI (s := Ioi r)
  have hz (x : ℝ) (hx : x ∉ Ici c) : qDensity c a x = 0 := by
    simp [qDensity,hardDensity,show ¬ c ≤ x from hx]
  have cut : (∫ x in Iic r, qDensity c a x) = ∫ x in c..r, qDensity c a x := by
    have heq (x : ℝ) : qDensity c a x = (Ici c).indicator (qDensity c a) x := by
      by_cases h : x ∈ Ici c <;> simp [h,hz]
    have hh := setIntegral_congr_fun (μ := volume) (f := qDensity c a) (g := (Ici c).indicator (qDensity c a))
      (s := Iic r) measurableSet_Iic (fun x _ ↦ heq x)
    rw [hh,setIntegral_indicator measurableSet_Ici, Iic_inter_Ici, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hr]
  rw [compl_Ioi,cut,qDensity_integral hc a hr,(qDensity_mass hc ha hb).2] at he
  linarith

theorem qDensity_le {c a x : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (hx : c ≤ x) :
    qDensity c a x ≤ a/x := by
  have h := negative_cumulative_anti ha hb
    (show min 1 (x/c-1) ≤ x/c-1 from min_le_right _ _)
  rw [cumulative_initial _ (min_le_left _ _)] at h
  rw [qDensity_eq hx]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le h) (hc.le.trans hx)

theorem hardDensity_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ hardDensity c a x := by
  rw [hardDensity_eq_sum hc]
  exact tsum_nonneg (scaledLayer_nonneg · hc ha x)

theorem hardDensity_uniform {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ) :
    hardDensity c a x ≤ a/c := by
  by_cases hx : c ≤ x
  · have px : 0 < x := hc.trans_le hx
    have hh : 1 ≤ x/c := (le_div_iff₀ hc).mpr (by simpa using hx)
    suffices h : cumulative a (x/c-1) ≤ x/c by
      rw [hardDensity,ite_eq_left hx]
      apply (div_le_iff₀ px).mpr
      calc
        _ ≤ a*(x/c) := mul_le_mul_of_nonneg_left h ha
        _ = _ := by ring
    by_cases ht : 1 ≤ x/c-1
    · have hp : 0 < x/c-1 := zero_lt_one.trans_le ht
      have h := ratio_anti ha (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr ht) ht
      simp only [ratio,Real.one_rpow,div_one,cumulative_initial a (le_refl 1)] at h
      have hu := (div_le_one (Real.rpow_pos_of_pos hp _)).mp h
      have hp' := Real.rpow_le_rpow_of_exponent_le ht hb
      rw [Real.rpow_one] at hp'
      linarith
    · rw [cumulative_initial _ (le_of_not_ge ht)]
      exact hh
  · simp only [hardDensity,ite_eq_right hx]
    exact div_nonneg ha hc.le

def principal (a c x : ℝ) := c^(-a)*x^(a-1)

theorem power_scale {a c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    (x/c-1)^a/x = principal a c x*(1-c/x)^a := by
  have px : 0 < x := hc.trans_le hx
  have hr : 0 ≤ 1-c/x := sub_nonneg.mpr ((div_le_one px).mpr hx)
  have he : x/c-1 = (x/c)*(1-c/x) := by field_simp
  rw [he, Real.mul_rpow (div_nonneg px.le hc.le) hr, Real.div_rpow px.le hc.le, principal,
    Real.rpow_neg hc.le,Real.rpow_sub_one px.ne']
  ring

theorem hardDensity_local {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hx : 3*c ≤ x) :
    normalizer a * principal a c x * (1-c/x)^a ≤ hardDensity c a x ∧
    hardDensity c a x ≤ normalizer a * principal a c x * (1-c/x)^a * Real.exp (rate a*c/(x-c)) := by
  have px : 0 < x := by linarith
  have hxc : c ≤ x := by linarith
  have ht : 2 ≤ x/c-1 := by have := (le_div_iff₀ hc).mpr hx; linarith
  have pt : 0 < x/c-1 := by linarith
  have he : hardDensity c a x = (a*ratio a (x/c-1))*((x/c-1)^a/x) := by
    rw [hardDensity,ite_eq_left hxc,ratio]
    have hpow := (Real.rpow_pos_of_pos pt a).ne'
    calc
      _ = a*((cumulative a (x/c-1)/(x/c-1)^a)*(x/c-1)^a)/x := by rw [div_mul_cancel₀ _ hpow]
      _ = _ := by ring
  have hrate : rate a/(x/c-1) = rate a*c/(x-c) := by field_simp
  have hr : 0 ≤ (x/c-1)^a/x := div_nonneg (Real.rpow_nonneg pt.le _) px.le
  obtain ⟨h₁,h₂⟩ := And.intro (mul_le_mul_of_nonneg_right (ratio_inf_le ha (by linarith : 1 ≤ x/c-1)) hr)
    (mul_le_mul_of_nonneg_right (ratio_le_exp ha ht) hr)
  rw [← he, power_scale hc hxc] at h₁
  rw [← he, power_scale hc hxc, hrate] at h₂
  constructor
  · simpa [mul_assoc] using h₁
  · convert h₂ using 1
    ring

end AquilaSpline
