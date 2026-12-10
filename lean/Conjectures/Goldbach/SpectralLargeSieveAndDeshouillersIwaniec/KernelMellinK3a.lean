import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinL1

/-!
# Complex Gamma integrals for the Mellin transform of D_s (K3, part a)

* `integral_lapF`: int_0^oo t^(a-1) e^(-w t) dt = Gamma(a) w^(-a) for Re a > 0, Re w > 0
  (identity theorem in w from the real case `gamma_rep`).
* `integral_cexp_sub_one` (L1): int_0^oo t^(v-1) (e^(-w t) - 1) dt = Gamma(v) w^(-v) for
  -1 < Re v < 0, Re w > 0 (one integration by parts).
* `integral_min_scaled`: int_0^oo x^(a-1) min(2, c x) dx = c^(-a) minK a (majorant for Fubini).
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- (r z)^p = r^p z^p for r > 0 real. -/
lemma ofReal_mul_cpow' {r : ℝ} (hr : 0 < r) (z p : ℂ) :
    ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p := by
  apply mul_cpow
  rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
  exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

lemma norm_cexp_sub_one_le_min {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ min 2 ‖z‖ := by
  refine le_min ?_ (norm_cexp_sub_one_le hz)
  have h1 : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz
  calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 (by simp)
    _ = 2 := by norm_num

/-! ## Real majorants -/

lemma integrableOn_rpow_exp {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- The constant int_0^oo x^(a-1) min(2, x) dx. -/
def minK (a : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * min 2 x

lemma integrableOn_min {a : ℝ} (ha1 : -1 < a) (ha0 : a < 0) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * min 2 x) (Ioi 0) := by
  have i1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun x : ℝ => x ^ a)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' ha1)
  have i2 : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => 2 * x ^ (a - 1))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
  refine (i1.add i2).integrableOn.mono' (by fun_prop) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun x (hx : 0 < x) => ?_)
  have hp : 0 < x ^ (a - 1) := Real.rpow_pos_of_pos hx _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (le_min (by norm_num) hx.le))]
  simp only [Pi.add_apply]
  rcases le_or_gt x 1 with h | h
  · rw [indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, h⟩),
      indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from fun h' => by simp at h'; linarith), add_zero]
    have e : x ^ (a - 1) * x = x ^ a := by
      rw [Real.rpow_sub_one hx.ne']; field_simp
    calc x ^ (a - 1) * min 2 x ≤ x ^ (a - 1) * x :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
      _ = x ^ a := e
  · rw [indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from fun h' => by linarith [h'.2]),
      indicator_of_mem (show x ∈ Ioi (1 : ℝ) from h), zero_add]
    calc x ^ (a - 1) * min 2 x ≤ x ^ (a - 1) * 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le
      _ = 2 * x ^ (a - 1) := by ring

lemma min_scaled_eq {a c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ (a - 1) * min 2 (c * x) = c ^ (1 - a) * ((c * x) ^ (a - 1) * min 2 (c * x)) := by
  rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc]
  simp

lemma integrableOn_min_scaled {a c : ℝ} (ha1 : -1 < a) (ha0 : a < 0) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * min 2 (c * x)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => x ^ (a - 1) * min 2 x) 0 hc).mpr
    (by rw [mul_zero]; exact integrableOn_min ha1 ha0)
  refine IntegrableOn.congr_fun (h.const_mul (c ^ (1 - a))) (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
  exact (min_scaled_eq hc hx).symm

lemma integral_min_scaled {a c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * min 2 (c * x) = c ^ (-a) * minK a := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => min_scaled_eq (a := a) hc hx),
    integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ (a - 1) * min 2 x) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  rw [h, minK, ← mul_assoc]
  congr 1
  rw [show (1 : ℝ) - a = -a + 1 by ring, Real.rpow_add_one hc.ne']
  field_simp

/-! ## The complex Gamma integral with complex scale -/

/-- The Laplace integrand t^(a-1) e^(-w t). -/
def lapF (a w : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * Complex.exp (-(w * t))

lemma norm_lapF (a w : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖lapF a w t‖ = t ^ (a.re - 1) * Real.exp (-(w.re * t)) := by
  unfold lapF
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

lemma measurable_lapF (a w : ℂ) : Measurable (lapF a w) := by
  unfold lapF
  fun_prop

lemma integrableOn_lapF {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    IntegrableOn (lapF a w) (Ioi 0) := by
  refine (integrableOn_rpow_exp (s := a.re - 1) (by linarith) hw).mono'
    (measurable_lapF a w).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun t (ht : 0 < t) => le_of_eq (norm_lapF a w ht))

lemma hasDerivAt_lapF (a w : ℂ) (t : ℝ) :
    HasDerivAt (fun w => lapF a w t) (-(t : ℂ) * lapF a w t) w := by
  unfold lapF
  have h : HasDerivAt (fun w : ℂ => Complex.exp (-(w * t))) (Complex.exp (-(w * t)) * (-(t : ℂ))) w := by
    have := ((hasDerivAt_id w).mul_const (t : ℂ)).neg.cexp
    simpa using this
  convert h.const_mul ((t : ℂ) ^ (a - 1)) using 1
  ring

lemma lap_differentiableOn {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun w => ∫ t in Ioi (0 : ℝ), lapF a w t) {w : ℂ | 0 < w.re} := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  set δ : ℝ := w0.re / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hmeas' : Measurable (fun t : ℝ => -(t : ℂ) * lapF a w0 t) := by
    unfold lapF; fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w t => lapF a w t) (F' := fun w t => -(t : ℂ) * lapF a w t)
    (bound := fun t => t ^ a.re * Real.exp (-(δ * t)))
    (Metric.ball_mem_nhds w0 hδ0)
    (Eventually.of_forall (fun w => (measurable_lapF a w).aestronglyMeasurable))
    (integrableOn_lapF ha hw0') hmeas'.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t (ht : 0 < t) w hw => by
      have h1 : dist w w0 < δ := hw
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (w - w0)
      rw [sub_re] at h2
      have h3 := neg_abs_le (w.re - w0.re)
      have hwre : δ ≤ w.re := by rw [hδ] at h1 ⊢; linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_lapF a w ht]
      have e : t * t ^ (a.re - 1) = t ^ a.re := by
        rw [Real.rpow_sub_one ht.ne']; field_simp
      rw [← mul_assoc, e]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ht _).le
      exact Real.exp_le_exp.mpr (by nlinarith)))
    (integrableOn_rpow_exp (by linarith) hδ0)
    (Eventually.of_forall (fun t w _ => hasDerivAt_lapF a w t))
  exact key.2.differentiableAt.differentiableWithinAt

/-- int_0^oo t^(a-1) e^(-w t) dt = Gamma(a) w^(-a) for Re a > 0 and Re w > 0. -/
theorem integral_lapF {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), lapF a w t = Complex.Gamma a * w ^ (-a) := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf := (lap_differentiableOn ha).analyticOnNhd hU
  have hg : DifferentiableOn ℂ (fun w : ℂ => Complex.Gamma a * w ^ (-a)) {w : ℂ | 0 < w.re} := by
    intro z hz
    have hz' : z ∈ slitPlane := Or.inl hz
    exact ((hasStrictDerivAt_cpow_const (c := -a) hz').hasDerivAt.differentiableAt.const_mul
      (Complex.Gamma a)).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∫ t in Ioi (0 : ℝ), lapF a z t) = Complex.Gamma a * z ^ (-a) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall (fun r hr => by
          simp only [mem_compl_iff, mem_singleton_iff] at hr ⊢
          exact_mod_cast hr)
    refine ht.frequently ?_
    have hev : ∀ᶠ r in 𝓝[≠] (1 : ℝ), 0 < r :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
    refine (hev.mono (fun r hr => ?_)).frequently
    exact gamma_rep ha hr
  exact hf.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq hw

/-! ## (L1) the Mellin transform of e^(-w t) - 1 on the strip -1 < Re v < 0 -/

lemma norm_cexp_neg_mul_sub_one_le {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-(w * t)) - 1‖ ≤ min 2 (‖w‖ * t) := by
  have hre : (-(w * (t : ℂ))).re ≤ 0 := by
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith
  refine (norm_cexp_sub_one_le_min hre).trans (le_of_eq ?_)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

lemma integrableOn_cexp_sub_one {v w : ℂ} (hv1 : -1 < v.re) (hv0 : v.re < 0) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (v - 1) * (Complex.exp (-(w * t)) - 1)) (Ioi 0) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  refine (integrableOn_min_scaled hv1 hv0 (norm_pos_iff.mpr hw0)).mono' (by fun_prop) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t (ht : 0 < t) => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  exact mul_le_mul_of_nonneg_left (norm_cexp_neg_mul_sub_one_le hw ht.le)
    (Real.rpow_pos_of_pos ht _).le

/-- (L1) int_0^oo t^(v-1) (e^(-w t) - 1) dt = Gamma(v) w^(-v) for -1 < Re v < 0, Re w > 0. -/
theorem integral_cexp_sub_one {v w : ℂ} (hv1 : -1 < v.re) (hv0 : v.re < 0) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (v - 1) * (Complex.exp (-(w * t)) - 1) =
      Complex.Gamma v * w ^ (-v) := by
  have hv : v ≠ 0 := by intro h; rw [h] at hv0; simp at hv0
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ v / v * (Complex.exp (-(w * t)) - 1) with hf
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f ((t : ℂ) ^ (v - 1) * (Complex.exp (-(w * t)) - 1) - w / v * lapF (v + 1) w t) t := by
    intro t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    have h1 := (hasDerivAt_ofReal_cpow_const ht' hv).div_const v
    have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-(w * y)) - 1)
        (Complex.exp (-(w * t)) * (-(w * 1))) t :=
      ((h0.const_mul w).neg.cexp).sub_const 1
    have h3 := h1.mul h2
    convert h3 using 1
    simp only [lapF, add_sub_cancel_right]
    field_simp
    ring
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (v - 1) * (Complex.exp (-(w * t)) - 1) - w / v * lapF (v + 1) w t) (Ioi 0) :=
    (integrableOn_cexp_sub_one hv1 hv0 hw).sub
      ((integrableOn_lapF (by simp; linarith) hw).const_mul (w / v))
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_neg_atTop (y := -v.re) (by linarith)).const_mul (2 / ‖v‖)
    rw [mul_zero, neg_neg] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hf]
    simp only
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hb := (norm_cexp_neg_mul_sub_one_le hw ht.le).trans (min_le_left _ _)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc t ^ v.re / ‖v‖ * ‖Complex.exp (-(w * t)) - 1‖ ≤ t ^ v.re / ‖v‖ * 2 :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 / ‖v‖ * t ^ v.re := by ring
  have hf0 : f 0 = 0 := by
    rw [hf]; simp [Complex.zero_cpow hv]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0]
    have hc := Real.continuousAt_rpow_const 0 (v.re + 1) (Or.inr (by linarith))
    have hlim : Tendsto (fun t : ℝ => ‖w‖ / ‖v‖ * t ^ (v.re + 1)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))).const_mul (‖w‖ / ‖v‖)
      rwa [Real.zero_rpow (by linarith), mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rcases ht.lt_or_eq with ht | ht
    · rw [hf]
      simp only
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht]
      have hb := (norm_cexp_neg_mul_sub_one_le hw ht.le).trans (min_le_right _ _)
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have e : t ^ (v.re + 1) = t ^ v.re * t := Real.rpow_add_one ht.ne' _
      calc t ^ v.re / ‖v‖ * ‖Complex.exp (-(w * t)) - 1‖ ≤ t ^ v.re / ‖v‖ * (‖w‖ * t) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ‖w‖ / ‖v‖ * t ^ (v.re + 1) := by rw [e]; ring
    · rw [← ht, hf0, norm_zero, Real.zero_rpow (by linarith), mul_zero]
  have hIBP := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  rw [hf0, sub_zero, integral_sub (integrableOn_cexp_sub_one hv1 hv0 hw)
    ((integrableOn_lapF (by simp; linarith) hw).const_mul (w / v)), integral_const_mul,
    integral_lapF (by simp; linarith) hw, sub_eq_zero] at hIBP
  rw [hIBP, Complex.Gamma_add_one v hv, neg_add, Complex.cpow_add _ _ hw0, Complex.cpow_neg_one]
  field_simp

end

end DISoft
