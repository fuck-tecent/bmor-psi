import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Layers
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Negative

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

def scaledLayer (k : ℕ) (c a x : ℝ) := a^(k+1)/c * layer k (x/c)

theorem scaledLayer_nonneg (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ scaledLayer k c a x := mul_nonneg (div_nonneg (pow_nonneg ha _) hc.le) (layer_nonneg _ _)

theorem scaledLayer_bounded (k : ℕ) (c a : ℝ) : boundedField (scaledLayer k c a) := by
  refine ⟨measurable_const.mul ((layer_regular k).1.comp (measurable_id.div_const c)),
    |a^(k+1)/c|, fun x ↦ ?_⟩
  rw [scaledLayer, abs_mul, abs_of_nonneg (layer_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((layer_regular _).2 _)

theorem scaledLayer_base {c a R : ℝ} (hc : 0 < c) :
    scaledLayer 0 c a R = if c ≤ R then a/R else 0 := by
  unfold scaledLayer layer
  by_cases hR : c ≤ R
  · rw [ite_eq_left hR, ite_eq_left ((le_div_iff₀ hc).mpr (by simpa using hR))]
    simp only [zero_add, pow_one]
    field_simp
  · rw [ite_eq_right hR, ite_eq_right (by
      intro h
      exact hR (by simpa using (le_div_iff₀ hc).mp h)), mul_zero]

theorem restrict_hard_floor {c R : ℝ} (hc : 0 < c) (hR : c ≤ R) (f : ℝ → ℝ) :
    (∫ x in Ioo 0 R, (Ici c).indicator (fun x ↦ f (R-x)) x) = ∫ t in (0:ℝ)..R-c, f t := by
  have he : Ioo 0 R ∩ Ici c = Ico c R := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨hc.trans_le h.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, he, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_comp_sub_left, sub_self]

theorem scaledLayer_recurrence (k : ℕ) {c a R : ℝ} (hc : 0 < c) :
    R * scaledLayer (k+1) c a R =
      ∫ x in Ioo 0 R, (Ici c).indicator (fun x ↦ a * scaledLayer k c a (R-x)) x := by
  by_cases hR : c ≤ R
  · rw [restrict_hard_floor hc hR (fun t ↦ a * scaledLayer k c a t)]
    have hlarge : 1 ≤ R/c := (le_div_iff₀ hc).mpr (by simpa using hR)
    have hn : R ≠ 0 := (hc.trans_le hR).ne'
    simp only [scaledLayer, layer, ite_eq_left hlarge, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div _ hc.ne', smul_eq_mul, zero_div]
    rw [sub_div, div_self hc.ne', pow_succ a (k+1)]
    field_simp
  · have hs : ∀ x ∈ Ioo 0 R, (Ici c).indicator (fun x ↦ a * scaledLayer k c a (R-x)) x = 0 :=
      fun x hx ↦ Set.indicator_of_notMem (not_le_of_gt (hx.2.trans (lt_of_not_ge hR))) _
    rw [setIntegral_congr_fun measurableSet_Ioo hs]
    have hsmall : R/c < 1 := (div_lt_one hc).mpr (lt_of_not_ge hR)
    simp [scaledLayer, layer, not_le_of_gt hsmall]

theorem listTerm_scaled (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) {R : ℝ} (hR : 0 < R) :
    listTerm k (floorWeight c (ENNReal.ofReal a)) R = ENNReal.ofReal (scaledLayer k c a R) := by
  induction k generalizing R with
  | zero =>
    rw [listTerm_zero hR, scaledLayer_base hc, floorWeight]
    by_cases h : c ≤ R
    · rw [Set.indicator_of_mem (show R ∈ Ici c from h), ite_eq_left h,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
      congr 1
      ring
    · simp [h]
  | succ k ih =>
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp
    rw [listTerm_recurrence _ (floorWeight_measurable _ _) (floorWeight_finite _ ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hR.le, scaledLayer_recurrence k hc]
    let F := (Ici c).indicator (fun x ↦ a * scaledLayer k c a (R-x))
    have hB := scaledLayer_bounded k c a
    obtain ⟨hm,C,hC⟩ := hB
    have hField : boundedField F := by
      refine ⟨(measurable_const.mul (hm.comp (measurable_const.sub measurable_id))).indicator
        measurableSet_Ici, |a| * max C 0, fun x ↦ ?_⟩
      dsimp only [F]
      by_cases hx : x ∈ Ici c
      · rw [Set.indicator_of_mem hx, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hx, abs_zero]
        positivity
    have hpos (x : ℝ) : 0 ≤ F x := Set.indicator_nonneg (fun t _ ↦ mul_nonneg ha (scaledLayer_nonneg _ hc ha _)) x
    rw [ofReal_integral_eq_lintegral_ofReal (hField.integrable _)
      (ae_of_all _ hpos)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [ih (sub_pos.mpr hx.2)]
    by_cases hh : x ∈ Ici c
    · simp only [F, floorWeight, Set.indicator_of_mem hh, ENNReal.ofReal_mul ha]
    · simp only [F, floorWeight, Set.indicator_of_notMem hh, zero_mul, ENNReal.ofReal_zero]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def ratio (a x : ℝ) := cumulative a x / x^a

def rate (a : ℝ) := a * max a 1

def normalizer (a : ℝ) := a * sInf (ratio a '' Ici 1)

theorem ratio_pos {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) : 0 < ratio a x :=
  div_pos (zero_lt_one.trans_le (cumulative_ge_one ha x)) (Real.rpow_pos_of_pos hx _)

theorem ratio_deriv (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (ratio a) ((a/(x*x^a))*(cumulative a (x-1)-cumulative a x)) x := by
  have px : 0 < x := zero_lt_one.trans hx
  have hp : 0 < x^a := Real.rpow_pos_of_pos px _
  have hh := (cumulative_deriv a hx).div
    ((hasDerivAt_id x).rpow_const (p := a) (Or.inl px.ne')) hp.ne'
  convert hh using 1 <;> try rfl
  simp only [id_eq, one_mul, Real.rpow_sub_one px.ne']
  field_simp

theorem ratio_continuous (a : ℝ) : ContinuousOn (ratio a) (Ioi 0) :=
  (cumulative_continuous a).continuousOn.div
    (continuousOn_id.rpow_const (fun _ hx ↦ Or.inl (ne_of_gt hx)))
    (fun _ hx ↦ (Real.rpow_pos_of_pos hx a).ne')

theorem ratio_anti {a : ℝ} (ha : 0 ≤ a) : AntitoneOn (ratio a) (Ici 1) := by
  intro l hl r _ h
  apply segment_anti h ((ratio_continuous _).mono (fun _ hx ↦ zero_lt_one.trans_le (hl.trans hx.1)))
    (fun x hx ↦ ratio_deriv a (hl.trans_lt hx.1))
  intro x hx
  have hp : 0 < x := zero_lt_one.trans (hl.trans_lt hx.1)
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha (mul_nonneg hp.le (Real.rpow_nonneg hp.le _)))
    (sub_nonpos.mpr (cumulative_monotone ha (by linarith)))

theorem power_loss (a : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    1-max a 1/x ≤ ((x-1)/x)^a := by
  have px : 0 < x := by linarith
  have hl : 0 < (x-1)/x := div_pos (by linarith) px
  have hu : (x-1)/x ≤ 1 := (div_le_one px).mpr (by linarith)
  have he : (x-1)/x = 1-1/x := by field_simp
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, ← he]
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge hl hu h)
  · rw [max_eq_left h, he]
    have hb := one_add_mul_self_le_rpow_one_add (s := -(1/x)) (by
      have := (div_le_one px).mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) hx)
      linarith) h
    convert hb using 1
    ring

theorem cumulative_step_lower {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x) :
    (1-max a 1/x)*cumulative a x ≤ cumulative a (x-1) := by
  have px : 0 < x := by linarith
  have py : 0 < x-1 := by linarith
  have hd := ratio_anti ha (show x-1 ∈ Ici 1 by change 1 ≤ x-1; linarith)
    (show x ∈ Ici 1 by change 1 ≤ x; linarith) (by linarith)
  calc
    _ ≤ ((x-1)/x)^a*cumulative a x := mul_le_mul_of_nonneg_right (power_loss a hx)
      (zero_le_one.trans (cumulative_ge_one ha _))
    _ = ratio a x*(x-1)^a := by rw [ratio,Real.div_rpow py.le px.le]; ring
    _ ≤ ratio a (x-1)*(x-1)^a := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg py.le _)
    _ = _ := div_mul_cancel₀ _ (Real.rpow_pos_of_pos py a).ne'

def lowerRatio (a x : ℝ) := ratio a x * Real.exp (-rate a/x)

theorem lowerRatio_deriv (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (lowerRatio a)
      (Real.exp (-rate a/x)*(a/(x*x^a))*
        (cumulative a (x-1)-(1-max a 1/x)*cumulative a x)) x := by
  have px : 0 < x := zero_lt_one.trans hx
  have hp : 0 < x^a := Real.rpow_pos_of_pos px _
  have he := ((hasDerivAt_const x (-rate a)).div (hasDerivAt_id x) px.ne').exp
  have hh := (ratio_deriv a hx).mul he
  convert hh using 1 <;> try rfl
  simp only [Pi.div_apply, ratio, id_eq, zero_mul, mul_one, zero_sub, neg_neg]
  unfold rate
  field_simp
  ring

theorem lowerRatio_mono {a : ℝ} (ha : 0 ≤ a) : MonotoneOn (lowerRatio a) (Ici 2) := by
  intro l hl r _ hr
  have hp (x : ℝ) (hx : x ∈ Icc l r) : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
    (hl.trans hx.1)
  have hc : ContinuousOn (lowerRatio a) (Icc l r) :=
    ((ratio_continuous a).mono (fun x hx ↦ hp x hx)).mul
      ((continuousOn_const.div continuousOn_id (fun x hx ↦ (hp x hx).ne')).rexp)
  apply segment_mono hr hc (fun x hx ↦ lowerRatio_deriv a (by linarith [hx.1, show 2 ≤ l from hl]))
  intro x hx
  have hpx := hp x (Ioo_subset_Icc_self hx)
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg ha (mul_nonneg hpx.le (Real.rpow_nonneg hpx.le _))))
    (sub_nonneg.mpr (cumulative_step_lower ha (hl.trans hx.1.le)))

theorem ratio_inf_le {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) :
    normalizer a ≤ a*ratio a x := by
  apply mul_le_mul_of_nonneg_left _ ha
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨t,ht,rfl⟩
  exact (ratio_pos ha (zero_lt_one.trans_le ht)).le

theorem lowerRatio_le_normalizer {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x) :
    a*lowerRatio a x ≤ normalizer a := by
  have hr : 0 ≤ rate a := mul_nonneg ha (le_trans zero_le_one (le_max_right _ _))
  have he (t : ℝ) (ht : 0 < t) : lowerRatio a t ≤ ratio a t := by
    apply mul_le_of_le_one_right (ratio_pos ha ht).le
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht.le)
  apply mul_le_mul_of_nonneg_left _ ha
  apply le_csInf ⟨ratio a 1, mem_image_of_mem _ (show (1:ℝ) ∈ Ici 1 from Set.mem_Ici.mpr (le_refl 1))⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases le_total t x with hh | hh
  · exact (he x (by linarith)).trans (ratio_anti ha ht (by change 1 ≤ x; linarith) hh)
  · exact (lowerRatio_mono ha hx (hx.trans hh) hh).trans (he t (zero_lt_one.trans_le ht))

theorem normalizer_pos {a : ℝ} (ha : 0 < a) : 0 < normalizer a := by
  exact (mul_pos ha (mul_pos (ratio_pos ha.le (by norm_num : (0:ℝ)<2))
    (Real.exp_pos _))).trans_le (lowerRatio_le_normalizer ha.le (le_refl 2))

theorem ratio_le_exp {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x) :
    a*ratio a x ≤ normalizer a * Real.exp (rate a/x) := by
  have hh := mul_le_mul_of_nonneg_right (lowerRatio_le_normalizer ha hx) (Real.exp_pos (rate a/x)).le
  have he : Real.exp (-rate a/x)*Real.exp (rate a/x) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  simpa only [lowerRatio, mul_assoc, he, mul_one] using hh

end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace AquilaSpline

def hardDensity (c a x : ℝ) := if c ≤ x then a*cumulative a (x/c-1)/x else 0

def qDensity (c a x : ℝ) := -hardDensity c (-a) x

theorem hardDensity_measurable (c a : ℝ) : Measurable (hardDensity c a) :=
  Measurable.ite measurableSet_Ici ((measurable_const.mul
    ((cumulative_continuous a).measurable.comp ((measurable_id.div_const c).sub measurable_const))).div
    measurable_id) measurable_const

theorem hardDensity_eq_sum {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    hardDensity c a x = ∑' k, scaledLayer k c a x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/c)
  have hz (k : ℕ) (hk : k ∉ range (N+1)) : scaledLayer k c a x = 0 := by
    have h : N+1 ≤ k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
    have he : x/c < (k+1 : ℕ) := hN.trans_le (Nat.cast_le.mpr (by omega))
    rw [scaledLayer,layer_vanish k he,mul_zero]
  rw [tsum_eq_sum hz]
  by_cases hh : c ≤ x
  · have hx : 1 ≤ x/c := (le_div_iff₀ hc).mpr (by simpa using hh)
    have hp : 0 < x := hc.trans_le hh
    have he := weighted_layer_sum N a (x/c) hx
    rw [← cumulative_finite a (x/c-1) N (by linarith)] at he
    rw [hardDensity, ite_eq_left hh]
    calc
      _ = c⁻¹ * (a/(x/c)*cumulative a (x/c-1)) := by field_simp
      _ = _ := by
        rw [← he, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold scaledLayer
        ring
  · have hx : x/c < 1 := (div_lt_one hc).mpr (lt_of_not_ge hh)
    rw [hardDensity, ite_eq_right hh]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [scaledLayer, layer_vanish k (hx.trans_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))),mul_zero]

theorem listSum_hard {c a x : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hx : 0 < x) :
    listSum (floorWeight c (ENNReal.ofReal a)) x = ENNReal.ofReal (hardDensity c a x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/c)
  have hs : Summable (fun k ↦ scaledLayer k c a x) := by
    apply summable_of_ne_finset_zero (s := range N)
    intro k hk
    have h : N ≤ k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
    rw [scaledLayer, layer_vanish k (hN.trans_le (Nat.cast_le.mpr (by omega))),mul_zero]
  rw [listSum, hardDensity_eq_sum hc, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ scaledLayer_nonneg k hc ha x) hs]
  exact tsum_congr (fun k ↦ listTerm_scaled k hc ha hx)

theorem qDensity_eq {c a x : ℝ} (hx : c ≤ x) : qDensity c a x = a*cumulative (-a) (x/c-1)/x := by
  rw [qDensity,hardDensity,ite_eq_left hx]
  ring

theorem qDensity_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (x : ℝ) :
    0 ≤ qDensity c a x := by
  by_cases hx : c ≤ x
  · rw [qDensity_eq hx]
    exact div_nonneg (mul_nonneg ha.le (negative_cumulative_nonneg ha hb _)) (hc.le.trans hx)
  · simp [qDensity,hardDensity,hx]

theorem qDensity_tail_ratio {c a x t : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    (ht : 1 ≤ t) (hx : t ≤ x/c-1) :
    (x/c-1)^a*(x*qDensity c a x) ≤ a*(t^a*cumulative (-a) t) := by
  have hxc : c ≤ x := by simpa using (le_div_iff₀ hc).mp (show (1:ℝ) ≤ x/c by linarith)
  have hx0 := (hc.trans_le hxc).ne'
  rw [qDensity_eq hxc, show x*(a*cumulative (-a) (x/c-1)/x) = a*cumulative (-a) (x/c-1) by field_simp]
  calc
    _ = a*((x/c-1)^a*cumulative (-a) (x/c-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (negative_power_anti ha hb ht hx) ha.le

theorem hardDensity_interval {c : ℝ} (hc : 0 < c) (a l r : ℝ) : IntervalIntegrable (hardDensity c a) volume l r := by
  let f := fun x : ℝ ↦ a*cumulative a (x/c-1)/max c x
  have hf : Continuous f := (continuous_const.mul ((cumulative_continuous a).comp
    ((continuous_id.div_const c).sub continuous_const))).div (continuous_const.max continuous_id)
    (fun x ↦ (hc.trans_le (le_max_left c x)).ne')
  have he : hardDensity c a = (Ici c).indicator f := by
    funext x
    by_cases h : c ≤ x <;> simp [hardDensity,h,f]
  rw [he, intervalIntegrable_iff]
  exact (hf.intervalIntegrable (μ := volume) l r).def'.indicator measurableSet_Ici

theorem cumulative_scale_deriv {c x : ℝ} (hc : 0 < c) (a : ℝ) (hx : c < x) :
    HasDerivAt (fun y : ℝ ↦ cumulative a (y/c)) (hardDensity c a x) x := by
  have h := (cumulative_deriv a ((lt_div_iff₀ hc).mpr (by simpa using hx))).comp x ((hasDerivAt_id x).div_const c)
  convert h using 1 <;> try rfl
  rw [hardDensity,ite_eq_left hx.le]
  simp only [id_eq]
  field_simp

theorem hardDensity_integral {c x : ℝ} (hc : 0 < c) (a : ℝ) (hx : c ≤ x) :
    (∫ t in c..x, hardDensity c a t) = cumulative a (x/c)-1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (((cumulative_continuous _).comp (continuous_id.div_const c)).continuousOn)
    (fun t ht ↦ cumulative_scale_deriv hc a ht.1) (hardDensity_interval hc a c x)
  simpa only [Function.comp_apply, id_eq, div_self hc.ne',cumulative_initial a (le_refl 1)] using h

theorem qDensity_integral {c x : ℝ} (hc : 0 < c) (a : ℝ) (hx : c ≤ x) :
    (∫ t in c..x, qDensity c a t) = 1-cumulative (-a) (x/c) := by
  change (∫ t in c..x, -hardDensity c (-a) t) = _
  rw [intervalIntegral.integral_neg, hardDensity_integral hc _ hx]
  ring

theorem negative_cumulative_tendsto {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    Tendsto (cumulative (-a)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_rpow_neg_atTop ha)
    (Eventually.of_forall (negative_cumulative_nonneg ha hb))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h := negative_power_anti ha hb (le_refl 1) hx
  rw [Real.one_rpow, one_mul, cumulative_initial _ (le_refl 1)] at h
  rw [Real.rpow_neg (zero_le_one.trans hx), ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) a)).mpr (by simpa [mul_comm] using h)

end AquilaSpline

end
end
