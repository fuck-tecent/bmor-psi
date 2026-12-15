import Mathlib
import Conjectures.Goldbach.BealFourBox.B000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Profile.LogHaar
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal
def logHaar : Measure ℝ := volume.map exp
variable {a b : ℝ}
lemma exp_measurableEmbedding : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective
lemma logHaar_apply (s : Set ℝ) : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply _ _
lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, 0 < r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos
lemma logHaar_withDensity :
    logHaar = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_deriv_eq_volume_image_of_monotoneOn (hs.inter measurableSet_Ioi)
      (f := log) (f' := fun r => r⁻¹)]
  · rw [logHaar_apply]; congr 1
    ext x
    constructor
    · intro hx; exact ⟨exp x, ⟨hx, exp_pos _⟩, log_exp x⟩
    · rintro ⟨y, ⟨hy,hy'⟩, rfl⟩; rwa [mem_preimage, exp_log hy']
  · intro x hx; exact (hasDerivAt_log (ne_of_gt hx.2)).hasDerivWithinAt
  · intro x hx y _ h; exact Real.log_le_log hx.2 h
lemma logHaar_ac : logHaar ≪ volume := by
  rw [logHaar_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
instance : NullSingletonClass logHaar where
  measure_singleton _ := logHaar_ac (measure_singleton _)
instance : SigmaFinite logHaar :=
  exp_measurableEmbedding.sigmaFinite_map
lemma logHaar_Ioc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioc a b) = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Ioc a b = Ioc (log a) (log b) from by
    ext x; rw [mem_preimage, mem_Ioc, mem_Ioc, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb],
    volume_Ioc]
lemma logHaar_Icc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Icc a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioc_ae_eq_Icc.symm, logHaar_Ioc ha hb]
lemma logHaar_Ico (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ico a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ico_ae_eq_Icc, logHaar_Icc ha hb]
lemma logHaar_Ioo (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioo a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioo_ae_eq_Ioc, logHaar_Ioc ha hb]
lemma logHaar_real_Ioc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioc a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]
lemma logHaar_real_Icc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Icc a b) = log b - log a := by
  rw [Measure.real, logHaar_Icc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]
lemma logHaar_real_Ico (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ico a b) = log b - log a := by
  rw [Measure.real, logHaar_Ico ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]
lemma logHaar_real_Ioo (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioo a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioo ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]
lemma logHaar_mul (ha : 0 < a) :
    MeasurePreserving (fun r => a * r) logHaar logHaar := by
  have m := (measurePreserving_add_left volume (log a))
  refine ⟨by fun_prop, ?_⟩
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (fun r => a * r) ∘ exp = exp ∘ (fun x => log a + x) from by
      ext x; simp only [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]
lemma logHaar_inv : MeasurePreserving Inv.inv logHaar logHaar := by
  refine ⟨measurable_inv, ?_⟩
  rw [logHaar, Measure.map_map measurable_inv continuous_exp.measurable,
    show Inv.inv ∘ exp = exp ∘ Neg.neg from by
      ext x; simp only [Function.comp_apply, exp_neg],
    ← Measure.map_map continuous_exp.measurable measurable_neg,
    Measure.map_neg_eq_self]
lemma mul_me (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)
lemma logHaar_preimage_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) ⁻¹' s) = logHaar s := by
  rw [← (mul_me ha).map_apply, (logHaar_mul ha).map_eq]
lemma logHaar_image_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) '' s) = logHaar s := by
  rw [← logHaar_preimage_mul ha, preimage_image_eq _ (mul_me ha).injective]
lemma logHaar_integral_mul (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ r, f (a * r) ∂logHaar = ∫ r, f r ∂logHaar :=
  (logHaar_mul ha).integral_comp (mul_me ha) _
lemma logHaar_integrable_mul (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun r => f (a * r)) logHaar ↔ Integrable f logHaar :=
  (logHaar_mul ha).integrable_comp_emb (mul_me ha)
lemma logHaar_integrableOn_Ioi_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ioi a) logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [IntegrableOn, Function.comp_def, ← exp_neg] using integrableOn_exp_neg_Ioi (log a)
lemma logHaar_integral_Ioi_inv (ha : 0 < a) :
    ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [exp_neg, exp_log ha] using integral_exp_neg_Ioi (log a)
lemma logHaar_integrableOn_Ici_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ici a) logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha
lemma logHaar_integral_Icc_inv (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, r⁻¹ ∂logHaar = a⁻¹ - b⁻¹ := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (logHaar_integrableOn_Ioi_inv ha) (Ioi_subset_Ioi hab),
    logHaar_integral_Ioi_inv ha, logHaar_integral_Ioi_inv (ha.trans_le hab)]
end OAI.NumberTheory.Beal.Profile
end
end
end

-- OAI.NumberTheory.Beal.Profile.Radial
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal
structure Radial (a : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  le ⦃r : ℝ⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r : ℝ, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = a
structure Window (a : ℝ) (f : ℝ → ℝ) : Prop extends Radial a f where
  far : ∀ᶠ r in atTop, f r = a
structure IsBand (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  lower : ∃ a : ℝ, 0 < a ∧ s ⊆ Ici a
  upper : ∃ b : ℝ, s ⊆ Iic b
variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
lemma Radial.const (a : ℝ) : Radial a (fun _ => a) :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, Eventually.of_forall (fun _ => rfl)⟩
lemma Window.const (a : ℝ) : Window a (fun _ => a) :=
  ⟨.const _, Eventually.of_forall (fun _ => rfl)⟩
lemma Radial.lower (hf : Radial a f) :
    ∃ l : ℝ, 0 < l ∧ ∀ r, 0 < r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ hp hq => h ⟨hp, hq⟩⟩
lemma Radial.of_le (hf : Radial a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Radial a g := by
  refine ⟨hg, hl, ?_, ?_⟩
  · obtain ⟨M, h⟩ := hf.bdd
    exact ⟨_, fun r hr => (hu r hr).trans (h r hr)⟩
  · filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    exact ((hu r hr).trans_eq he).antisymm (hl r hr)
lemma Window.of_le (hf : Window a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Window a g := by
  refine ⟨hf.toRadial.of_le hg hl hu, ?_⟩
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact ((hu r hr).trans_eq he).antisymm (hl r hr)
lemma Radial.map₂ (hf : Radial a f) (hg : Radial b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hm.comp (hf.measurable.prodMk hg.measurable), fun _ hr => h (hf.le hr) (hg.le hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨_, fun r hr => h (hM r hr) (hN r hr)⟩
  · filter_upwards [hf.near, hg.near] with r he he'
    exact congrArg₂ φ he he'
lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hf.toRadial.map₂ hg.toRadial hm h, ?_⟩
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'
lemma Radial.sup₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max
lemma Radial.sup (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg
lemma Radial.inf₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min
lemma Radial.inf (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg
lemma Window.sup₂ (hf : Window a f) (hg : Window b g) :
    Window (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max
lemma Window.sup (hf : Window a f) (hg : Window a g) :
    Window a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg
lemma Window.inf₂ (hf : Window a f) (hg : Window b g) :
    Window (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min
lemma Window.inf (hf : Window a f) (hg : Window a g) :
    Window a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg
lemma Radial.raise (hf : Radial a f) (h : a ≤ b) :
    Radial b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Radial.const b).sup₂ hf
lemma Radial.add (hf : Radial a f) (hg : Radial b g) :
    Radial (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add
lemma Radial.shift (hf : Radial a f) (t : ℝ) :
    Radial (a + t) (fun r => f r + t) :=
  hf.add (.const _)
lemma Radial.const_mul (hf : Radial a f) (ht : 0 ≤ t) :
    Radial (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)
lemma Radial.tilt (hf : Radial a f) (ht : 0 ≤ t) :
    Radial a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))
lemma Window.raise (hf : Window a f) (h : a ≤ b) :
    Window b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Window.const b).sup₂ hf
lemma Window.add (hf : Window a f) (hg : Window b g) :
    Window (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add
lemma Window.shift (hf : Window a f) (t : ℝ) :
    Window (a + t) (fun r => f r + t) :=
  hf.add (.const _)
lemma Window.const_mul (hf : Window a f) (ht : 0 ≤ t) :
    Window (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)
lemma Window.tilt (hf : Window a f) (ht : 0 ≤ t) :
    Window a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))
lemma Radial.dilate (hf : Radial a f) (ht : 0 < t) :
    Radial a (fun r => f (t * r)) := by
  refine ⟨hf.measurable.comp (by fun_prop), fun _ hr => hf.le (mul_pos ht hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨_, fun _ hr => hM _ (mul_pos ht hr)⟩
  · have h : Tendsto (fun r => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa only [id_eq, mul_zero] using (@tendsto_id ℝ (𝓝 0)).const_mul t
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr
    exact h.eventually hf.near
lemma Window.dilate (hf : Window a f) (ht : 0 < t) :
    Window a (fun r => f (t * r)) :=
  ⟨hf.toRadial.dilate ht,
    (tendsto_id.const_mul_atTop ht).eventually hf.far⟩
lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)
open Classical in
def rise (a t : ℝ) (s : Set ℝ) (r : ℝ) : ℝ :=
  if r ∈ s then max a t else a
lemma radial_rise (a t : ℝ) (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) : Radial a (rise a t s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, ?_, ⟨max a t, ?_⟩, ?_⟩
  · intro r _; unfold rise; split <;> simp
  · intro r _; unfold rise; split <;> simp
  · filter_upwards [h] with r hr using ite_eq_right hr
lemma rise_of_mem (a t : ℝ) {r : ℝ} (h : r ∈ s) : rise a t s r = max a t :=
  ite_eq_left h
lemma rise_of_notMem (a t : ℝ) {r : ℝ} (h : r ∉ s) : rise a t s r = a :=
  ite_eq_right h
lemma integral_rise {μ : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂μ = μ.real s * (max a t - a) := by
  have e : (fun r => rise a t s r - a) = s.indicator (fun _ => max a t - a) := by
    classical
    ext r; by_cases h : r ∈ s
    · rw [rise_of_mem _ _ h, indicator_of_mem h]
    · rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]
lemma IsBand.pos (h : IsBand s) {r : ℝ} (hr : r ∈ s) : 0 < r := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  exact hl.trans_le (hl' hr)
lemma IsBand.compactRange (h : IsBand s) :
    ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Icc l u := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt (max l u)
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  exact ⟨l, v, hl, hv₁, fun _ hr => ⟨hl' hr, (hu hr).trans hv₂.le⟩⟩
lemma IsBand.mass_lt_top (h : IsBand s) : logHaar s < ∞ := by
  obtain ⟨l, u, hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [logHaar_Icc hl (hl.trans hlu)]
  exact ENNReal.ofReal_lt_top
lemma IsBand.subset {s' : Set ℝ} (h : IsBand s) (hs : s' ⊆ s)
    (hm : MeasurableSet s') : IsBand s' := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  exact ⟨hm, ⟨l, hl, hs.trans hl'⟩, ⟨u, hs.trans hu⟩⟩
lemma isBand_Icc (ha : 0 < a) (b : ℝ) : IsBand (Icc a b) :=
  ⟨measurableSet_Icc, ⟨a, ha, fun _ h => h.1⟩, ⟨b, fun _ h => h.2⟩⟩
lemma isBand_Ico (ha : 0 < a) (b : ℝ) : IsBand (Ico a b) :=
  (isBand_Icc ha b).subset Ico_subset_Icc_self measurableSet_Ico
lemma IsBand.empty : IsBand (∅ : Set ℝ) :=
  (isBand_Icc one_pos 1).subset (empty_subset _) (by simp)
lemma IsBand.near (h : IsBand s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with r hr
  exact fun hr' => not_lt.mpr (hl' hr') hr
lemma IsBand.far (h : IsBand s) : ∀ᶠ r in atTop, r ∉ s := by
  obtain ⟨u, hu⟩ := h.upper
  filter_upwards [eventually_gt_atTop u] with r hr
  exact fun hr' => not_lt.mpr (hu hr') hr
lemma IsBand.union {s' : Set ℝ} (h : IsBand s) (h' : IsBand s') :
    IsBand (s ∪ s') := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨l', hl', hls'⟩ := h'.lower
  obtain ⟨u, hus⟩ := h.upper
  obtain ⟨u', hus'⟩ := h'.upper
  refine ⟨h.measurable.union h'.measurable, ⟨min l l', lt_min hl hl', ?_⟩, ⟨max u u', ?_⟩⟩
  · rintro _ (hr | hr)
    · exact mem_Ici.mpr <| (min_le_left _ _).trans (mem_Ici.mp (hls hr))
    · exact mem_Ici.mpr <| (min_le_right _ _).trans (mem_Ici.mp (hls' hr))
  · rintro _ (hr | hr)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus hr)) (le_max_left _ _)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus' hr)) (le_max_right _ _)
lemma IsBand.dilate (h : IsBand s) (ht : 0 < t) :
    IsBand ((fun r => t * r) ⁻¹' s) := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨u, hus⟩ := h.upper
  exact ⟨h.measurable.preimage (by fun_prop), ⟨l / t, div_pos hl ht,
    fun _ h => (div_le_iff₀' ht).mpr (hls h)⟩, ⟨u / t, fun _ h => (le_div_iff₀' ht).mpr (hus h)⟩⟩
lemma IsBand.window_rise (h : IsBand s) (a t : ℝ) : Window a (rise a t s) :=
  ⟨radial_rise a t h.measurable h.near, h.far.mono fun _ hr => rise_of_notMem _ _ hr⟩
lemma IsBand.window (h : IsBand s) (hm : Measurable f)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a)
    (hlo : ∀ r ∈ s, a ≤ f r) (M : ℝ) (hhi : ∀ r ∈ s, f r ≤ M) :
    Window a f := by
  apply (h.window_rise a M).of_le hm
  · intro r hr; by_cases hs : r ∈ s
    · exact hlo r hs
    · rw [hout r hr hs]
  · intro r hr; by_cases hs : r ∈ s
    · rw [rise_of_mem _ _ hs]; exact (hhi r hs).trans (le_max_right ..)
    · rw [hout r hr hs, rise_of_notMem _ _ hs]
lemma Window.band (hf : Window a f) : IsBand {r | 0 < r ∧ f r ≠ a} := by
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨u, h'⟩ := eventually_atTop.mp hf.far
  refine ⟨(measurableSet_Ioi (a := (0 : ℝ))).inter (measurableSet_eq_fun hf.measurable (measurable_const (a := a))).compl,
    ⟨l, hl, fun r hr => ?_⟩, ⟨u, fun r hr => ?_⟩⟩
  · exact mem_Ici.mpr <| le_of_not_gt fun hr' => hr.2 (h r hr.1 hr')
  · exact mem_Iic.mpr <| le_of_not_gt fun hr' => hr.2 (h' r hr'.le)
lemma Radial.integrable_of_support (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hint : Integrable (s.indicator (fun _ => M - a)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne)
  apply hint.mono' (hf.measurable.sub measurable_const).aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hr))]
  by_cases h : r ∈ s
  · rw [indicator_of_mem h]
    exact sub_le_sub_right (hM r hr) a
  · rw [indicator_of_notMem h, hout r hr h, sub_self]
lemma Radial.integrable (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hμ : ∀ l, 0 < l → μ (Ici l) < ∞) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici (hμ l hl)
    fun r hr hlo => h r hr (not_le.mp hlo)
lemma Window.logIntegrable (hf : Window a f) :
    Integrable (fun r => f r - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    fun _ hr hlo => by_contra fun hh => hlo ⟨hr, hh⟩
lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) :
    Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · rw [indicator_of_mem (mem_Ici.mpr hhi)]
    exact hk r hr
end OAI.NumberTheory.Beal.Profile
end
end
end

-- OAI.NumberTheory.Beal.Profile.Band
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Band
open Profile MeasureTheory
variable (I : Band)
lemma isBand : IsBand I := isBand_Ico I.pos _
lemma measurableSet : MeasurableSet (I : Set ℝ) := I.isBand.measurable
lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top
lemma logHaar_real : logHaar.real I = I.len :=
  (logHaar_real_Ico I.pos I.lt.le).trans I.len_eq.symm
lemma integrable_inv :
    IntegrableOn (fun r => r⁻¹) I logHaar :=
  (logHaar_integrableOn_Ici_inv I.pos).mono_set Set.Ico_subset_Ici_self
lemma integral_inv :
    ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, logHaar_integral_Icc_inv I.pos I.lt.le,
    width, one_div, one_div]
def up (a t : ℝ) : ℝ → ℝ := rise a t I
open Classical in
def lid (a t c : ℝ) (r : ℝ) : ℝ :=
  if r ∈ I then max a (t + c / r) else a
variable (a t c : ℝ) {r : ℝ}
lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t :=
  rise_of_mem a t h
lemma up_of_notMem (h : r ∉ I) : I.up a t r = a :=
  rise_of_notMem a t h
lemma window_up : Window a (I.up a t) :=
  I.isBand.window_rise ..
lemma integral_up :
    ∫ r, I.up a t r - a ∂logHaar = I.len * (max a t - a) := by
  rw [up, integral_rise I.measurableSet, logHaar_real]
lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a (t + c / r) :=
  ite_eq_left h
lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a :=
  ite_eq_right h
lemma lid_le (r : ℝ) :
    I.lid a t c r ≤ max a (t + |c| / I.lo) := by
  by_cases h : r ∈ I
  · rw [I.lid_of_mem _ _ _ h]
    exact max_le_max_left _ (by gcongr; exact I.pos; exact le_abs_self c; exact h.1)
  · rw [I.lid_of_notMem _ _ _ h]
    exact le_max_left ..
lemma window_lid : Window a (I.lid a t c) := by
  classical
  refine I.isBand.window ?_ (fun _ _ h => I.lid_of_notMem _ _ _ h) ?_ _
    (fun r _ => I.lid_le _ _ _ _)
  · exact Measurable.ite I.measurableSet
      (measurable_const.max (measurable_const.add (measurable_const.div measurable_id')))
      measurable_const
  · intro r hr
    rw [I.lid_of_mem _ _ _ hr]
    exact le_max_left ..
lemma lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  by_cases h : r ∈ I
  · rw [lid_of_mem _ _ _ _ h, up_of_mem _ _ _ h, zero_div, add_zero]
  · rw [lid_of_notMem _ _ _ _ h, up_of_notMem _ _ _ h]
lemma integral_lid (ht : ∀ r ∈ I, a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * (t - a) + c * I.width := by
  have e : (fun r => I.lid a t c r - a) =
      (I : Set ℝ).indicator (fun r => t - a + c * r⁻¹) := by
    funext r
    by_cases h : r ∈ I
    · rw [lid_of_mem _ _ _ _ h, max_eq_right (ht r h),
        Set.indicator_of_mem (show r ∈ (I : Set ℝ) from h), div_eq_mul_inv, add_sub_right_comm]
    · rw [lid_of_notMem _ _ _ _ h, sub_self,
        Set.indicator_of_notMem (show r ∉ (I : Set ℝ) from h)]
  rw [e, integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  · exact integrableOn_const I.logHaar_lt_top.ne
  · exact I.integrable_inv.const_mul _
end OAI.NumberTheory.Beal.Band
end
end
end

-- OAI.NumberTheory.Beal.Profile.Covers
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
open Set
def Covers (q : ℝ) (s : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s
variable {q a : ℝ} {s s' : Set ℝ}
lemma Covers.mono (h : Covers q s) (hs : s ⊆ s') : Covers q s' := fun r hr =>
  (h r hr).imp fun _ h => hs h
lemma Covers.dilate (h : Covers q s) (ha : 0 < a) :
    Covers q ((fun r => a * r) ⁻¹' s) := fun r hr =>
  (h (a * r) (mul_pos ha hr)).imp fun _ h => mem_preimage.mpr (mul_left_comm a _ r ▸ h)
lemma covers_Ico (hq : 1 < q) (ha : 0 < a) : Covers q (Ico a (q * a)) := by
  intro r hr
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hr ha) hq
  have hq0 := zero_lt_one.trans hq
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  exact ⟨(le_div_iff₀' (zpow_pos hq0 _)).mpr h₁, (div_lt_iff₀' (zpow_pos hq0 _)).mpr h₂⟩
lemma Covers.finite_tail (h : Covers q s) (hq : 1 < q) (hs : IsBand s) :
    ∃ A > 0, ∀ D : ℝ, ∃ N : ℕ, ∀ r ∈ Icc A D, ∃ n < N, r / q ^ n ∈ s := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨l, u, hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt (max u 0)
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  refine ⟨A, hA0, fun D => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / l) hq
  rw [div_lt_iff₀ hl] at hN
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r (hA0.trans_le hr.1)
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : k ≤ 0 := by
    by_contra! hk0
    have hr' : r ≤ q ^ k * r :=
      le_mul_of_one_le_left (hA0.trans_le hr.1).le (one_le_zpow₀ hq.le hk0.le)
    exact (hr'.trans h₂).not_gt (hAu.trans_le hr.1)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine ⟨n, ?_, hk⟩
  rw [le_div_iff₀' (pow_pos hq0 _)] at h₁
  by_contra! hn
  exact hN.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hn) hl.le).trans
    (h₁.trans hr.2))
end OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile Set
lemma OAI.NumberTheory.Beal.Band.covers {q : ℝ} (I : Band) (hq : 1 < q) (h : q * I.lo ≤ I.hi) :
    Covers q I :=
  (covers_Ico hq I.pos).mono (Ico_subset_Ico_right h)
end
end
end

-- OAI.NumberTheory.Beal.Profile.Energy
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
open Cone
def EnergyLe (I J K : Sector) (f g h : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂
variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}
lemma EnergyLe.swap (e : EnergyLe I J K f g h) : EnergyLe J I K g f h := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [add_comm]
  exact e y hy x hx z hz _ _ _ h₂ h₁ hr ((add_comm ..).trans hadd) ((add_comm ..).trans hs)
lemma weight_mono {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le
lemma EnergyLe.mono (e : EnergyLe I J K f g h)
    (hf : ∀ r, 0 < r → f r ≤ f' r) (hg : ∀ r, 0 < r → g r ≤ g' r)
    (hh : ∀ r, 0 < r → h' r ≤ h r) : EnergyLe I J K f' g' h' := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  exact (weight_mono hr.le hh).trans ((e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
    (add_le_add (weight_mono h₁ hf) (weight_mono h₂ hg)))
lemma EnergyLe.sector {I' J' K' : Sector} (e : EnergyLe I J K f g h)
    (hI : I' ≤ I) (hJ : J' ≤ J) (hK : K' ≤ K) : EnergyLe I' J' K' f g h :=
  fun x hx y hy z hz => e x (hI hx) y (hJ hy) z (hK hz)
lemma EnergyLe.const (t : ℝ) : EnergyLe I J K (fun _ => t) (fun _ => t) (fun _ => t) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hadd _
  rw [← add_mul, hadd]
lemma EnergyLe.add (e : EnergyLe I J K f g h) (e' : EnergyLe I J K f' g' h') :
    EnergyLe I J K (fun r => f r + f' r) (fun r => g r + g' r) (fun r => h r + h' r) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [mul_add, mul_add, mul_add, add_add_add_comm]
  exact add_le_add (e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
    (e' x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
lemma EnergyLe.dilate (e : EnergyLe I J K f g h) {t : ℝ} (ht : 0 < t) :
    EnergyLe I J K (fun r => f (t * r)) (fun r => g (t * r)) (fun r => h (t * r)) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) (mul_pos ht hr)
  · rw [← mul_add, hadd]
  · rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, hs]
end OAI.NumberTheory.Beal.Profile
end
end
end

-- OAI.NumberTheory.Beal.Profile.Shape
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
structure Shape where
  X : Type → Type
  [group (R : Type) [CommRing R] : AddCommGroup (X R)]
  D : Type
  [finite : Finite D]
  w : D → ℕ
  pos : ∀ d, 0 < w d
  coord {R : Type} [CommRing R] : X R ≃ (D → R)
  map {R A : Type} [CommRing R] [CommRing A] : (R →+* A) → (X R →+ X A)
  scale {R : Type} [CommRing R] : R → (X R →+ X R)
  coord_map {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (x : X R) (d : D) : coord (map f x) d = f (coord x d)
  coord_scale {R : Type} [CommRing R] (c : R) (x : X R) (d : D) :
    coord (scale c x) d = c ^ w d * coord x d
instance (S : Shape) (R : Type) [CommRing R] : AddCommGroup (S.X R) := S.group R
instance (S : Shape) : Finite S.D := S.finite
namespace Shape
variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)
@[simp] lemma coord_map_apply (f : R →+* A) (x : S.X R) (d : S.D) :
    S.coord (S.map f x) d = f (S.coord x d) := S.coord_map f x d
@[simp] lemma coord_scale_apply (c : R) (x : S.X R) (d : S.D) :
    S.coord (S.scale c x) d = c ^ S.w d * S.coord x d := S.coord_scale c x d
instance [Finite R] : Finite (S.X R) := Finite.of_equiv _ S.coord.symm
lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h
@[simp]
lemma coord_zero (d : S.D) : S.coord (0 : S.X R) d = 0 := by
  simpa [zero_pow (S.pos d).ne'] using S.coord_scale (0 : R) 0 d
@[simp]
lemma scale_one_apply (x : S.X R) : S.scale (1 : R) x = x :=
  S.ext (by simp)
@[simp]
lemma scale_zero_apply (x : S.X R) : S.scale (0 : R) x = 0 :=
  S.ext fun d => by simp [zero_pow (S.pos d).ne']
lemma scale_mul_apply (a b : R) (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) :=
  S.ext (by simp [mul_pow, mul_assoc])
lemma map_scale (f : R →+* A) (a : R) (x : S.X R) :
    S.map f (S.scale a x) = S.scale (f a) (S.map f x) :=
  S.ext (by simp)
abbrev id : Shape where
  X R := R
  group := by intros; infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := (Equiv.funUnique _ _).symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by rw [pow_one]; rfl
structure Unary (m n : ℕ) (S T : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] (c : R) (x : S.X R) :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)
structure Bilin (S T U : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) (y : T.X R) :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f x (T.scale c y) = U.scale c (f x y)
abbrev mul : Bilin id id id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc c x y
  scale_r c x y := mul_left_comm x c y
def Unary.Reflects {m n : ℕ} {S T : Shape} (g : Unary m n S T) : Prop :=
  ∀ i, ∃ j, m * S.w i = n * T.w j ∧
    ∀ {R : Type} [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i
end Shape
end OAI.NumberTheory.Beal.Profile
end
end
end
