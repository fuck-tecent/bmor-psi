import Mathlib
import Conjectures.Tfc.Tf039.P2MassInteractionStrictness
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf004

/- Based on TF021 by @irosphis in the Apache-2.0 Goldbach Proofs project,
   commit b7a38dcd7963b0841cdf18d5c0752a1ca729963d. The height-layer
   comparison has task-local names here. The TF021 problem wrapper is omitted. -/

/- Height coordinates, normalization and the fixed cost comparison.
   Height calculus adapted to densities with a jump from the verified TF005
   height modules, ported from the TFC Apache-2.0 reference library
   (243c7a8980cd5688cb28803d8a461ec88d290945).
   The mass derivative argument needs continuity only at the origin. -/

section
namespace Tf034HighQLayer
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set

structure GoodSlope (k : ℝ → ℝ) : Prop where
  meas : Measurable k
  int : IntegrableOn k (Ioo (0 : ℝ) 1)
  mono : MonotoneOn k (Ioo (0 : ℝ) 1)
  cont : ContinuousOn k (Ioo (0 : ℝ) 1)
  lower : ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s

structure GoodDensity (P : Parameters) (σ : Profile P.N) : Prop where
  dom : DensityDomain P σ
  meas : Measurable σ
  cont : ContinuousAt σ 0
  levels : NullPositiveLevels σ
  nn : ∀ x, 0 ≤ σ x
  top : ∀ x, σ x ≤ σ 0
  radial : ∀ x y, ‖x‖ ≤ ‖y‖ → σ y ≤ σ x
  support : ∃ R : ℝ, 0 < R ∧ (∀ x, R ≤ ‖x‖ → σ x = 0) ∧ ContinuousOn σ (Metric.ball 0 R)

end Tf034HighQLayer
end

section
namespace Tf034HighQLayer

open TfcTf000

private theorem dilation_power {P : Parameters} (hN : 0 < (P.N : ℝ))
    {t : ℝ} (ht : 0 < t) :
    (t ^ P.N) ^ (1 + P.alpha / (P.N : ℝ)) = t ^ ((P.N : ℝ) + P.alpha) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  field_simp

/-- Comparison of the literal Riesz interaction with the spatial dilation of the
ground state having the same local energy as the given nonzero competitor. -/
theorem interaction_le_scaled {P : Parameters} {u w : Profile P.N}
    (hu : IsGroundState P u) (hw : AdmissibleFunction P w) (hw0 : NonzeroAE w) :
    interaction P w ≤ interaction P u *
      (localEnergy P w / localEnergy P u) ^ (1 + P.alpha / (P.N : ℝ)) := by
  have hCu := hu.localEnergy_pos
  have hCw := hw.localEnergy_pos hu.isAdmissible hw0
  have hN := hu.isAdmissible.N_pos_real
  let t := (localEnergy P w / localEnergy P u) ^ ((P.N : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hCw hCu) _
  have tN : t ^ P.N = localEnergy P w / localEnergy P u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow (div_pos hCw hCu).le hN.ne'
  have equal_cost : localEnergy P (dilate t⁻¹ w) = localEnergy P u := by
    rw [localEnergy_dilate P w (inv_pos.mpr ht), inv_pow, tN, inv_div]
    exact div_mul_cancel₀ _ hCw.ne'
  have h := hu.interaction_le_of_localEnergy_eq (hw.dilate (inv_pos.mpr ht))
    (hw0.dilate (inv_pos.mpr ht)) equal_cost
  rw [interaction_dilate P w (inv_pos.mpr ht), Real.inv_rpow ht.le, ← div_eq_inv_mul] at h
  rw [← tN, dilation_power hN ht]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp h

/-- A spatial dilation attains the normalized interaction bound exactly. -/
theorem interaction_dilate_scaled {P : Parameters} {u : Profile P.N}
    (hu : IsGroundState P u) {t : ℝ} (ht : 0 < t) :
    interaction P (dilate t u) = interaction P u *
      (localEnergy P (dilate t u) / localEnergy P u) ^ (1 + P.alpha / (P.N : ℝ)) := by
  rw [localEnergy_dilate P u ht, mul_div_cancel_right₀ _ hu.localEnergy_pos.ne',
    dilation_power hu.isAdmissible.N_pos_real ht, interaction_dilate P u ht, mul_comm]

end Tf034HighQLayer
end

section
namespace Tf034HighQLayer
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set

theorem midpoint_impossible {C D u v w r : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 1 < r)
    (hlt : w < (u+v)/2)
    (hineq : (D*(u/C)^r+D*(v/C)^r)/2 ≤ D*(w/C)^r) : False := by
  have hcv := convexOn_rpow (show 1 ≤ r from hr.le)
  have hx := hcv.2 (show u/C ∈ Ici (0:ℝ) from (div_pos hu hc).le)
    (show v/C ∈ Ici (0:ℝ) from (div_pos hv hc).le)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hx
  have hs := Real.rpow_lt_rpow (div_pos hw hc).le
    (show w/C < 1/2*(u/C)+1/2*(v/C) by
      rw [show 1/2*(u/C)+1/2*(v/C) = ((u+v)/2)/C by ring]
      exact div_lt_div_of_pos_right hlt hc) (zero_lt_one.trans hr)
  have ht := mul_lt_mul_of_pos_left (hs.trans_le hx) hd
  linarith only [ht,hineq]

theorem energy_barrier {P : Parameters} {u v w : Profile P.N} (hu : IsGroundState P u)
    (hv : IsGroundState P v) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : AdmissibleFunction P w) (hw0 : NonzeroAE w)
    (hc : localEnergy P w < (localEnergy P (dilate s u)+localEnergy P (dilate t v))/2)
    (hd : (interaction P (dilate s u)+interaction P (dilate t v))/2 ≤ interaction P w) : False := by
  have hh := hd.trans (interaction_le_scaled hu hw hw0)
  rw [interaction_dilate_scaled hu hs, interaction_dilate_scaled hv ht,
    ← hu.common_localEnergy hv, ← hu.common_interaction hv] at hh
  exact midpoint_impossible hu.localEnergy_pos
    (hu.isPohozaevCompetitor.interaction_pos hu.isAdmissible)
    ((hu.isPohozaevCompetitor.1.dilate hs).localEnergy_pos hu.isAdmissible
      (hu.isPohozaevCompetitor.2.1.dilate hs))
    ((hv.isPohozaevCompetitor.1.dilate ht).localEnergy_pos hv.isAdmissible
      (hv.isPohozaevCompetitor.2.1.dilate ht))
    (hw.localEnergy_pos hu.isAdmissible hw0)
    (lt_add_of_pos_right _ (div_pos hu.isAdmissible.2.1 hu.isAdmissible.N_pos_real))
    hc hh
end Tf034HighQLayer
end

section
namespace Tf034HighQLayer

open TfcTf000 MeasureTheory MeasureTheory.Measure

/-- Positive spatial dilations of two ground states can have the same density
only when the scales agree. Their common positive quadratic mass fixes the scale. -/
theorem eq_of_scaled_density {P : Parameters} {u v : Profile P.N}
    (hu : IsGroundState P u) (hv : IsGroundState P v) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : ∀ᵐ x ∂lebesgue P.N, |dilate s u x| ^ P.p = |dilate t v x| ^ P.p) :
    u =ᵐ[lebesgue P.N] v := by
  have nonneg {w : Profile P.N} (hw : IsGroundState P w) {r : ℝ} (hr : 0 < r) :
      ∀ᵐ x ∂lebesgue P.N, 0 ≤ dilate r w x := by
    have H : ∀ᵐ x ∂(volume : Measure (Space P.N)), 0 ≤ w x := hw.isSolution.2.1
    change ∀ᵐ x ∂(volume : Measure (Space P.N)), 0 ≤ w (r⁻¹ • x)
    exact (quasiMeasurePreserving_smul (volume : Measure (Space P.N)) (inv_ne_zero hr.ne')).ae
      (p := fun y => 0 ≤ w y) H
  have eq : dilate s u =ᵐ[lebesgue P.N] dilate t v := by
    filter_upwards [he, nonneg hu hs, nonneg hv ht] with x h up vp
    rw [abs_of_nonneg up, abs_of_nonneg vp] at h
    exact (Real.rpow_left_inj up vp hu.isAdmissible.p_pos.ne').mp h
  have mass := massL2_congr_ae eq
  have pos := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  rw [massL2_dilate u hs, massL2_dilate v ht, ← hu.common_massL2 hv] at mass
  have eqpow := mul_right_cancel₀ pos.ne' mass
  have st : s = t := (Real.rpow_left_inj hs.le ht.le hu.isAdmissible.N_pos_real.ne').mp
    (by simpa only [Real.rpow_natCast] using eqpow)
  subst t
  have eqv : ∀ᵐ x ∂(volume : Measure (Space P.N)), dilate s u x = dilate s v x := eq
  have undo := (quasiMeasurePreserving_smul (volume : Measure (Space P.N)) hs.ne').ae
    (p := fun y => dilate s u y = dilate s v y) eqv
  filter_upwards [undo] with x hx
  simpa only [dilate, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using hx

end Tf034HighQLayer
end

section
-- The clipped-mass and height calculations adapt Tf005.P2MassHeightBasics,
-- Derivative, Inverse, Primitive, Slopes, SlopeContinuity and Layers.
-- Continuity at the origin gives positive superlevel measure. Measurability
-- suffices for the indicator integrals, even at a jump of the density.
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology
namespace Tf034HighQLayer.Jump

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem heightMass_strictMonoOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : ContinuousAt sigma 0) :
    StrictMonoOn (heightMass sigma) (Icc 0 (sigma 0)) := by
  let : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  intro a ha b hb hab
  have hint := (clippedDensity_integrable hsigma hb.1).sub (clippedDensity_integrable hsigma ha.1)
  have hdiffcont : ContinuousAt (fun x => min (sigma x) b - min (sigma x) a) 0 :=
    (hcont.min continuousAt_const).sub (hcont.min continuousAt_const)
  have hdiffnn : 0 ≤ (fun x => min (sigma x) b - min (sigma x) a) := by
    intro x
    exact sub_nonneg.mpr (min_le_min_left (sigma x) hab.le)
  have hdiff0 : min (sigma 0) b - min (sigma 0) a ≠ 0 := by
    rw [min_eq_right hb.2, min_eq_right ha.2]
    exact (sub_pos.mpr hab).ne'
  have hpos := (integral_pos_iff_support_of_nonneg hdiffnn hint).2
    ((lebesgue N).measure_pos_of_mem_nhds (x := (0 : Space N)) (s := Function.support _)
      (hdiffcont (isOpen_ne.mem_nhds hdiff0)))
  change 0 < ∫ x, clippedDensity sigma b x - clippedDensity sigma a x ∂lebesgue N at hpos
  rw [integral_sub (clippedDensity_integrable hsigma hb.1)
    (clippedDensity_integrable hsigma ha.1)] at hpos
  exact sub_pos.mp hpos

theorem heightMass_surjOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (_hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    SurjOn (heightMass sigma) (Icc 0 (sigma 0)) (Icc 0 1) := by
  have hc : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
    (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
  have hiv := intermediate_value_Icc hzero hc
  rw [heightMass_zero hsigma, heightMass_at_upper_bound hsigma
    (Filter.Eventually.of_forall hmax)] at hiv
  exact hiv

theorem height_mem {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    height sigma s ∈ Icc 0 (sigma 0) :=
  Function.invFunOn_mem (Jump.heightMass_surjOn hsigma hcont hzero hmax hs)

theorem heightMass_height {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    heightMass sigma (height sigma s) = s :=
  Function.invFunOn_eq (Jump.heightMass_surjOn hsigma hcont hzero hmax hs)

theorem height_heightMass {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    {h : ℝ} (hh : h ∈ Icc 0 (sigma 0)) : height sigma (heightMass sigma h) = h :=
  (Jump.heightMass_strictMonoOn hsigma.2.1 hcont).injOn.leftInvOn_invFunOn hh

theorem height_strictMonoOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    StrictMonoOn (height sigma) (Icc 0 1) := by
  intro s hs t ht hst
  by_contra! hrev
  have h := (Jump.heightMass_strictMonoOn hsigma.2.1 hcont).monotoneOn
    (Jump.height_mem hsigma hcont hzero hmax ht) (Jump.height_mem hsigma hcont hzero hmax hs) hrev
  rw [Jump.heightMass_height hsigma hcont hzero hmax ht,
    Jump.heightMass_height hsigma hcont hzero hmax hs] at h
  exact (not_le_of_gt hst) h

theorem heightMass_hasDerivAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hmeas : Measurable sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    HasDerivAt (heightMass sigma) ((lebesgue N).real {x | h < sigma x}) h := by
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t x => min (sigma x) t
  let F' : Profile N := {x | h < sigma x}.indicator (fun _ => (1 : ℝ))
  have hS : MeasurableSet S := (measurableSet_lt measurable_const hmeas)
  have hS' : MeasurableSet {x | h < sigma x} := (measurableSet_lt measurable_const hmeas)
  have hSfinite : lebesgue N S < ⊤ := hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hSfinite.ne)
  have hFmeas : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall (fun t => clippedDensity_measurable hsigma.1 t)
  have hFI : Integrable (F h) (lebesgue N) := clippedDensity_integrable hsigma hh.le
  have hF'meas : AEStronglyMeasurable F' (lebesgue N) :=
    aestronglyMeasurable_const.indicator hS'
  have hLip : ∀ᵐ x ∂lebesgue N,
      LipschitzOnWith (Real.nnabs (B x)) (fun t => F t x) (Ioi (h / 2)) := by
    apply Eventually.of_forall
    intro x
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    by_cases hx : x ∈ S
    · have hmin : dist (min (sigma x) t) (min (sigma x) u) ≤ dist t u := by
        simpa using ((LipschitzWith.const (sigma x)).min LipschitzWith.id).dist_le_mul t u
      simpa only [F, B, Set.indicator_of_mem hx, Real.coe_nnabs, abs_one, one_mul] using hmin
    · have hxle : sigma x ≤ h / 2 := le_of_not_gt hx
      have htmin : min (sigma x) t = sigma x := min_eq_left (hxle.trans ht.le)
      have humin : min (sigma x) u = sigma x := min_eq_left (hxle.trans hu.le)
      simp only [F, B, Set.indicator_of_notMem hx, htmin, humin, dist_self,
        Real.coe_nnabs, abs_zero, zero_mul, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hdiff : ∀ᵐ x ∂lebesgue N, HasDerivAt (fun t => F t x) (F' x) h := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · have hout : x ∉ {x | h < sigma x} := not_lt_of_ge hxh.le
      rw [show F' x = 0 by exact Set.indicator_of_notMem hout _]
      apply (hasDerivAt_const h (sigma x)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxh] with t ht
      exact min_eq_left (mem_Ioi.mp ht).le
    · have hin : x ∈ {x | h < sigma x} := hhx
      rw [show F' x = 1 by exact Set.indicator_of_mem hin _]
      apply (hasDerivAt_id h).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hhx] with t ht
      exact min_eq_right (mem_Iio.mp ht).le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := lebesgue N) (F := F) (F' := F') (bound := B)
    (Ioi_mem_nhds (by linarith : h / 2 < h)) hFmeas hFI hF'meas hLip hBI hdiff).2
  have hvalue : (∫ x, F' x ∂lebesgue N) = (lebesgue N).real {x | h < sigma x} :=
    integral_indicator_one hS'
  rw [hvalue] at hd
  exact hd

theorem height_at_zero {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) : height sigma 0 = 0 := by
  have h := Jump.height_heightMass hsigma hcont (show (0 : ℝ) ∈ Icc 0 (sigma 0) from ⟨le_rfl, hzero⟩)
  rw [heightMass_zero hsigma] at h
  exact h

theorem height_at_one {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) : height sigma 1 = sigma 0 := by
  have h := Jump.height_heightMass hsigma hcont (show sigma 0 ∈ Icc 0 (sigma 0) from ⟨hzero, le_rfl⟩)
  rw [heightMass_at_upper_bound hsigma (Filter.Eventually.of_forall hmax)] at h
  exact h

theorem height_mem_open {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    height sigma s ∈ Ioo 0 (sigma 0) := by
  have hmono := Jump.height_strictMonoOn hsigma hcont hzero hmax
  have hlow := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hs.1.le, hs.2.le⟩ hs.1
  have hupp := hmono ⟨hs.1.le, hs.2.le⟩ (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hs.2
  rw [Jump.height_at_zero hsigma hcont hzero] at hlow
  rw [Jump.height_at_one hsigma hcont hzero hmax] at hupp
  exact ⟨hlow, hupp⟩

theorem height_image {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    height sigma '' Icc 0 1 = Icc 0 (sigma 0) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact Jump.height_mem hsigma hcont hzero hmax hs
  · intro h hh
    refine ⟨heightMass sigma h, ?_, Jump.height_heightMass hsigma hcont hh⟩
    exact ⟨heightMass_nonnegative hsigma hh.1, heightMass_le_one hsigma hh.1⟩

theorem height_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (height sigma) s := by
  apply (Jump.height_strictMonoOn hsigma hcont hzero hmax).continuousAt_of_image_mem_nhds
    (Icc_mem_nhds hs.1 hs.2)
  rw [Jump.height_image hsigma hcont hzero hmax]
  have hH := Jump.height_mem_open hsigma hcont hzero hmax hs
  exact Icc_mem_nhds hH.1 hH.2

theorem superlevelVolume_pos {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : ContinuousAt sigma 0)
    {h : ℝ} (hh : 0 < h) (htop : h < sigma 0) :
    0 < (lebesgue N).real {x | h < sigma x} := by
  let : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  have hpos : 0 < lebesgue N {x | h < sigma x} :=
    (lebesgue N).measure_pos_of_mem_nhds (x := (0 : Space N)) (hcont (Ioi_mem_nhds htop))
  exact ENNReal.toReal_pos hpos.ne' (hsigma.measure_gt_lt_top hh).ne

theorem height_hasDerivAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hlevel : lebesgue params.N {x | sigma x = height sigma s} = 0) :
    HasDerivAt (height sigma)
      ((lebesgue params.N).real {x | height sigma s < sigma x})⁻¹ s := by
  have hH := Jump.height_mem_open hsigma hcont hzero hmax hs
  apply HasDerivAt.of_local_left_inverse (Jump.height_continuousAt hsigma hcont hzero hmax hs)
    (Jump.heightMass_hasDerivAt hsigma.2.1 hmeas hH.1 hlevel)
    (Jump.superlevelVolume_pos hsigma.2.1 hcont hH.1 hH.2).ne'
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact Jump.heightMass_height hsigma hcont hzero hmax ht

theorem height_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    ContinuousOn (height sigma) (Icc 0 1) := by
  let : CompactSpace (Icc (0 : ℝ) (sigma 0)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) (sigma 0) ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun h => ⟨heightMass sigma h,
        ⟨heightMass_nonnegative hsigma h.2.1, heightMass_le_one hsigma h.2.1⟩⟩
      invFun := fun s => ⟨height sigma s, Jump.height_mem hsigma hcont hzero hmax s.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact Jump.height_heightMass hsigma hcont h.2
      right_inv := fun s => by
        apply Subtype.ext
        exact Jump.heightMass_height hsigma hcont hzero hmax s.2 }
  have hc : Continuous e := by
    have hcI : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
      (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
    have hcraw := hcI.domRestrict
    exact hcraw.subtype_mk _
  have hi : Continuous e.symm := hc.continuous_symm_of_equiv_compact_to_t2
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_subtype_val.comp hi

theorem height_hasDerivAt_slope {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (height sigma) (heightSlope sigma s) s :=
  Jump.height_hasDerivAt hsigma hcont hmeas hzero hmax hs
    (hlevels _ (Jump.height_mem_open hsigma hcont hzero hmax hs))

theorem heightSlope_intervalIntegrable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntervalIntegrable (heightSlope sigma) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      Jump.height_continuousOn hsigma hcont hzero hmax
  · intro s hs
    simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact Jump.height_hasDerivAt_slope hsigma hcont hmeas hzero hmax hlevels hs
  · intro s _
    exact heightSlope_nonnegative sigma s

theorem heightSlope_primitive {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..t, heightSlope sigma s) = height sigma t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hint : IntervalIntegrable (heightSlope sigma) volume 0 t :=
    (Jump.heightSlope_intervalIntegrable hsigma hcont hmeas hzero hmax hlevels).mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((Jump.height_continuousOn hsigma hcont hzero hmax).mono hsub)
    (fun s hs => Jump.height_hasDerivAt_slope hsigma hcont hmeas hzero hmax hlevels
      ⟨hs.1, hs.2.trans_le ht.2⟩) hint,
    Jump.height_at_zero hsigma hcont hzero, sub_zero]

theorem heightSlope_monotoneOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    MonotoneOn (heightSlope sigma) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hha := Jump.height_mem_open hsigma hcont hzero hmax ha
  have hhb := Jump.height_mem_open hsigma hcont hzero hmax hb
  have hh := (Jump.height_strictMonoOn hsigma hcont hzero hmax).monotoneOn
    ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
  have hsubset : {x | height sigma b < sigma x} ⊆ {x | height sigma a < sigma x} :=
    fun x hx => hh.trans_lt hx
  have hmeasure := measureReal_mono hsubset (hsigma.2.1.measure_gt_lt_top hha.1).ne
  unfold heightSlope
  exact (inv_le_inv₀ (Jump.superlevelVolume_pos hsigma.2.1 hcont hha.1 hha.2)
    (Jump.superlevelVolume_pos hsigma.2.1 hcont hhb.1 hhb.2)).mpr hmeasure

theorem unitSlope_measurable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    Measurable (unitSlope sigma) := by
  have hmono : Monotone ((Ioo (0 : ℝ) 1).domRestrict (heightSlope sigma)) := by
    intro a b hab
    exact Jump.heightSlope_monotoneOn hsigma hcont hzero hmax a.2 b.2 hab
  apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo
  · have hEq : ((Ioo (0 : ℝ) 1).domRestrict (unitSlope sigma)) =
        ((Ioo (0 : ℝ) 1).domRestrict (heightSlope sigma)) := by
      funext s
      simp only [Set.domRestrict, unitSlope, indicator_of_mem s.2]
    rw [hEq]
    exact hmono.measurable
  · have heq : ((Ioo (0 : ℝ) 1)ᶜ).domRestrict (unitSlope sigma) =
        (fun _ : ↥((Ioo (0 : ℝ) 1)ᶜ) => (0 : ℝ)) := by
      funext s
      exact indicator_of_notMem s.2 _
    rw [heq]
    exact measurable_const

theorem unitSlope_integrableOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntegrableOn (unitSlope sigma) (Ioo (0 : ℝ) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mp
      (Jump.heightSlope_intervalIntegrable hsigma hcont hmeas hzero hmax hlevels)
  apply hi.congr
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact (indicator_of_mem hs (heightSlope sigma)).symm

theorem unitSlope_lower_bound {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {R : ℝ} (hR : 0 < R)
    (hsupport : ∀ x, x ∉ Metric.ball (0 : Space params.N) R → sigma x = 0) :
    0 < ((lebesgue params.N).real (Metric.ball (0 : Space params.N) R))⁻¹ ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        ((lebesgue params.N).real (Metric.ball (0 : Space params.N) R))⁻¹ ≤ unitSlope sigma s := by
  have hVR : 0 < (lebesgue params.N).real (Metric.ball (0 : Space params.N) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue params.N) 0 hR).ne'
      measure_ball_lt_top.ne
  refine ⟨inv_pos.mpr hVR, ?_⟩
  intro s hs
  have hh := Jump.height_mem_open hsigma hcont hzero hmax hs
  have hVS := Jump.superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2
  have hsubset : {x | height sigma s < sigma x} ⊆ Metric.ball (0 : Space params.N) R := by
    intro x hx
    by_contra hnot
    change height sigma s < sigma x at hx
    rw [hsupport x hnot] at hx
    exact (not_lt_of_ge hh.1.le) hx
  have hvolume := measureReal_mono (μ := lebesgue params.N) hsubset measure_ball_lt_top.ne
  rw [unitSlope, indicator_of_mem hs]
  unfold heightSlope
  exact (inv_le_inv₀ hVR hVS).mpr hvolume

theorem superlevelVolume_continuousAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hmeas : Measurable sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    ContinuousAt (fun t : ℝ => (lebesgue N).real {x | t < sigma x}) h := by
  classical
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t => {x | t < sigma x}.indicator (fun _ => (1 : ℝ))
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const hmeas)
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hSm).mpr
      (integrableOn_const (hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)).ne)
  have hFm : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall fun t =>
      aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const hmeas)
  have hbound : ∀ᶠ t in 𝓝 h, ∀ᵐ x ∂lebesgue N, ‖F t x‖ ≤ B x := by
    filter_upwards [eventually_gt_nhds (by linarith : h / 2 < h)] with t ht
    exact Eventually.of_forall fun x => by
      by_cases hx : t < sigma x
      · have hSx : x ∈ S := ht.trans hx
        have hxmem : x ∈ {x : Space N | t < sigma x} := hx
        simp only [F, B, indicator_of_mem hxmem, indicator_of_mem hSx, norm_one, le_refl]
      · have hxout : x ∉ {x : Space N | t < sigma x} := hx
        rw [show F t x = 0 from indicator_of_notMem hxout _]
        simpa only [norm_zero] using
          (show 0 ≤ B x from indicator_nonneg (fun _ _ => zero_le_one) x)
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hc : ∀ᵐ x ∂lebesgue N, ContinuousAt (fun t => F t x) h := by
    filter_upwards [hne] with x hx
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => F h x) h).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · filter_upwards [eventually_gt_nhds hxh] with t ht
      have htout : x ∉ {x | t < sigma x} := not_lt.mpr ht.le
      have hhout : x ∉ {x | h < sigma x} := not_lt.mpr hxh.le
      simp only [F, indicator_of_notMem htout, indicator_of_notMem hhout]
    · filter_upwards [eventually_lt_nhds hhx] with t ht
      have htmem : x ∈ {x : Space N | t < sigma x} := ht
      have hhmem : x ∈ {x : Space N | h < sigma x} := hhx
      simp only [F, indicator_of_mem htmem, indicator_of_mem hhmem]
  have hdct := continuousAt_of_dominated hFm hbound hBI hc
  have heq : (fun t => ∫ x, F t x ∂lebesgue N) =
      (fun t => (lebesgue N).real {x | t < sigma x}) := by
    funext t
    exact integral_indicator_one (measurableSet_lt measurable_const hmeas)
  rwa [heq] at hdct

theorem heightSlope_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (heightSlope sigma) s := by
  have hh := Jump.height_mem_open hsigma hcont hzero hmax hs
  have hV := Jump.superlevelVolume_continuousAt hsigma.2.1 hmeas hh.1 (hlevels _ hh)
  exact (hV.comp (Jump.height_continuousAt hsigma hcont hzero hmax hs)).inv₀
    (Jump.superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2).ne'

theorem unitSlope_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    ContinuousOn (unitSlope sigma) (Ioo (0 : ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (Jump.heightSlope_continuousAt hsigma hcont hmeas hzero hmax hlevels hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha
  exact indicator_of_mem ha _

theorem height_lt_point_iff {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {x : Space params.N} (hx : 0 ≤ sigma x) :
    height sigma s < sigma x ↔ s < heightMass sigma (sigma x) := by
  have hxH : sigma x ∈ Icc 0 (sigma 0) := ⟨hx, hmax x⟩
  have hxS : heightMass sigma (sigma x) ∈ Icc 0 1 :=
    ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  constructor
  · intro hlt
    have h := (Jump.heightMass_strictMonoOn hsigma.2.1 hcont)
      (Jump.height_mem hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩) hxH hlt
    rwa [Jump.heightMass_height hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩] at h
  · intro hlt
    have h := (Jump.height_strictMonoOn hsigma hcont hzero hmax) ⟨hs.1.le, hs.2.le⟩ hxS hlt
    rwa [Jump.height_heightMass hsigma hcont hxH] at h

theorem heightLayerDensity_eq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : ContinuousAt sigma 0) (hmeas : Measurable sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) (x : Space params.N) (hx : 0 ≤ sigma x) :
    heightLayerDensity sigma x = sigma x := by
  let t := heightMass sigma (sigma x)
  have ht : t ∈ Icc 0 1 := ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  unfold heightLayerDensity
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (Iio t).indicator (heightSlope sigma) s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have heq := Jump.height_lt_point_iff hsigma hcont hzero hmax hs hx
      simp only [Set.indicator, mem_Iio, heq, t]
    _ = ∫ s in Ioo (0 : ℝ) t, heightSlope sigma s := by
      rw [setIntegral_indicator measurableSet_Iio]
      have hsets : Ioo (0 : ℝ) 1 ∩ Iio t = Ioo (0 : ℝ) t := by
        ext s
        simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        constructor
        · rintro ⟨⟨hs0, _⟩, hst⟩
          exact ⟨hs0, hst⟩
        · intro hs
          exact ⟨⟨hs.1, hs.2.trans_le ht.2⟩, hs.2⟩
      rw [hsets]
    _ = ∫ s in (0 : ℝ)..t, heightSlope sigma s := by
      rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ht.1]
    _ = height sigma t := Jump.heightSlope_primitive hsigma hcont hmeas hzero hmax hlevels ht
    _ = sigma x := Jump.height_heightMass hsigma hcont ⟨hx, hmax x⟩

theorem goodSlope_unitSlope {params : Parameters} {sigma : Profile params.N}
    (hdom : DensityDomain params sigma) (hcont : ContinuousAt sigma 0)
    (hmeas : Measurable sigma) (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ ‖x‖ → sigma x = 0) : GoodSlope (unitSlope sigma) := by
  have hlower := Jump.unitSlope_lower_bound hdom hcont hzero hmax hR
    (fun x hx => hsupp x (by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx))
  refine ⟨Jump.unitSlope_measurable hdom hcont hzero hmax,
    Jump.unitSlope_integrableOn hdom hcont hmeas hzero hmax hlevels, ?_,
    Jump.unitSlope_continuousOn hdom hcont hmeas hzero hmax hlevels, _, hlower.1, hlower.2⟩
  intro a ha b hb hab
  rw [unitSlope, indicator_of_mem ha, indicator_of_mem hb]
  exact Jump.heightSlope_monotoneOn hdom hcont hzero hmax ha hb hab

end Tf034HighQLayer.Jump
namespace Tf034HighQLayer

theorem good_unitSlope {P : Parameters} {σ : Profile P.N} (hs : GoodDensity P σ) :
    GoodSlope (unitSlope σ) := by
  obtain ⟨R, hR, hsupp, _⟩ := hs.support
  exact Jump.goodSlope_unitSlope hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels hR hsupp

end Tf034HighQLayer
end
end

section
noncomputable section
open MeasureTheory Set Filter TfcTf000 TfcTf000.P2Mass
open scoped Topology

namespace Tf034HighQLayer

theorem jump_superlevel_ball {N : ℕ} {σ : Profile N} {R h : ℝ}
    (hN : 1 ≤ N) (hinside : ContinuousOn σ (Metric.ball (0 : Space N) R))
    (hout : ∀ x, R ≤ ‖x‖ → σ x = 0)
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → σ y ≤ σ x)
    (hh0 : 0 < h) (hh : h < σ 0) :
    ∃ r : ℝ, 0 < r ∧ {x | h < σ x} = Metric.ball (0 : Space N) r := by
  let e := ReflectionCenter.axis (⟨0, hN⟩ : Fin N)
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm _
  have her (t : ℝ) (ht : 0 ≤ t) : ‖t • e‖ = t := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  let U := {x : Space N | h < σ x}
  have hin {x} (hx : x ∈ U) : ‖x‖ < R := by
    by_contra! hle
    change h < σ x at hx
    rw [hout x hle] at hx
    exact hh0.asymm hx
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : x ∈ Metric.ball (0 : Space N) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin hx
    exact (hinside.continuousAt (Metric.isOpen_ball.mem_nhds hx'))
      (isOpen_Ioi.mem_nhds hx)
  let S := (fun t : ℝ => t • e) ⁻¹' U
  have hS : IsOpen S := hopen.preimage (continuous_id.smul continuous_const)
  have hzero : (0 : ℝ) ∈ S := by
    change h < σ (0 • e)
    simpa using hh
  have hb : BddAbove S := by
    refine ⟨R, fun t ht => ?_⟩
    have hlt := hin ht
    change ‖t • e‖ < R at hlt
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at hlt
    exact (le_abs_self t).trans hlt.le
  have hslt {t : ℝ} (ht : t ∈ S) : t < sSup S := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
    have hmem : t + ε / 2 ∈ Metric.ball t ε := by
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (show 0 ≤ ε / 2 by linarith)]
      linarith
    exact (lt_csSup_iff hb ⟨0, hzero⟩).mpr ⟨_, hsub hmem, by linarith⟩
  refine ⟨sSup S, hslt hzero, ?_⟩
  ext x
  simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hx
    apply hslt
    change h < σ (‖x‖ • e)
    apply hx.trans_le
    exact hanti _ _ (her ‖x‖ (norm_nonneg x)).le
  · intro hx
    obtain ⟨t, ht, hxt⟩ := (lt_csSup_iff hb ⟨0, hzero⟩).mp hx
    change h < σ (t • e) at ht
    apply ht.trans_le
    apply hanti
    rw [her t ((norm_nonneg x).trans hxt.le)]
    exact hxt.le

theorem layer_rep {P : Parameters} (hN : 1 ≤ P.N) {σ : Profile P.N}
    (hs : GoodDensity P σ) :
    GoodSlope (unitSlope σ) ∧ layerCurve P.N (unitSlope σ) =ᵐ[lebesgue P.N] σ := by
  refine ⟨good_unitSlope hs, Filter.Eventually.of_forall (fun x => ?_)⟩
  obtain ⟨R, _, hout, hinside⟩ := hs.support
  calc
    layerCurve P.N (unitSlope σ) x = heightLayerDensity σ x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hmem
      have hh := Jump.height_mem_open hs.dom hs.cont (hs.nn 0) hs.top hmem
      obtain ⟨r, hr, hset⟩ := jump_superlevel_ball hN hinside hout hs.radial hh.1 hh.2
      have hm : (lebesgue P.N).real (Metric.ball 0 r) = (heightSlope σ s)⁻¹ := by
        rw [← hset]
        simp only [heightSlope, inv_inv]
      have hpos : 0 < heightSlope σ s := by
        rw [heightSlope, hset, ball_real_mass hr]
        exact inv_pos.mpr (mul_pos (pow_pos hr _) (unitBallMass_pos _))
      have hradius := ballRadius_eq_of_ball_mass hN hpos hr hm
      have hx : height σ s < σ x ↔ ‖x‖ < ballRadius P.N (heightSlope σ s) := by
        rw [hradius]
        exact (Set.ext_iff.mp hset x).trans (by simp only [Metric.mem_ball, dist_zero_right])
      simp only [ballLayer, unitSlope, indicator_of_mem hmem, ← hx]
    _ = σ x := Jump.heightLayerDensity_eq hs.dom hs.cont hs.meas (hs.nn 0) hs.top hs.levels
      x (hs.nn x)

end Tf034HighQLayer
end
end

section
namespace Tf034HighQLayer
open TfcTf000 TfcTf000.P2Mass MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem energy_interaction_of_density {P : Parameters} (hp : P.p ≠ 0)
    {σ w : Profile P.N} (hσ : ∀ᵐ x ∂lebesgue P.N, σ x = |w x| ^ P.p) :
    localEnergy P w = (∫ x, (σ x)^(2/P.p) ∂lebesgue P.N)/2 +
      (∫ x, (σ x)^(P.q/P.p) ∂lebesgue P.N)/P.q ∧
    interaction P w = densityInteraction P σ := by
  have hpow (r : ℝ) : ∀ᵐ x ∂lebesgue P.N, |w x| ^ r = (σ x) ^ (r/P.p) := by
    filter_upwards [hσ] with x hx
    rw [hx,← Real.rpow_mul (abs_nonneg _),show P.p * (r / P.p) = r by field_simp]
  have h2 : massL2 w = (∫ x, (σ x)^(2/P.p) ∂lebesgue P.N) := by
    apply integral_congr_ae
    filter_upwards [hpow 2] with x hx
    simpa only [Real.rpow_two] using hx
  have hq : localLq P.q w = (∫ x, (σ x)^(P.q/P.p) ∂lebesgue P.N) :=
    integral_congr_ae (hpow P.q)
  refine ⟨by rw [localEnergy,h2,hq],?_⟩
  have hpot (x : Space P.N) : potential P w x = densityPotential P σ x := by
    apply integral_congr_ae
    filter_upwards [hσ] with y hy
    rw [absPow,hy]
  apply integral_congr_ae
  filter_upwards [hσ] with x hx
  rw [hpot,absPow,hx,mul_comm]

end
end Tf034HighQLayer
end
