import Conjectures.Tfc.Tf010.NewtonCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual original Newton inverse radius

F027 / G2--G4 prerequisite. The inverse is constructed from the actual ray
potential on nonnegative radii. Global continuity, positivity, decay and
strict decrease pay its range and both inverse identities. Genuine continuous
derivatives and their strict negative sign pay the inverse function theorem.
No inverse profile, derivative, or level-radius relation is assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseRadius

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact

def rayPotential (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  potential params u (r • theta.1)

/-- Only the actual positive level range carries claims about this inverse. -/
def inverseRadius (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  Function.invFunOn (rayPotential params u theta) (Ici (0 : ℝ))

/-- Original whole-space density integrability and the weak radial witness
pay actual ray decay. There is no presumed tail in the range construction. -/
theorem ground_ray_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hn : Tendsto (fun r : ℝ => ‖r • theta.1‖) atTop atTop := by
    apply hid.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (TfcTf000.NewtonRepresentation.norm_positive_smul_sphere theta hr).symm
  have hline : Tendsto (fun r : ℝ => r • theta.1) atTop (cocompact (Space params.N)) := by
    simpa only [Metric.cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp hn
  exact (hu.isSolution.potential_tendsto_zero_of_weakRadial hu.isAdmissible w).comp hline

/-- The actual image contains every level in (0,V(0)], by the intermediate
value theorem and the proved zero tail. The chosen inverse has that value. -/
theorem ground_inverseRadius_mem_and_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t ≤ potential params u 0) :
    0 ≤ inverseRadius params u theta t ∧
      rayPotential params u theta (inverseRadius params u theta t) = t := by
  have hsmall : ∀ᶠ b : ℝ in atTop, rayPotential params u theta b < t :=
    (ground_ray_tendsto_zero hu w theta).eventually (Iio_mem_nhds ht)
  obtain ⟨b, hb, hbt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hc : ContinuousOn (rayPotential params u theta) (Icc (0 : ℝ) b) :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousOn
  have hmem : t ∈ Icc (rayPotential params u theta b) (rayPotential params u theta 0) :=
    ⟨hbt.le, by simpa only [rayPotential, zero_smul] using htA⟩
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' hb.le hc hmem
  have hi := Function.invFunOn_pos (f := rayPotential params u theta) (s := Ici (0 : ℝ))
    (b := t) ⟨r, mem_Ici.mpr hr.1, heq⟩
  simpa only [inverseRadius, mem_Ici] using hi

/-- Strict decrease of the actual Newton potential pays the left inverse
on every nonnegative radius, including the center and the support sphere. -/
theorem ground_inverseRadius_left {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 ≤ r) :
    inverseRadius params u theta (rayPotential params u theta r) = r := by
  change Function.invFunOn (fun s : ℝ => potential params u (s • theta.1))
    (Ici (0 : ℝ)) (potential params u (r • theta.1)) = r
  exact (ground_potential_strictAntiOn hu hN ha w theta).injOn.leftInvOn_invFunOn
    (mem_Ici.mpr hr)

/-- Every level strictly below the center has a genuinely positive radius. -/
theorem ground_inverseRadius_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : 0 < t)
    (htA : t < potential params u 0) : 0 < inverseRadius params u theta t := by
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  by_contra hnot
  have hz : inverseRadius params u theta t = 0 := le_antisymm (le_of_not_gt hnot) hi.1
  have heq : potential params u 0 = t := by
    simpa only [hz, rayPotential, zero_smul] using hi.2
  exact (not_le_of_gt htA) heq.le

/-- The constructed inverse radius is strictly inside the ACTUAL compact
support when its level is strictly above the fixed compact boundary level. -/
theorem ground_inverseRadius_lt_support {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params < t)
    (htA : t < potential params u 0) : inverseRadius params u theta t < w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 htA.le
  apply lt_of_not_ge
  intro hRr
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hb.1.le) (mem_Ici.mpr hi.1) hRr
  change rayPotential params u theta (inverseRadius params u theta t) ≤
    potential params u (w.supportRadius • theta.1) at hval
  rw [hi.2, hb.2] at hval
  exact (not_le_of_gt ht) hval

private theorem ground_ray_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    HasStrictDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) r) r := by
  have hd : ∀ᶠ s : ℝ in 𝓝 r,
      HasDerivAt (rayPotential params u theta) (deriv (rayPotential params u theta) s) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
      (mem_Ioi.mp hs)).differentiableAt.hasDerivAt
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr)

/-- The strict inverse function theorem applies to the actual potential and
proved inverse identity; no desired inverse derivative is a premise. -/
theorem ground_inverseRadius_hasStrictDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasStrictDerivAt (inverseRadius params u theta)
      (deriv (rayPotential params u theta) (inverseRadius params u theta t))⁻¹ t := by
  let r := inverseRadius params u theta t
  have hi := ground_inverseRadius_mem_and_right hu w theta ht htA.le
  have hr : 0 < r := ground_inverseRadius_pos hu w theta ht htA
  have hd := ground_ray_hasStrictDerivAt hu hN ha w theta hr
  have hn : deriv (rayPotential params u theta) r < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hr
  have hleft : ∀ᶠ s : ℝ in 𝓝 r,
      inverseRadius params u theta (rayPotential params u theta s) = s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact ground_inverseRadius_left hu hN ha w theta (mem_Ioi.mp hs).le
  have h := hd.to_local_left_inverse hn.ne hleft
  have heq : rayPotential params u theta r = t := hi.2
  rwa [heq] at h

/-- The actual inverse strictly decreases on its complete positive range. -/
theorem ground_inverseRadius_strictAntiOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    StrictAntiOn (inverseRadius params u theta) (Ioc (0 : ℝ) (potential params u 0)) := by
  intro a ha' b hb hab
  have hia := ground_inverseRadius_mem_and_right hu w theta ha'.1 ha'.2
  have hib := ground_inverseRadius_mem_and_right hu w theta hb.1 hb.2
  by_contra hnot
  have horder : inverseRadius params u theta a ≤ inverseRadius params u theta b :=
    le_of_not_gt hnot
  have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
    (mem_Ici.mpr hia.1) (mem_Ici.mpr hib.1) horder
  change rayPotential params u theta (inverseRadius params u theta b) ≤
    rayPotential params u theta (inverseRadius params u theta a) at hval
  rw [hia.2, hib.2] at hval
  exact (not_le_of_gt hab) hval

/-- The actual center level has inverse radius zero. -/
theorem ground_inverseRadius_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    inverseRadius params u theta (potential params u 0) = 0 := by
  simpa only [rayPotential, zero_smul] using
    ground_inverseRadius_left hu hN ha w theta (r := 0) (le_refl 0)

/-- The actual inverse tends to zero as source levels approach the center
from below; no endpoint inverse continuity is supplied as a premise. -/
theorem ground_inverseRadius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro eps heps
  have heV : rayPotential params u theta eps < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta heps
  have hVe : 0 < rayPotential params u theta eps :=
    hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds heV).filter_mono nhdsWithin_le_nhds] with t ht hVt
  have htA : t < potential params u 0 := mem_Iio.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta (hVe.trans hVt) htA.le
  have hr : inverseRadius params u theta t < eps := by
    apply lt_of_not_ge
    intro her
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr heps.le) (mem_Ici.mpr hi.1) her
    change rayPotential params u theta (inverseRadius params u theta t) ≤
      rayPotential params u theta eps at hval
    rw [hi.2] at hval
    exact (not_le_of_gt hVt) hval
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hi.1] using hr

/-- The actual compact boundary level has the actual support radius as inverse. -/
theorem ground_inverseRadius_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseRadius params u theta (compactLevel params) = w.supportRadius := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hl := ground_inverseRadius_left hu hN ha w theta hb.1.le
  change inverseRadius params u theta (potential params u (w.supportRadius • theta.1)) =
    w.supportRadius at hl
  rwa [hb.2] at hl

/-- The actual inverse diverges as positive levels tend to zero. Its compact
exterior values are genuine Newton values, not a second prescribed profile. -/
theorem ground_inverseRadius_tendsto_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  let b : ℝ := max M 1
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right M 1)
  have hVb : 0 < rayPotential params u theta b :=
    hu.isSolution.potential_pos hu.isAdmissible _
  have hAb : rayPotential params u theta b < potential params u 0 :=
    ground_potential_center_gt hu hN ha w theta hb
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hVb).filter_mono nhdsWithin_le_nhds] with t ht htb
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hi := ground_inverseRadius_mem_and_right hu w theta ht0 (htb.trans hAb).le
  have hbr : b < inverseRadius params u theta t := by
    apply lt_of_not_ge
    intro hrb
    have hval := (ground_potential_strictAntiOn hu hN ha w theta).antitoneOn
      (mem_Ici.mpr hi.1) (mem_Ici.mpr hb.le) hrb
    change rayPotential params u theta b ≤
      rayPotential params u theta (inverseRadius params u theta t) at hval
    rw [hi.2] at hval
    exact (not_le_of_gt htb) hval
  exact (le_max_left M 1).trans hbr.le

/-- The actual compact inverse tends to the actual support radius at its
lower source level, including the p=2 non-Lipschitz reaction endpoint. -/
theorem ground_inverseRadius_tendsto_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params) (𝓝 w.supportRadius) := by
  have hd := ground_inverseRadius_hasStrictDerivAt hu hN ha w theta
    (ground_compact_level_pos hu w hp2 theta)
    (ground_compact_center_gt_level hu hN ha w hp2 theta)
  simpa only [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] using
    hd.hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end TfcTf000.NewtonInverseRadius
