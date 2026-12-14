import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf028.NewtonCenter
import Conjectures.Tfc.Tf028.NewtonCompact
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original Newton ODE at every actual positive interior radius

F027 / G1.3. Frozen canonical branch representatives pay the radial density
continuity input. Positive-half-line weighted L1 pays the local measurable
FTC input; no global measurability of the unconstrained negative-radius weak
witness is imposed. The actual potential derivative satisfies the source ODE
in all original p regimes, away from the actual compact-support interface.
No ODE or interior density continuity is assumed in the ground consumers.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInterior

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.OriginalPositiveInverse

/-- The original weighted positive-half-line mass pays the FTC local
measurability requirement; no measurable negative-radius extension is needed. -/
theorem radialMass_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hi : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Ioi (0 : ℝ), Ioi_mem_nhds hr, hmass.aestronglyMeasurable⟩
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hc)

/-- Differentiate the concrete source mass quotient using only its genuine
positive-half-line integrability and continuity at the interior point. -/
theorem radialSlope_hasDerivAt_of_mass {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (hc : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ))
      (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt_of_mass hmass hr hc).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

private theorem ground_radial_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) : ContinuousAt w.radial r := by
  have hray : Continuous (fun t : ℝ => t • theta.1) := by fun_prop
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hcan := ground_canonical_p_lt_two w hu hp2
    have hc : ContinuousAt (fun t : ℝ => positiveGroundRepresentative params u (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 := mem_Ioi.mp ht
    have hn := norm_positive_smul_sphere theta ht0
    simpa only [hn, positiveGroundRepresentative] using
      ground_radial_inverse_p_lt_two w hu hp2 (x := t • theta.1) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (by rw [hp2]; exact lt_irrefl 2)
    have hcan := ground_canonical_p_eq_two w hu hp2
    have hc : ContinuousAt
        (fun t : ℝ => quadraticGroundRepresentative (params := params) w (t • theta.1)) r :=
      (hcan.2.1.comp hray).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hn := norm_positive_smul_sphere theta ht0
    have hxb : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using htR'
    simp only [quadraticGroundRepresentative, Set.indicator_of_mem hxb]
    simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
      (x := t • theta.1) (by rwa [hn]) (by rwa [hn])
  · have hrR : r < w.supportRadius := hi.resolve_left (not_lt_of_ge hp2.le)
    have hcan := ground_canonical_p_gt_two w hu hp2
    have hn := norm_positive_smul_sphere theta hr
    have hxb : r • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hrR
    have hvc : ContinuousAt (jumpGroundRepresentative (params := params) w) (r • theta.1) :=
      hcan.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hxb)
    have hc : ContinuousAt
        (fun t : ℝ => jumpGroundRepresentative (params := params) w (t • theta.1)) r :=
      ContinuousAt.comp (f := fun t : ℝ => t • theta.1) (x := r) hvc hray.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hrR] with t ht htR
    have ht0 := mem_Ioi.mp ht
    have htR' := mem_Iio.mp htR
    have hnt := norm_positive_smul_sphere theta ht0
    have hxt : t • theta.1 ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right, hnt] using htR'
    simp only [jumpGroundRepresentative, Set.indicator_of_mem hxt]
    simpa only [hnt] using ground_radial_inverse_p_gt_two w hu hp2
      (x := t • theta.1) (by rwa [hnt]) (by rwa [hnt])

/-- Frozen original branch representatives pay the density continuity input
at every actual positive interior radius in all three p regimes. -/
theorem ground_radial_density_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    ContinuousAt (fun s : ℝ => |w.radial s| ^ params.p) r :=
  (ground_radial_continuousAt hu w theta hr hi).abs.rpow_const (Or.inr hu.isAdmissible.p_pos.le)

/-- The actual original ray derivative satisfies the source interior equation;
the required continuity and mass integrability are conclusions of original inputs. -/
theorem ground_potential_hasDerivAt_deriv_interior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r - |w.radial r| ^ params.p) r := by
  have hd := radialSlope_hasDerivAt_of_mass
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hr
    (ground_radial_density_continuousAt hu w theta hr hi)
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).deriv]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp ht)).deriv

/-- G1.3 for the unchanged actual potential of every original weak-radial
ground state, on the entire actual positive interior. No boundary C2 assertion. -/
theorem ground_radial_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      |w.radial r| ^ params.p = 0 := by
  rw [(ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonInterior
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual inverse reaction and original Newton equation

F027 / G1.5--G1.7. The frozen original inverse branches determine the density
reaction in all three p regimes. The original Gamma potential, genuine center
density limit, interior ODE, and compact level pay its actual consumers.
The arbitrary extension of the inverse outside its source ray is unused.
No reaction continuity across a jump, prescribed center density, ODE, or
boundary data are introduced as hypotheses of the original ground consumers.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonReaction

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonInterior TfcTf000.NewtonCompact TfcTf000.NewtonCenterSecond

/-- The exact common lower source level in the three original regimes. -/
def sourceLevel (params : Parameters) : ℝ :=
  if params.p < 2 then 0 else compactLevel params

/-- The actual inverse-branch density on the source interior level ray.
No property is asserted at levels outside that ray. -/
def sourceReaction (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchDensity params.p params.q 0 t
  else if params.p = 2 then (quadraticInverse params.q t) ^ (2 : ℕ)
  else branchDensity params.p params.q (jumpValue params.p params.q) t

/-- The quadratic branch is exactly the power stated in the source proof. -/
theorem sourceReaction_eq_quadratic {params : Parameters} (hp2 : params.p = 2)
    {t : ℝ} (ht : 1 < t) :
    sourceReaction params t = (t - 1) ^ (2 / (params.q - 2)) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
    max_eq_left (sub_pos.mpr ht).le]
  calc
    _ = (t - 1) ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul_natCast (sub_pos.mpr ht).le (params.q - 2)⁻¹ 2).symm
    _ = _ := by congr 1; simp only [div_eq_mul_inv]; ring

/-- Every actual source reaction is smooth strictly above its lower level.
The p=2 endpoint need not have a locally Lipschitz derivative. -/
theorem sourceReaction_contDiffAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    ContDiffAt ℝ ∞ (sourceReaction params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have heq : sourceReaction params = branchDensity params.p params.q 0 := by
      funext y
      simp only [sourceReaction, if_pos hp2]
    rw [heq]
    exact branchDensity_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl)
        (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
        (fun s hs => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs) hb
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have heq : sourceReaction params = (fun y : ℝ => (quadraticInverse params.q y) ^ (2 : ℕ)) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_contDiffAt hp.q_gt_two ht1).pow 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have heq : sourceReaction params = branchDensity params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    exact jump_branchDensity_contDiffAt hp2 hp.q_gt_p hb

/-- The reaction is positive throughout the actual open source level ray. -/
theorem sourceReaction_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourceReaction params t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      exact ht0
    have hs := branchInverse_gt (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p hb
    simpa only [sourceReaction, if_pos hp2, branchDensity] using
      Real.rpow_pos_of_pos hs params.p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    rw [sourceReaction, if_neg hn, if_pos hp2, quadraticInverse,
      max_eq_left (sub_pos.mpr ht1).le]
    exact pow_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _) 2
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hs := branchInverse_gt (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p)
      hc hp.q_gt_p hb
    simpa only [sourceReaction, if_neg hn, if_neg (ne_of_gt hp2), branchDensity] using
      Real.rpow_pos_of_pos (hL.trans hs) params.p

/-- Frozen original branch capture identifies the literal radial density
with the reaction of the ACTUAL potential at each positive interior radius. -/
theorem ground_density_eq_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : params.p < 2 ∨ r < w.supportRadius) :
    |w.radial r| ^ params.p = sourceReaction params (potential params u (r • theta.1)) := by
  have hn := norm_positive_smul_sphere theta hr
  rw [abs_of_nonneg (w.nonnegative r hr)]
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : w.radial r = branchInverse params.p params.q 0
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_lt_two w hu hp2
        (x := r • theta.1) (by rwa [hn])
    simp only [sourceReaction, if_pos hp2, branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq
  · have hnot : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = quadraticInverse params.q (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_eq_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    rw [sourceReaction, if_neg hnot, if_pos hp2]
    simp only [hp2, Real.rpow_ofNat]
    exact congrArg (fun s : ℝ => s ^ (2 : ℕ)) heq
  · have hnot : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hrR := hi.resolve_left hnot
    have heq : w.radial r = branchInverse params.p params.q (jumpValue params.p params.q)
        (potential params u (r • theta.1)) := by
      simpa only [hn] using ground_radial_inverse_p_gt_two w hu hp2
        (x := r • theta.1) (by rwa [hn]) (by rwa [hn])
    simp only [sourceReaction, if_neg hnot, if_neg (ne_of_gt hp2), branchDensity]
    exact congrArg (fun s : ℝ => s ^ params.p) heq

/-- The actual center lies strictly above the fixed source level. -/
theorem ground_center_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    sourceLevel params < potential params u 0 := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_center_gt_level hu hN ha w (le_of_not_gt hp2) theta

/-- Actual positive interior values lie strictly above the fixed source level. -/
theorem ground_potential_above_sourceLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    sourceLevel params < potential params u (r • theta.1) := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using
      hu.isSolution.potential_pos hu.isAdmissible (r • theta.1)
  · simpa only [sourceLevel, if_neg hp2] using
      ground_compact_potential_gt_level hu hN ha w (le_of_not_gt hp2) theta hr
        (hi.resolve_left hp2)

/-- The source center density is the reaction of the genuine center potential;
no prescribed value of the weak radial witness at zero is used. -/
theorem ground_density_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0)
      (𝓝 (sourceReaction params (potential params u 0))) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hvAt : ContinuousAt (fun r : ℝ => potential params u (r • theta.1)) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
  have hV : Tendsto (fun r : ℝ => potential params u (r • theta.1))
      (𝓝[>] 0) (𝓝 (potential params u 0)) := by
    simpa only [zero_smul] using
      hvAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF := (sourceReaction_contDiffAt hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.comp hV
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, params.p < 2 ∨ r < w.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · have hR := (ground_compact_boundary hu w (le_of_not_gt hp2) theta).1
      exact ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hrR => Or.inr hrR)
  apply hF.congr'
  filter_upwards [self_mem_nhdsWithin, hi] with r hr hri
  exact (ground_density_eq_reaction hu w theta (mem_Ioi.mp hr) hri).symm

/-- The original integrated-slope center expansion has the exact reaction
coefficient used by G2.5, without an asymptotic premise. -/
theorem ground_deriv_div_tendsto_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => deriv (fun t : ℝ => potential params u (t • theta.1)) r / r)
      (𝓝[>] 0) (𝓝 (-sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w)
    (ground_density_tendsto_center_reaction hu hN ha w theta)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta
    (mem_Ioi.mp hr)).deriv]

/-- The actual second ray derivative at zero has the fixed source coefficient. -/
theorem ground_hasDerivAt_deriv_center_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-sourceReaction params (potential params u 0) / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  have heq := tendsto_nhds_unique hlim (ground_density_tendsto_center_reaction hu hN ha w theta)
  rwa [heq] at hd

/-- The actual interior second derivative obeys the exact inverse-reaction
equation, not merely a presumed abstract radial ODE. -/
theorem ground_hasDerivAt_deriv_reaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
      (-((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) r := by
  rw [← ground_density_eq_reaction hu w theta hr hi]
  exact ground_potential_hasDerivAt_deriv_interior hu hN ha w theta hr hi

/-- Literal G1.6/G1.3 on the actual entire or compact interior, in all
original admissible p/q sectors. No original ground uniqueness is claimed. -/
theorem ground_radial_reaction_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ => potential params u (t • theta.1)) r +
      sourceReaction params (potential params u (r • theta.1)) = 0 := by
  rw [(ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).deriv]
  ring

end TfcTf000.NewtonReaction
end
end
