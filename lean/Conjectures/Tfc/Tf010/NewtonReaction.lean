import Conjectures.Tfc.Tf010.NewtonCompact
import Conjectures.Tfc.Tf010.NewtonInterior
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
