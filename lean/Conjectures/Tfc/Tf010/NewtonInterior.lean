import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf010.NewtonCenter
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
