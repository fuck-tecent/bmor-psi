import Conjectures.Tfc.Tf002.NewtonInteriorIVP
import Conjectures.Tfc.Tf002.NewtonCompactIdentity
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual interior inverse data determine the original ground function

F027 / G5. The proved interior IVP result returns to the original functions:
compact inverse limits give equal actual support radii; subcritical inverse
identities give equal full potentials and the original positive branch.
This pays the exclusion of a nontransverse interior inverse-radius zero.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIVP TfcTf000.NewtonCompactIdentity
open TfcTf000.OriginalPositiveInverse

private theorem potential_at_norm_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      rayPotential, solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hline,
      norm_positive_smul_sphere theta hn]

/-- Compact endpoint limits turn the actual interior Cauchy identity into
equality of the ACTUAL original support radii. -/
theorem ground_supportRadius_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    w1.supportRadius = w2.supportRadius := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hbeta : compactLevel params < min (potential params u1 0) (potential params u2 0) :=
    lt_min (ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1)
      (ground_compact_center_gt_level hu2 hN ha w2 hp2 theta2)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[>] compactLevel params]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨by simpa only [sourceLevel, if_neg (not_lt_of_ge hp2)] using mem_Ioi.mp ht, htA⟩
  exact tendsto_nhds_unique
    ((ground_inverseRadius_tendsto_compact_boundary hu1 hN ha w1 hp2 theta1).congr' hsame)
    (ground_inverseRadius_tendsto_compact_boundary hu2 hN ha w2 hp2 theta2)

private theorem ground_potential_eq_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 = potential params u2 := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hA := ground_center_eq_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  funext x
  by_cases hx : x = 0
  · simpa only [hx] using hA
  · let t := potential params u1 x
    have hn := norm_pos_iff.mpr hx
    have hfull1 := potential_at_norm_ray hu1 hN ha w1 theta1 x
    have hfull2 := potential_at_norm_ray hu2 hN ha w2 theta2 x
    have ht0 : 0 < t := hu1.isSolution.potential_pos hu1.isAdmissible x
    have ht : sourceLevel params < t := by
      simpa only [sourceLevel, if_pos hp2] using ht0
    have htA : t < potential params u1 0 := by
      change potential params u1 x < _
      rw [hfull1]
      exact ground_potential_center_gt hu1 hN ha w1 theta1 hn
    have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
    have hi := congrArg Prod.fst (hstate (x := t) ⟨ht, by simpa only [hA, min_self] using htA⟩)
    change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at hi
    have hl : inverseRadius params u1 theta1 t = ‖x‖ := by
      change inverseRadius params u1 theta1 (potential params u1 x) = _
      rw [hfull1]
      exact ground_inverseRadius_left hu1 hN ha w1 theta1 hn.le
    have hr2 : inverseRadius params u2 theta2 t = ‖x‖ := hi.symm.trans hl
    have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
    rw [hr2] at hv
    exact hv.symm.trans hfull2.symm

/-- In all original admissible p sectors, equal actual interior inverse
radius/slope data imply equality of the original ground functions a.e. -/
theorem ground_eq_ae_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · have hV := ground_potential_eq_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2
      theta1 theta2 hc0 hc1 hc2 heq
    have h1 := (ground_canonical_p_lt_two w1 hu1 hp2).1
    have h2 := (ground_canonical_p_lt_two w2 hu2 hp2).1
    have hrep : positiveGroundRepresentative params u1 = positiveGroundRepresentative params u2 := by
      funext x
      change branchInverse params.p params.q 0 (potential params u1 x) =
        branchInverse params.p params.q 0 (potential params u2 x)
      rw [hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · exact ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
      (ground_supportRadius_eq_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
        hc0 hc1 hc2 heq)

/-- A zero of the radius difference with zero derivative is genuine equal
interior Cauchy data, hence gives the original a.e. profile identity. -/
theorem ground_eq_ae_of_critical_inverseRadius_zero {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c)
    (hd : deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c = 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hD1 : HasDerivAt (inverseRadius params u1 theta1)
      (deriv (inverseRadius params u1 theta1) c) c :=
    (ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 hc0 hc1).differentiableAt.fst.hasDerivAt
  have hD2 : HasDerivAt (inverseRadius params u2 theta2)
      (deriv (inverseRadius params u2 theta2) c) c :=
    (ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 hc0 hc2).differentiableAt.fst.hasDerivAt
  have hdz : deriv (inverseRadius params u1 theta1) c - deriv (inverseRadius params u2 theta2) c = 0 := by
    rw [← (hD1.sub hD2).deriv]
    exact hd
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hc0 hc1 hc2
    (Prod.ext hr (sub_eq_zero.mp hdz))

/-- Every actual interior radius zero between distinct original grounds is
transverse. No such exclusion is an input to this original consumer. -/
theorem ground_inverseRadius_zero_transverse {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c) :
    deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c ≠ 0 := by
  intro hd
  exact hne (ground_eq_ae_of_critical_inverseRadius_zero hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 hr hd)

end TfcTf000.NewtonInteriorIdentity
