import Conjectures.Tfc.Tf002.NewtonCompactIVP
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf002.NewtonOriginal
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Return from the compact Newton IVP to the original functions

F027 / G4b. Same actual support radius gives equal ray potentials by the
proved IVP argument. The literal Newton formula gives full-space potential
equality; the frozen original branch representatives give equality of the
original ground functions almost everywhere. No assigned witness value at
zero or at its support radius is used.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompactIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonCompactIVP TfcTf000.OriginalPositiveInverse

private theorem solution_potential_eq_ray {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) :
    potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu hp hN ha w hx, rayPotential,
      solution_potential_eq_newton hu hp hN ha w hline,
      norm_positive_smul_sphere theta hn]

/-- The unchanged full-space Gamma potentials are equal, not just their
values along the chosen rays. -/
theorem ground_potential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    potential params u1 = potential params u2 := by
  funext x
  calc
    potential params u1 x = rayPotential params u1 theta1 ‖x‖ :=
      solution_potential_eq_ray hu1.isSolution hu1.isAdmissible hN ha w1 theta1 x
    _ = rayPotential params u2 theta2 ‖x‖ :=
      ground_rayPotential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
        (norm_nonneg x)
    _ = potential params u2 x :=
      (solution_potential_eq_ray hu2.isSolution hu2.isAdmissible hN ha w2 theta2 x).symm

/-- G4b's original compact-profile conclusion. The same actual radius
determines one original ground function almost everywhere in both compact
p sectors, by the original proved branch selection. -/
theorem ground_eq_ae_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : u1 =ᵐ[lebesgue params.N] u2 := by
  have hV := ground_potential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hp2 with hp | hp
  · have h1 := (ground_canonical_p_eq_two w1 hu1 hp.symm).1
    have h2 := (ground_canonical_p_eq_two w2 hu2 hp.symm).1
    have hrep : quadraticGroundRepresentative (params := params) w1 =
        quadraticGroundRepresentative (params := params) w2 := by
      simp only [quadraticGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · have h1 := (ground_canonical_p_gt_two w1 hu1 hp).1
    have h2 := (ground_canonical_p_gt_two w2 hu2 hp).1
    have hrep : jumpGroundRepresentative (params := params) w1 =
        jumpGroundRepresentative (params := params) w2 := by
      simp only [jumpGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm

/-- Distinct compact original ground functions therefore have different
actual support radii. This is the exact G4b exclusion used later in G5. -/
theorem ground_supportRadius_ne_of_distinct {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : w1.supportRadius ≠ w2.supportRadius := by
  intro hR
  exact hne (ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR)

end TfcTf000.NewtonCompactIdentity
