import Conjectures.Tfc.Tf002.NewtonCenterUniqueness
import Conjectures.Tfc.Tf002.NewtonComparisonLastCritical
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original TF-002 uniqueness in both compact Newton regimes

The actual singular-center IVP and last-critical-point comparison return
the original ground functions a.e. This consumer keeps the full original
own-P real competitor domain and exact weak radial hypotheses. It claims
neither existence nor symmetry of arbitrary original grounds.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonCompactUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCenterUniqueness TfcTf000.NewtonComparisonLastCritical

/-- Original centered nonnegative nonincreasing radial ground states are
unique a.e. for N>=3, alpha=2 and all original p>=2 strict admissible regimes,
including every original p=2 q>2 endpoint sector. -/
theorem ground_eq_ae_compact {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_compact_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_compact_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonCompactUniqueness
