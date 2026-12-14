import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf009.NewtonCenterUniqueness
import Conjectures.Tfc.Tf009.NewtonComparisonLastCritical
import Conjectures.Tfc.Tf009.NewtonSubcriticalUniqueness
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Fixed-coefficient original Newton ground-state uniqueness

The centered consumer completes source TF-002: all N>=3, alpha=2 and the
unchanged strict admissible p/q regimes in the original own-P domain.
The separate all-ground consumer composes that result with the frozen
original symmetry theorem, returning the actual translation quotient.
No symmetry, origin regularity, prescribed mass or existence is assumed
in the all-ground conclusion. Neither scale nor amplitude is quotiented.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompactUniqueness TfcTf000.NewtonSubcriticalUniqueness
open TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry TfcTf000.ReflectionCenter

/-- Literal original centered weak-radial TF-002 uniqueness, with no
auxiliary unit-ray premise in the public interface. -/
theorem ground_eq_ae_weakRadial {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_eq_ae_subcritical hu1 hu2 hN ha w1 w2 hp2 theta theta
  · exact ground_eq_ae_compact hu1 hu2 hN ha w1 w2 hp2 theta theta

/-- The same fixed-coefficient centered result for the frozen typed
all-radii radial predicate. Its bridge does not assume an origin bound. -/
theorem radialGroundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : RadialGroundStateUniqueness params := by
  intro u1 u2 hu1 hu2 hr1 hr2
  obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
  obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
  exact ground_eq_ae_weakRadial hu1 hu2 hN ha w1 w2

/-- Portfolio consequence of literal TF-002 and the separately proved
original-ground symmetry theorem: actual original translation equivalence.
No solution existence, scale or amplitude equivalence is concluded. -/
theorem ground_translationEquivalent {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ := original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ := original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue params.N] v2 := ground_eq_ae_weakRadial hv1 hv2 hN ha w1 w2
  have htrans : TranslationEquivalent v1 v2 := by
    refine ⟨(0 : Space params.N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

/-- The literal fixed-coefficient original U-GLOBAL predicate at alpha=2.
This composes two existing result families and assumes no ground exists. -/
theorem groundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : GroundStateUniqueness params := by
  intro u1 u2 hu1 hu2
  exact ground_translationEquivalent hu1 hu2 hN ha

end TfcTf000.NewtonUniqueness
end
end
