import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf004.LargeQUniqueness

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original all-ground large-q uniqueness modulo translations

Claim TfcTf000-F037. The paid original-ground symmetry theorem constructs two
actual translated original ground states with weak radial witnesses. The
full centered LargeQ theorem compares them at the same fixed original
Gamma-Riesz coefficient and physical scale. Frozen translation algebra
returns the original translation quotient.

The threshold q >= 2*p*(p-1)/(p-2) includes equality. Admissibility of the
original fixed parameters is retained in each IsGroundState. No radiality,
origin bound, supplied radius, fixed mass, extra regularity, convergence,
existence or scaling-equivalence premise is introduced. The broader
pure-minimizer symmetry extension is not a dependency.
Root owns promotion and actual checks; independent acceptance is separate.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.AllGround

open LargeQ RadialBoundary OriginalSymmetry

theorem largeQ_ground_translationEquivalent (params : Parameters)
    (hp2 : 2 < params.p)
    (hq : 2 * params.p * (params.p - 1) / (params.p - 2) ≤ params.q)
    {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) :
    @TranslationEquivalent params.N u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ :=
    original_ground_has_translated_weakRadialWitness (params := params) hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ :=
    original_ground_has_translated_weakRadialWitness (params := params) hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue params.N] v2 :=
    large_q_radial_ground_original_eq (params := params) hp2 hq hv1 hv2 w1 w2
  have htrans : @TranslationEquivalent params.N v1 v2 := by
    refine ⟨(0 : Space params.N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

/-- Every original ground pair at the same fixed coefficients is equivalent
by translation throughout the inclusive original large-q sector. -/
theorem largeQ_groundStateUniqueness (params : Parameters)
    (hp2 : 2 < params.p)
    (hq : 2 * params.p * (params.p - 1) / (params.p - 2) ≤ params.q) :
    GroundStateUniqueness params := by
  intro u1 u2 hu1 hu2
  exact largeQ_ground_translationEquivalent params hp2 hq hu1 hu2

end TfcTf000.AllGround
