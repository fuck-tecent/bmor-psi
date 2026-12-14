import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf003.EndpointScale

-- Adapted from the original TFC 4.32.1 reference, published in the Goldbach Proofs
-- Apache-2.0 repository (commit 243c7a8980cd5688cb28803d8a461ec88d290945).
-- This port updates the package namespace and checker to 4.36.0.

/-!
# Original all-ground uniqueness modulo translations close to alpha=N

Claim TFC-F038. The previously proved full original symmetry theorem
constructs two actual translated original ground states with weak radial
witnesses. The already proved centered endpoint theorem compares them
at the same fixed original coefficients and actual physical scale.
Frozen TranslationEquivalent algebra returns the original translation
quotient; no new symmetry, endpoint, existence or scaling proof is authored.

Only N>=1, p>2, q>p and the exact positive near-N delta range are inputs.
Every original ground and its full real own-P competitors are retained.
No radiality, origin bound, H1 or prescribed mass is added.
Root owns promotion and actual checks; independent acceptance is separate.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.AllGround

open Endpoint RadialBoundary OriginalSymmetry

theorem nearN_ground_translationEquivalent {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hsmall : delta ≤ pairThreshold N p q) {u1 u2 : Profile N}
    (hu1 : IsGroundState (nearNParameters N p q delta) u1)
    (hu2 : IsGroundState (nearNParameters N p q delta) u2) :
    TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ := original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ := original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue N] v2 :=
    radial_ground_original_eq hN hp hpq hdelta hsmall hv1 hv2 w1 w2
  have htrans : @TranslationEquivalent N v1 v2 := by
    refine ⟨(0 : Space N), ?_⟩
    exact hae.trans (Filter.Eventually.of_forall fun x =>
      (congrFun (translate_zero (N := N) v2) x).symm)
  exact htrans1.trans (htrans.trans htrans2.symm)

/-- A single positive delta threshold depends only on N,p,q. Every actual
original pair in the inclusive small-delta range is equivalent by translation. -/
theorem nearN_groundStateUniqueness {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) :
    ∃ delta0 > 0, ∀ delta : ℝ, 0 < delta → delta ≤ delta0 →
      GroundStateUniqueness (nearNParameters N p q delta) := by
  refine ⟨pairThreshold N p q, pairThreshold_pos hN hp hpq, ?_⟩
  intro delta hdelta hsmall u1 u2 hu1 hu2
  exact nearN_ground_translationEquivalent hN hp hpq hdelta hsmall hu1 hu2

end TfcTf000.AllGround
