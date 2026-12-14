import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.FinalRadialJump

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Original all-ground strict jump consumer after translation

Claim TfcTf000-F029, downstream composition with the frozen F023 weak-radial
jump consumer. The unchanged original ground predicate supplies the actual
translated weak radial ground through OriginalSymmetry. Its positive support
radius, genuine inner and outer traces, and jump value then follow from the
already proved weak-radial source argument. No radiality, origin bound,
boundary traces, known center, or stronger competitor class is assumed.

This candidate is staged only. Root owns actual dependency-ordered checks;
independent fidelity/proof acceptance remains separate.
-/

noncomputable section

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- Every unchanged original ground in the strict-jump exponent range has
an actual translated original ground satisfying the complete boundary law. -/
theorem original_ground_has_translated_jump_boundary {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    ∃ v : Profile params.N, IsGroundState params v ∧ TranslationEquivalent u v ∧
      ∃ R lam : ℝ, OriginalJumpBoundary params v R lam := by
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨R, lam, hboundary⟩ := w.original_jump_boundary hv hp2
  exact ⟨v, hv, htrans, R, lam, hboundary⟩

end TfcTf000.OriginalSymmetry
