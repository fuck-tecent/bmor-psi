import Mathlib.FieldTheory.RatFunc.IntermediateField

namespace PsiFibre
open IntermediateField
noncomputable section
variable {F : Type*} [Field F]

theorem topGenerated (S : IntermediateField F (RatFunc F)) (h : RatFunc.X ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← RatFunc.adjoin_X (K := F)]
  exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)

theorem generatorTranscendental (w : RatFunc F) (h : IntermediateField.adjoin F {w} = ⊤) :
    Transcendental F w := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, rfl⟩
  have hb : IntermediateField.adjoin F {RatFunc.C c} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨c,rfl⟩
  have hx : (RatFunc.X : RatFunc F) ∈ (⊥ : IntermediateField F (RatFunc F)) := by
    rw [← hb,h]
    trivial
  obtain ⟨a,ha⟩ := hx
  exact RatFunc.transcendental_X (K := F) (ha ▸ isAlgebraic_algebraMap a)

def substitution (w : RatFunc F) (h : IntermediateField.adjoin F {w} = ⊤) :
    RatFunc F ≃ₐ[F] RatFunc F :=
  ((RatFunc.algEquivOfTranscendental w (generatorTranscendental w h)).trans
    (IntermediateField.equivOfEq h)).trans IntermediateField.topEquiv

theorem substitution_X (w : RatFunc F) (h : IntermediateField.adjoin F {w} = ⊤) :
    substitution w h RatFunc.X = w := RatFunc.algEquivOfTranscendental_X .. 

theorem inv_generates :
    IntermediateField.adjoin F {(RatFunc.X : RatFunc F)⁻¹} = ⊤ := by
  apply topGenerated
  have hi := (IntermediateField.adjoin F {(RatFunc.X : RatFunc F)⁻¹}).inv_mem
    (IntermediateField.subset_adjoin F {(RatFunc.X : RatFunc F)⁻¹} (Set.mem_singleton _))
  simpa only [inv_inv] using hi

def inversion (F : Type*) [Field F] : RatFunc F ≃ₐ[F] RatFunc F :=
  substitution RatFunc.X⁻¹ inv_generates

theorem inversion_X : inversion F RatFunc.X = RatFunc.X⁻¹ := substitution_X .. 

theorem inversion_symm_X : (inversion F).symm RatFunc.X = RatFunc.X⁻¹ := by
  apply (inversion F).injective
  rw [AlgEquiv.apply_symm_apply, map_inv₀, inversion_X, inv_inv]

def linearSubst (a b : F) (ha : a ≠ 0) : RatFunc F ≃ₐ[F] RatFunc F :=
  substitution (RatFunc.X * algebraMap F (RatFunc F) a + algebraMap F _ b) (by
    rw [IntermediateField.adjoin_simple_add_algebraMap, IntermediateField.adjoin_simple_mul_algebraMap _ _ ha,
      RatFunc.adjoin_X])

theorem linearSubst_X (a b : F) (ha : a ≠ 0) :
    linearSubst a b ha RatFunc.X = RatFunc.X * RatFunc.C a + RatFunc.C b := substitution_X .. 

end
end PsiFibre
