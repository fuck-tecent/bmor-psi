import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Small characteristic zero residue fields embed into the complex numbers. -/

namespace Portrait
open Cardinal

lemma complex_embedding (F : Type) [Field F] [CharZero F] (hF : #F ≤ ℵ₀) :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  have htc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 hc
  have st : #s ≤ #t := ((mk_subtype_le _).trans hF).trans (hc.le.trans htc.le)
  obtain ⟨f⟩ := (le_def _ _).mp st
  let T := Algebra.adjoin ℚ (Set.range (Subtype.val : s → F))
  let B := Algebra.adjoin ℚ (Set.range ((Subtype.val : t → ℂ) ∘ f))
  let e : T ≃ₐ[ℚ] B := hs.1.aevalEquiv.symm.trans (ht.1.comp f f.injective).aevalEquiv
  let φ : T →+* ℂ := (B.val.comp e.toAlgHom).toRingHom
  let : Algebra T ℂ := φ.toAlgebra
  let : Module.IsTorsionFree T ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Function.Injective φ from fun _ _ h => e.injective (Subtype.ext h))
  let : Algebra.IsAlgebraic T F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := T) (S := F) (M := ℂ)).toRingHom⟩

lemma pair_small {F : Type} [Field F] [CharZero F] (c z : F) :
    #↥(IntermediateField.adjoin ℚ ({c,z} : Set F)) ≤ ℵ₀ := by
  let : Finite (↥({c,z} : Set F)) := ((Set.finite_singleton z).insert c).to_subtype
  exact (IntermediateField.cardinalMk_adjoin_le _ _).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)

lemma residue_embedding {F : Type} [Field F] (O : ValuationSubring F)
    [CharZero (IsLocalRing.ResidueField O)] (hF : #F ≤ ℵ₀) :
    Nonempty (IsLocalRing.ResidueField O →+* ℂ) :=
  complex_embedding _ ((mk_le_of_surjective IsLocalRing.residue_surjective).trans
    ((mk_subtype_le _).trans hF))

end Portrait
