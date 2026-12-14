import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book110GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book111GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book112GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book113GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.InfinitePlaceCompatibility
section
open scoped Classical IsMulCommutative
open NumberField
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

local instance
    infinitePlaceCompatibilityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable def ramifiedInfinitePlaceRealFixedPlace
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    InfinitePlace
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  (infinitePlaceComplexificationOverfieldComplexPlace
      (K := K) (L := L) v).comap
    (algebraMap
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v))

omit [NumberField K] [FiniteDimensional K L] in

theorem ramifiedInfinitePlaceRealFixedPlace_isReal
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (ramifiedInfinitePlaceRealFixedPlace
      (K := K) (L := L) v hRamified).IsReal := by
  let E :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let φ : K' →+* ℂ :=
    E.val.toRingHom.comp (algebraMap K' E)
  refine ⟨φ, ?_, ?_⟩
  · rw [ComplexEmbedding.isReal_iff]
    ext x
    have hx :
        ∀ g ∈
            Subgroup.zpowers
              (ramifiedInfinitePlaceOverfieldConjugation
                (K := K) (L := L) v hRamified),
          g (x : E) = (x : E) := by
      exact
        (IntermediateField.mem_fixedField_iff _ _).1
          x.property
    have hxc :=
      hx
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified)
        (Subgroup.mem_zpowers
          (ramifiedInfinitePlaceOverfieldConjugation
            (K := K) (L := L) v hRamified))
    have hxc' :=
      congrArg
        (fun z : E => E.val.toRingHom z)
        hxc
    have hconj :
        E.val.toRingHom
            (ramifiedInfinitePlaceOverfieldConjugation
              (K := K) (L := L) v hRamified (x : E)) =
          star (E.val.toRingHom (x : E)) := by
      exact
        ramifiedInfinitePlaceOverfieldConjugation_apply
          (K := K) (L := L) v hRamified (x : E)
    rw [ComplexEmbedding.conjugate_coe_eq]
    change
      star (E.val.toRingHom (algebraMap K' E x)) =
        E.val.toRingHom (algebraMap K' E x)
    rw [IntermediateField.algebraMap_apply]
    exact hconj.symm.trans hxc'
  · rfl

omit [FiniteDimensional K L] in

theorem infinitePlaceBelow_ramifiedInfinitePlaceRealFixedPlace
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    infinitePlaceBelow (K := K)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified) =
      v := by
  apply InfinitePlace.ext
  intro x
  change
    ‖((algebraMap
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (algebraMap K
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x) :
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) : ℂ)‖ =
      v x
  rw [← IsScalarTower.algebraMap_apply K
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)]
  change
    ‖InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v)
        (algebraMap K L x)‖ =
      v x
  rw [InfinitePlace.norm_embedding_eq]
  exact
    congrArg
      (fun q : InfinitePlace K => q x)
      (chosenInfinitePlaceAbove_comap (L := L) v)

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_chosenPlace_isRamified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (chosenInfinitePlaceAbove
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)).IsRamified
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) := by
  rw [InfinitePlace.isRamified_iff,
    chosenInfinitePlaceAbove_comap
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)]
  exact
    ⟨IsTotallyComplex.isComplex _,
      ramifiedInfinitePlaceRealFixedPlace_isReal
        (K := K) (L := L) v hRamified⟩

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_localArtin_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified)
        (-1 :
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified).Completionˣ) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  apply
    ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
      (K := K) (L := L) v hRamified
  · have hConj :=
      chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified)
        (ramifiedInfinitePlaceOverextension_chosenPlace_isRamified
          (K := K) (L := L) v hRamified)
    exact
      (ComplexEmbedding.isConj_ne_one_iff hConj).2
        (InfinitePlace.isComplex_iff.mp
          (IsTotallyComplex.isComplex
            (chosenInfinitePlaceAbove
              (L :=
                infinitePlaceComplexificationOverfield
                  (K := K) (L := L) v)
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified))))
  · intro hc
    apply
      ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
        (K := K) (L := L) v hRamified
    rw [hc, map_one]

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_globalNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (IdeleGroup.infinitePlaceIdeleClass
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified)
          (-1 :
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified).Completionˣ)) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  rw [
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_infinitePlaceIdeleClass,
    ramifiedInfinitePlaceOverextension_localArtin_neg_one]

noncomputable def ramifiedInfinitePlaceOverextensionRestriction
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) →*
      Gal(L / K) :=
  (AlgEquiv.restrictNormalHom L).comp
    (AlgEquiv.restrictScalarsHom K)

omit [FiniteDimensional K L] in

theorem ramifiedInfinitePlaceOverextensionRestriction_conjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverextensionRestriction
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (-1 : v.Completionˣ) := by
  apply AlgEquiv.ext
  intro x
  apply
    (algebraMap L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).injective
  change
    algebraMap L
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        ((AlgEquiv.restrictNormalHom L
          ((ramifiedInfinitePlaceOverextensionConjugation
            (K := K) (L := L) v hRamified).restrictScalars K)) x) =
      algebraMap L
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) x)
  have hrestrict :
      algebraMap L
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          ((AlgEquiv.restrictNormalHom L
            ((ramifiedInfinitePlaceOverextensionConjugation
              (K := K) (L := L) v hRamified).restrictScalars K)) x) =
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified).restrictScalars K
          (algebraMap L
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v) x) := by
    exact
      AlgEquiv.restrictNormal_commutes
        ((ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified).restrictScalars K)
        L x
  rw [hrestrict]
  apply Subtype.ext
  change
    star
        (InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v) x) =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v)
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) x)
  exact
    (chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
      (K := K) (L := L) v hRamified).eq x |>.symm

noncomputable def
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
    (v : InfinitePlace K) :
    infinitePlaceComplexificationOverfield
        (K := K) (L := L) v →ₐ[ℚ]
      SeparableClosure ℚ :=
  Classical.choose
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ)
      (L := L)
      (E :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (M := SeparableClosure ℚ)
      (AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L))

omit [NumberField K] [FiniteDimensional K L] in

theorem
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding_restrictDomain
    (v : InfinitePlace K) :
    (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v).domRestrict L =
        AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L :=
  Classical.choose_spec
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ)
      (L := L)
      (E :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (M := SeparableClosure ℚ)
      (AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L))

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_eq_one_iff
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (j :
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v →ₐ[ℚ]
        SeparableClosure ℚ)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    globalNormResidueMonoidHomOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j c =
      1 ↔
    c ∈
      (OrdinaryIdeleClass.normToBase
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)).range := by
  let e :
      (IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range) ≃*
        Gal(
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v) /
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquivOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j)
  change
    e (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range c) =
        1 ↔
      c ∈
        (OrdinaryIdeleClass.normToBase
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified)
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v)).range c =
          1 := by
      apply e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified)
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v)).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    calc
      e (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range c) = e 1 :=
        congrArg e hq
      _ = 1 := map_one e

omit [NumberField K] [FiniteDimensional K L] in

theorem
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (j :
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v →ₐ[ℚ]
        SeparableClosure ℚ) :
    globalNormResidueMonoidHomOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j
        (IdeleGroup.infinitePlaceIdeleClass
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified)
          (-1 :
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified).Completionˣ)) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified
        (globalNormResidueMonoidHomOfEmbedding
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          j
          (IdeleGroup.infinitePlaceIdeleClass
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified)
            (-1 :
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified).Completionˣ))) with
    htrivial | hconjugation
  · exfalso
    have hnorm :
        IdeleGroup.infinitePlaceIdeleClass
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified)
            (-1 :
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified).Completionˣ) ∈
          (OrdinaryIdeleClass.normToBase
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range :=
      (ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_eq_one_iff
        (K := K) (L := L) v hRamified j _).mp htrivial
    have hstandard :
        globalNormResidueMonoidHom
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)
            (IdeleGroup.infinitePlaceIdeleClass
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified)
              (-1 :
                (ramifiedInfinitePlaceRealFixedPlace
                  (K := K) (L := L) v hRamified).Completionˣ)) =
          1 :=
      (globalNormResidueMonoidHom_eq_one_iff
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        _).2 hnorm
    rw [
      ramifiedInfinitePlaceOverextension_globalNormResidue_neg_one]
      at hstandard
    apply
      ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
        (K := K) (L := L) v hRamified
    rw [hstandard, map_one]
  · exact hconjugation

noncomputable def ramifiedInfinitePlaceGlobalNormResidueNegOneValue
    (v : InfinitePlace K) :
    Gal(L / K) :=
  globalNormResidueMonoidHom K L
    (IdeleGroup.infinitePlaceIdeleClass v (-1 : v.Completionˣ))

noncomputable def ramifiedInfinitePlaceLocalArtinNegOneValue
    (v : InfinitePlace K) :
    Gal(L / K) :=
  chosenInfinitePlaceArtinMonoidHom
    (K := K) (L := L) v (-1 : v.Completionˣ)

noncomputable def
    infinitePlaceComplexificationLowerSeparableClosureEmbedding
    (v : InfinitePlace K) :
    L →ₐ[ℚ] SeparableClosure ℚ :=
  (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v).comp
    (IsScalarTower.toAlgHom ℚ L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v))

omit [NumberField K] [FiniteDimensional K L] in

theorem
    infinitePlaceComplexificationLowerSeparableClosureEmbedding_eq_standard
    (v : InfinitePlace K) :
    infinitePlaceComplexificationLowerSeparableClosureEmbedding
        (K := K) (L := L) v =
      AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L := by
  simpa only [
    infinitePlaceComplexificationLowerSeparableClosureEmbedding,
    AlgHom.domRestrict] using
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding_restrictDomain
      (K := K) (L := L) v

noncomputable def ramifiedInfinitePlaceOverextensionNegOneIdeleClass
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IdeleClassGroup
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  IdeleGroup.infinitePlaceIdeleClass
    (ramifiedInfinitePlaceRealFixedPlace
      (K := K) (L := L) v hRamified)
    (-1 :
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified).Completionˣ)

noncomputable def
    ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) :=
  globalNormResidueMonoidHomOfEmbedding
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)
    (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v)
    (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
      (K := K) (L := L) v hRamified)

noncomputable def
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(L / K) :=
  ramifiedInfinitePlaceOverextensionRestriction
    (K := K) (L := L) v hRamified
    (ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue
      (K := K) (L := L) v hRamified)

noncomputable def
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(L / K) :=
  globalNormResidueMonoidHomOfEmbedding K L
    (infinitePlaceComplexificationLowerSeparableClosureEmbedding
      (K := K) (L := L) v)
    (OrdinaryIdeleClass.normToBase K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
        (K := K) (L := L) v hRamified))

private theorem ramifiedInfinitePlace_normResidueDiamond_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified := by
  exact
    DFunLike.congr_fun
      (globalNormResidueMonoidHomOfEmbedding_norm_restriction
        (K := K) (L := L)
        (K' :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L' :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
          (K := K) (L := L) v))
      (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
        (K := K) (L := L) v hRamified)

omit [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlace_restrictedOverextensionNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceLocalArtinNegOneValue
        (K := K) (L := L) v := by
  rw [
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue,
    ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue,
    ramifiedInfinitePlaceOverextensionNegOneIdeleClass,
    ramifiedInfinitePlaceLocalArtinNegOneValue,
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_neg_one,
    ramifiedInfinitePlaceOverextensionRestriction_conjugation]

private theorem ramifiedInfinitePlace_normedNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceGlobalNormResidueNegOneValue
        (K := K) (L := L) v := by
  rw [
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue,
    infinitePlaceComplexificationLowerSeparableClosureEmbedding_eq_standard,
    ← globalNormResidueMonoidHom_eq_ofEmbedding_standard,
    ramifiedInfinitePlaceOverextensionNegOneIdeleClass,
    IdeleGroup.ideleClassNorm_infinitePlaceIdeleClass_neg_one_of_isReal
      (K := K)
      (L :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceRealFixedPlace_isReal
        (K := K) (L := L) v hRamified),
    infinitePlaceBelow_ramifiedInfinitePlaceRealFixedPlace,
    ramifiedInfinitePlaceGlobalNormResidueNegOneValue]

@[simp]
theorem
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_neg_one_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceGlobalNormResidueNegOneValue
        (K := K) (L := L) v =
      ramifiedInfinitePlaceLocalArtinNegOneValue
        (K := K) (L := L) v := by
  exact
    (ramifiedInfinitePlace_normedNormResidue_neg_one
      (K := K) (L := L) v hRamified).symm |>.trans
      ((ramifiedInfinitePlace_normResidueDiamond_neg_one
        (K := K) (L := L) v hRamified).symm.trans
        (ramifiedInfinitePlace_restrictedOverextensionNormResidue_neg_one
          (K := K) (L := L) v hRamified))

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteLocalGlobalArtinCompatibility
section
open scoped NumberField
open NumberField
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [IsAbelianGalois K L] in

theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
    (v : InfinitePlace K)
    (x : v.Completionˣ)
    (hx :
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  have hnorm :
      IdeleGroup.infinitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) :=
    (infinitePlaceIdele_mem_ideleNormSubgroup_iff
      (K := K) (L := L) v x).2 hx
  obtain ⟨z, hz⟩ := hnorm
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z), ?_⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.infinitePlaceIdele v x)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [FiniteDimensional K L] in

@[simp]
theorem chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1 ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  change
    x ∈ (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v).ker ↔ _
  rw [chosenInfinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v]

theorem globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
    (v : InfinitePlace K)
    (x : v.Completionˣ)
    (hx :
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1) :
    globalNormResidueMonoidHom K L
        (IdeleGroup.infinitePlaceIdeleClass v x) = 1 := by
  rw [globalNormResidueMonoidHom_eq_one_iff]
  exact
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
      (K := K) (L := L) v x
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v x).1 hx)

theorem infiniteTensorNormSubgroup_le_globalNormResidueKernel
    (v : InfinitePlace K) :
    infiniteTensorNormSubgroup
        (K := K) (L := L) v ≤
      ((globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v)).ker := by
  intro x hx
  exact
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
      (K := K) (L := L) v x
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v x).2 hx)

theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_real_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  apply
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
      (K := K) (L := L) v x
  exact
    (chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x).1
      (chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
        (K := K) (L := L) v hvReal x hx)

theorem globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    globalNormResidueMonoidHom K L
        (IdeleGroup.infinitePlaceIdeleClass v x) = 1 := by
  rw [globalNormResidueMonoidHom_eq_one_iff]
  exact
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_real_pos
      (K := K) (L := L) v hvReal x hx

theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
    (v : InfinitePlace K)
    (hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K) :
    (globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  apply MonoidHom.ext
  intro x
  have hlocal :
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x = 1 := by
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified]
    rfl
  have hglobal :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) = 1 :=
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
      (K := K) (L := L) v x hlocal
  rw [MonoidHom.comp_apply, hglobal, hlocal]

theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_isComplex
    (v : InfinitePlace K)
    (hvComplex : v.IsComplex) :
    (globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  apply
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
      (K := K) (L := L) v
  apply InfinitePlace.isUnramified_iff.mpr
  apply Or.inr
  rw [chosenInfinitePlaceAbove_comap (L := L) v]
  exact hvComplex

theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff_of_unramified
    (v : InfinitePlace K)
    (hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K)
    (x : v.Completionˣ) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
        (OrdinaryIdeleClass.normToBase K L).range ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  rw [← globalNormResidueMonoidHom_eq_one_iff]
  rw [←
    chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x]
  have hcompat :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
          (K := K) (L := L) v hUnramified) x
  rw [hcompat]

omit [FiniteDimensional K L] in

theorem neg_one_not_mem_infiniteTensorNormSubgroup_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (-1 : v.Completionˣ) ∉
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  let chosenInfinitePlaceLiesOver : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
    (K := K) (L := L) v w hw]
  rintro ⟨z, hz⟩
  have hvReal : v.IsReal := by
    exact hw ▸ hRamified.isReal
  have hwComplex : w.IsComplex :=
    hRamified.isComplex
  have hpos :=
    infinitePlace_normUnits_real_complex_pos
      (K := K) (K' := L) v w hw
      hvReal hwComplex z
  have hneg : (0 : ℝ) < -1 := by
    rw [hz] at hpos
    simpa only [
      InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      Units.coe_neg_one, map_neg, map_one] using hpos
  norm_num at hneg

omit [FiniteDimensional K L] in

theorem chosenInfinitePlaceArtinMonoidHom_neg_one_ne_one_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (-1 : v.Completionˣ) ≠ 1 := by
  intro htrivial
  exact
    neg_one_not_mem_infiniteTensorNormSubgroup_of_ramified
      (K := K) (L := L) v hRamified
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v (-1 : v.Completionˣ)).1 htrivial)

omit [NumberField K] in

private theorem realCompletionUnit_pos_or_neg_one_mul_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ) :
    0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion) ∨
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal
          (((-1 : v.Completionˣ) * x : v.Completionˣ) :
            v.Completion) := by
  let e :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
  have hne :
      e (x : v.Completion) ≠ 0 :=
    (map_ne_zero e).2 (Units.ne_zero x)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    change 0 < e ((-1 : v.Completion) * (x : v.Completion))
    rw [map_mul, map_neg, map_one]
    simpa only [neg_one_mul] using neg_pos.mpr hneg
  · exact Or.inl hpos

theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_neg_one
    (v : InfinitePlace K)
    (hvReal : v.IsReal) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v ↔
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v
            (-1 : v.Completionˣ)) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) := by
  constructor
  · intro h
    exact DFunLike.congr_fun h (-1 : v.Completionˣ)
  · intro hneg
    apply MonoidHom.ext
    intro x
    rcases
        realCompletionUnit_pos_or_neg_one_mul_pos
          (K := K) v hvReal x with hx | hx
    · rw [MonoidHom.comp_apply,
        globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
          (K := K) (L := L) v hvReal x hx,
        chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
          (K := K) (L := L) v hvReal x hx]
    · have hglobal :
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                ((-1 : v.Completionˣ) * x)) = 1 :=
        globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
          (K := K) (L := L) v hvReal
          ((-1 : v.Completionˣ) * x) hx
      have hlocal :
          chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              ((-1 : v.Completionˣ) * x) = 1 :=
        chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
          (K := K) (L := L) v hvReal
          ((-1 : v.Completionˣ) * x) hx
      change
        ((globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v))
            ((-1 : v.Completionˣ) * x) = 1 at hglobal
      rw [map_mul] at hglobal hlocal
      have hglobalX :
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v x) =
            (globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                (-1 : v.Completionˣ)))⁻¹ :=
        eq_inv_of_mul_eq_one_right hglobal
      have hlocalX :
          chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v x =
            (chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (-1 : v.Completionˣ))⁻¹ :=
        eq_inv_of_mul_eq_one_right hlocal
      rw [MonoidHom.comp_apply, hglobalX, hlocalX, hneg]

theorem
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_real_neg_one
    (v : InfinitePlace K) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v ↔
      ∀ _hvReal : v.IsReal,
        globalNormResidueMonoidHom K L
            (IdeleGroup.infinitePlaceIdeleClass v
              (-1 : v.Completionˣ)) =
          chosenInfinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (-1 : v.Completionˣ) := by
  constructor
  · intro h _hvReal
    exact DFunLike.congr_fun h (-1 : v.Completionˣ)
  · intro h
    rcases v.isReal_or_isComplex with hvReal | hvComplex
    · exact
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_neg_one
          (K := K) (L := L) v hvReal).2
          (h hvReal)
    · exact
        globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_isComplex
          (K := K) (L := L) v hvComplex

theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  rw [
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_real_neg_one]
  intro _hvReal
  by_cases hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K
  · exact
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
          (K := K) (L := L) v hUnramified)
        (-1 : v.Completionˣ)
  · exact
      globalNormResidueMonoidHom_infinitePlaceIdeleClass_neg_one_of_ramified
        (K := K) (L := L) v hUnramified

@[simp]
theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
        (OrdinaryIdeleClass.normToBase K L).range ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  rw [← globalNormResidueMonoidHom_eq_one_iff]
  rw [←
    chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x]
  have hcompat :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
          (K := K) (L := L) v) x
  rw [hcompat]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.CircularClassRelation
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

lemma exists_circular_class_relation
    (p q ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hql : q ∣ ell - 1)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) :
    ∃ m : HeightOneSpectrum (𝓞 (A3.F p)) → ℕ,
      Function.HasFiniteSupport m ∧
      (∀ v, (ell : 𝓞 (A3.F p)) ∉ v.asIdeal → m v = 0) ∧
      ((∑ᶠ v : HeightOneSpectrum (𝓞 (A3.F p)),
        m v • UnitQuotient.powerClass q
          (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v))) = 0) ∧
      ∀ (v : HeightOneSpectrum (𝓞 (A3.F p)))
        (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell))),
        P.asIdeal.LiesOver v.asIdeal → (ell : 𝓞 (A3.F p)) ∈ v.asIdeal →
        ∀ red : 𝓞 (A3.F p) →+* ZMod ell, Function.Surjective red → RingHom.ker red = v.asIdeal →
          red ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) = (s : ZMod ell) ^ m v := by
  classical
  obtain ⟨alpha, halpha, hIinv, hres⟩ :=
    exists_circular_invariant_principal_data p ell hp2 hpe hell d hd s hs
  let I : Ideal (𝓞 (A3.Bsub p ell)) := Ideal.span {alpha}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr halpha
  let J : Ideal (𝓞 (A3.F p)) := Ideal.relNorm (𝓞 (A3.F p)) I
  have hJ : J ≠ ⊥ := Ideal.relNorm_eq_bot_iff.not.mpr hI
  have hJprincipal : J.IsPrincipal := by
    change (Ideal.relNorm (𝓞 (A3.F p)) (Ideal.span {alpha})).IsPrincipal
    rw [Ideal.relNorm_singleton]
    exact ⟨⟨_, rfl⟩⟩
  let m : HeightOneSpectrum (𝓞 (A3.F p)) → ℕ :=
    fun v => if (ell : 𝓞 (A3.F p)) ∈ v.asIdeal then multiplicity v.asIdeal J else 0
  have hmfinite : Function.HasFiniteSupport m := by
    apply (multiplicity_hasFiniteSupport (𝓞 (A3.F p)) J hJ).subset
    intro v hv
    by_cases hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal
    · simpa only [Function.mem_support, m, if_pos hellv] using hv
    · simp only [Function.mem_support, m, if_neg hellv, ne_self_iff_false] at hv
  refine ⟨m, hmfinite, ?_, ?_, ?_⟩
  · intro v haway
    simp only [m, if_neg haway]
  · rw [← principal_class_finsum_eq_zero (A3.F p) q J hJ hJprincipal]
    apply finsum_congr
    intro v
    by_cases hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal
    · simp only [m, if_pos hellv]
    · have hdiv : q ∣ multiplicity v.asIdeal J :=
        hql.trans (auxiliary_norm_multiplicity_dvd_away p ell hpe I hI hIinv v hellv)
      obtain ⟨k, hk⟩ := hdiv
      simp only [m, if_neg hellv, zero_nsmul]
      rw [hk, mul_comm q k, mul_smul, UnitQuotient.powerQuotient_exponent q, nsmul_zero]
  · intro v P hOver hellv red hsurj hker
    have circularNormPrimeOver : P.asIdeal.LiesOver v.asIdeal := hOver
    have hmult : multiplicity v.asIdeal J = multiplicity P.asIdeal I :=
      auxiliary_norm_multiplicity_at p ell hpe I hI v P hellv
    simpa only [m, if_pos hellv, hmult] using hres v P hOver hellv red hsurj hker

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularOrbitRelation
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

lemma exists_circular_orbit_relation
    (p q ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hql : q ∣ ell - 1)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (v0 : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v0.asIdeal) = ell)
    (red : 𝓞 (A3.F p) →+* ZMod ell) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v0.asIdeal)
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) :
    ∃ r : (A3.F p ≃ₐ[ℚ] A3.F p) → ℕ,
      ((∑ᶠ g : A3.F p ≃ₐ[ℚ] A3.F p,
        r g • classRepresentation (A3.F p) q g
          (UnitQuotient.powerClass q (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v0)))) = 0) ∧
      ∀ g : A3.F p ≃ₐ[ℚ] A3.F p,
        red (A3.integralAut g⁻¹ ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p))) =
          (s : ZMod ell) ^ r g := by
  classical
  let circularOrbitGalFintype : Fintype (A3.F p ≃ₐ[ℚ] A3.F p) := Fintype.ofFinite _
  obtain ⟨m, _, hoff, hsum, hres⟩ := exists_circular_class_relation p q ell hp2 hpe hql hell d hd s hs
  obtain ⟨e, he⟩ := exists_real_prime_orbit_equiv p ell hpe v0 hcard
  let r : (A3.F p ≃ₐ[ℚ] A3.F p) → ℕ := fun g => m (e g).val
  refine ⟨r, ?_, ?_⟩
  · have hindex := finsum_reindex_subtype_equiv
      (HeightOneSpectrum (𝓞 (A3.F p))) (A3.F p ≃ₐ[ℚ] A3.F p)
      (UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q)
      (fun v => (ell : 𝓞 (A3.F p)) ∈ v.asIdeal) e
      (fun v => m v • UnitQuotient.powerClass q
        (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v)))
      (by intro v hv; rw [hoff v hv, zero_nsmul])
    rw [finsum_eq_sum_of_fintype]
    have hterms : (∑ g : A3.F p ≃ₐ[ℚ] A3.F p,
        r g • classRepresentation (A3.F p) q g
          (UnitQuotient.powerClass q (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime v0)))) =
        ∑ g : A3.F p ≃ₐ[ℚ] A3.F p, m (e g).val • UnitQuotient.powerClass q
          (ClassGroup.mk (A3.F p) (FractionalIdealGroup.prime (e g).val)) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [r, classRepresentation_prime, he g]
    exact hterms.trans (hindex.symm.trans hsum)
  · intro g
    let v := (e g).val
    let redg : 𝓞 (A3.F p) →+* ZMod ell := red.comp (A3.integralAut g⁻¹).toRingHom
    obtain ⟨hsurjg, hkerg⟩ := residue_map_conjugate (A3.F p) (ZMod ell) v0 g red hsurj hker
    have hkernel : RingHom.ker redg = v.asIdeal := by
      change RingHom.ker redg = (e g).val.asIdeal
      rw [he g]
      exact hkerg
    obtain ⟨J, hJmax, hJover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 (A3.Bsub p ell)) v.asIdeal
    have circularOrbitUpperMax : J.IsMaximal := hJmax
    have circularOrbitUpperOver : J.LiesOver v.asIdeal := hJover
    let P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)) :=
      ⟨J, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩
    have h := hres v P hJover (e g).property redg hsurjg hkernel
    exact h

end Catalan.Thaine
end
end

