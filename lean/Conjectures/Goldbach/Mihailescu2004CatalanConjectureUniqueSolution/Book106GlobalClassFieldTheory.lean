import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book102GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book103GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book104GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book105Classical

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidue
section
open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

noncomputable local instance globalNormResidueIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance globalNormResidueIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance globalNormResidueIdeleClassSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance globalNormResidueIdeleClassNormQuotientCommGroup
    (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] :
    CommGroup (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
  QuotientGroup.Quotient.commGroup (OrdinaryIdeleClass.normToBase F E).range

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

noncomputable abbrev numberFieldTowerReciprocityFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  field := numberFieldTowerBaseSubgroup K L
  finite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L

noncomputable def
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup :
    Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))) ≃+
      Additive (Gal(L / K)) :=
  MulEquiv.toAdditive
    (MulEquiv.trans
      (MulEquiv.abelianizationCongr
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L))
        (Group.Abelianization.equivOfComm :
          Gal(L / K) ≃*
            Group.Abelianization (Gal(L / K))).symm)

@[simp]
theorem
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) := by
  apply Additive.toMul.injective
  change
    (Group.Abelianization.equivOfComm :
        Gal(L / K) ≃*
          Group.Abelianization (Gal(L / K))).symm
        (MulEquiv.abelianizationCongr
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L)
          (Group.Abelianization.of q)) =
      numberFieldTowerExtensionQuotientEquivGaloisGroup K L q
  rw [abelianizationCongr_of]
  exact
    (Group.Abelianization.equivOfComm :
      Gal(L / K) ≃*
        Group.Abelianization (Gal(L / K))).symm_apply_apply _

public noncomputable def
    numberFieldTowerAbstractNormResidueGaloisEquiv :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive (Gal(L / K)) := by
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
      (Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))))
      (Additive (Gal(L / K)))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (numberFieldTowerReciprocityFiniteAbstractField K L)
        (numberFieldTowerFiniteGaloisSubextension K L))
      (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L)

private theorem numberFieldTowerAbstractNormResidueGaloisEquiv_apply
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    numberFieldTowerAbstractNormResidueGaloisEquiv K L x =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  rfl

noncomputable def globalNormResidueEquiv :
    Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃+
      Additive (Gal(L / K)) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
        K L).symm.trans
      (numberFieldTowerAbstractNormResidueGaloisEquiv K L)

private theorem globalNormResidueEquiv_transport_apply
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbstractNormResidueGaloisEquiv K L x := by
  simp only [globalNormResidueEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

theorem globalNormResidueEquiv_finiteNormClass
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) :=
  (globalNormResidueEquiv_transport_apply K L x).trans
    (numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x)

@[simp]
theorem globalNormResidueEquiv_finiteReciprocityHom
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L
          (rationalCyclotomicDegreeData.finiteReciprocityHom
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
                rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L).field
            (numberFieldTowerFiniteGaloisSubextension K L).below
            (hLnormal :=
              (numberFieldTowerFiniteGaloisSubextension K L).normal)
            (hLfinite :=
              (numberFieldTowerFiniteGaloisSubextension K L).finite)
            (Additive.ofMul q))) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) := by
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L).field
      (numberFieldTowerFiniteGaloisSubextension K L).below
      (hLnormal :=
        (numberFieldTowerFiniteGaloisSubextension K L).normal)
      (hLfinite :=
        (numberFieldTowerFiniteGaloisSubextension K L).finite)
      (Additive.ofMul q)
  change
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)
  calc
    _ = numberFieldTowerAbstractNormResidueGaloisEquiv K L x :=
      globalNormResidueEquiv_transport_apply K L x
    _ =
        numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L)
            x) :=
      numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x
    _ =
        numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (Additive.ofMul (Group.Abelianization.of q)) :=
      congrArg
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L)
        (rationalCyclotomicDegreeData.normResidueSymbol_finiteReciprocityHom
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) q)
    _ = _ :=
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of K L q

noncomputable def globalReciprocityEquiv :
    Additive (Gal(L / K)) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) :=
  (globalNormResidueEquiv K L).symm

noncomputable def globalNormResidueMonoidHom :
    IdeleClassGroup K →* Gal(L / K) := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative (globalNormResidueEquiv K L)
  exact
    e.toMonoidHom.comp
      (QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range)

@[simp]
theorem globalNormResidueMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c =
      Additive.toMul
        (globalNormResidueEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c))) :=
  rfl

theorem globalNormResidueMonoidHom_eq_maximalUnramifiedRestriction
    (hUnramified :
      (numberFieldTowerFiniteGaloisSubextension K L).IsUnramified
        rationalCyclotomicDegreeData)
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c =
      numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (ClassFormation.FiniteAbstractField.toFiniteResidueAbstractField
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            rationalCyclotomicDegreeData)
          (numberFieldTowerFiniteGaloisSubextension K L)
          hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerIdeleClassEquivAmbientFixed K L
              (Additive.ofMul c))).toMul) := by
  let H :=
    numberFieldTowerReciprocityFiniteAbstractField K L
  let E :=
    numberFieldTowerFiniteGaloisSubextension K L
  let a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L) :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
      (Additive.ofMul c)
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a
  let q : E.extensionQuotient :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (ClassFormation.FiniteAbstractField.toFiniteResidueAbstractField
        H rationalCyclotomicDegreeData)
      E hUnramified
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul
  have hclass :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L c
  rw [globalNormResidueMonoidHom_apply, ← hclass]
  calc
    _ = Additive.toMul
        (numberFieldTowerAbstractNormResidueGaloisEquiv K L x) :=
      congrArg Additive.toMul
        (globalNormResidueEquiv_transport_apply K L x)
    _ = Additive.toMul
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            H E x)) :=
      congrArg Additive.toMul
        (numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x)
    _ =
        Additive.toMul
          (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
            (Additive.ofMul (Group.Abelianization.of q))) :=
      congrArg
        (fun z =>
          Additive.toMul
            (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup
              K L z))
        (ClassFormation.ValuationData.normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H E hUnramified a)
    _ = _ := by
      rw [numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of]
      exact toMul_ofMul _

@[simp]
theorem globalNormResidueMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c = 1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative (globalNormResidueEquiv K L)
  change
    e (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) =
        1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range c =
          1 := by
      apply e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    calc
      e (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) = e 1 :=
        congrArg e hq
      _ = 1 := map_one e

theorem globalNormResidueMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueMonoidHom K L) := by
  change
    Function.Surjective
      ((AddEquiv.toMultiplicative
          (globalNormResidueEquiv K L)).toMonoidHom.comp
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range))
  exact
    (AddEquiv.toMultiplicative
        (globalNormResidueEquiv K L)).surjective.comp
      (QuotientGroup.mk'_surjective
        (OrdinaryIdeleClass.normToBase K L).range)

theorem ideleClassNorm_index_eq_finrank_abelian :
    (OrdinaryIdeleClass.normToBase K L).range.index =
      Module.finrank K L := by
  rw [Subgroup.index_eq_card]
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) =
        Nat.card
          (Additive
            (IdeleClassGroup K ⧸
              (OrdinaryIdeleClass.normToBase K L).range)) :=
      (Nat.card_congr Additive.toMul).symm
    _ = Nat.card (Additive (Gal(L / K))) :=
      Nat.card_congr (globalNormResidueEquiv K L).toEquiv
    _ = Nat.card (Gal(L / K)) :=
      Nat.card_congr Additive.toMul
    _ = Module.finrank K L :=
      IsGalois.card_aut_eq_finrank K L

@[simp]
theorem globalNormResidueMonoidHom_ker :
    (globalNormResidueMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase K L).range := by
  ext c
  change
    globalNormResidueMonoidHom K L c = 1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range
  exact globalNormResidueMonoidHom_eq_one_iff K L c

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SUnitKummerNormRealization
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom
open KummerTheory

variable {K : Type} [Field K] [NumberField K]

theorem fullSUnitKummerExtension_ideleClassNormRange_eq_powerLocalUnit
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let S := sUnitKummerNormSupport (K := K) n seed
    let E :=
      KummerTheory.fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S
    letI : FiniteDimensional K E :=
      KummerTheory.fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n
        (by exact_mod_cast n.ne_zero) hmu S
    letI : IsGalois K E :=
      KummerTheory.fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S
    letI : NumberField E :=
      NumberField.of_module_finite K E
    (OrdinaryIdeleClass.normToBase K E).range =
      ideleClassPowerLocalUnitSubgroup (K := K) n S ∅ := by
  classical
  dsimp only
  let S := sUnitKummerNormSupport (K := K) n seed
  let E :=
    KummerTheory.fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K E :=
    KummerTheory.fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S
  let : IsGalois K E :=
    KummerTheory.fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let : NumberField E :=
    NumberField.of_module_finite K E
  let r := totalPlaceCard (K := K) S
  let eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))) := by
    simpa only [E, r] using
      (KummerTheory.fullSUnitKummerExtensionGaloisEquivPiZMod
        (K := K) (Omega := Omega) n hnK hmu S)
  let : IsAbelianGalois K E :=
    { is_comm.comm := fun σ τ => by
        apply eG.injective
        simpa only [map_mul] using
          mul_comm (eG σ) (eG τ) }
  have harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal :=
    even_or_no_realInfinitePlace_of_primitiveRoots
      (K := K) n hmu hn
  have hAway :
      ∀ v, v ∉ S ∪ (∅ :
          Finset (HeightOneSpectrum (𝓞 K))) →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := E) v := by
    intro v hv
    have hvS : v ∉ S := by
      simpa only [Finset.union_empty] using hv
    have hnv :
        v.valuation K ((n : ℕ) : K) = 1 := by
      simpa only [S] using
        valuation_natCast_eq_one_of_not_mem_sUnitKummerNormSupport
          (K := K) n seed hvS
    simpa only [E] using
      (KummerTheory.fullSUnitKummerExtension_chosenFinitePlaceIsUnramified_of_not_mem
        (K := K) (Omega := Omega)
        n hnK hmu S v hvS hnv)
  have hPowerLeRelative :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n S ∅ ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range := by
    apply
      ideleClassPowerLocalUnitSubgroup_le_ideleClassNorm_range
        (K := K) (L := E) n r eG S ∅ harch
    · intro v hv
      simp at hv
    · exact hAway
  have hPowerLe :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n S ∅ ≤
        (OrdinaryIdeleClass.normToBase K E).range := by
    rw [
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := E)]
    exact hPowerLeRelative
  have hPowerIndex :
      (ideleClassPowerLocalUnitSubgroup
          (K := K) n S ∅).index =
        Module.finrank K E := by
    rw [Subgroup.index_eq_card]
    simpa only [S, E] using
      (card_ideleClassPowerLocalUnitQuotient_eq_finrank_fullSUnitKummerExtension
        (K := K) (Omega := Omega) n hmu seed)
  have hNormIndex :
      (OrdinaryIdeleClass.normToBase K E).range.index =
        Module.finrank K E :=
    Reciprocity.ideleClassNorm_index_eq_finrank_abelian K E
  apply
    (LubinTate.subgroup_eq_of_le_of_index_eq_of_ne_zero
      hPowerLe (hPowerIndex.trans hNormIndex.symm)
      (by
        rw [hPowerIndex]
        exact Nat.ne_of_gt Module.finrank_pos)).symm

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclotomicKummerNormDescent
section
open scoped Classical NumberField
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

local instance cyclotomicKummerNormDescent_neZero
    (n : ℕ+) : NeZero (n : ℕ) :=
  ⟨n.ne_zero⟩

noncomputable local instance
    cyclotomicKummerNormDescent_cyclotomicFiniteDimensional
    (n : ℕ+) :
    FiniteDimensional K (CyclotomicField (n : ℕ) K) :=
  IsCyclotomicExtension.finiteDimensional
    {(n : ℕ)} K (CyclotomicField (n : ℕ) K)

noncomputable local instance
    cyclotomicKummerNormDescent_cyclotomicIsGalois
    (n : ℕ+) :
    IsGalois K (CyclotomicField (n : ℕ) K) :=
  IsCyclotomicExtension.isGalois
    {(n : ℕ)} K (CyclotomicField (n : ℕ) K)

private theorem cyclotomicKummerNormDescent_primitiveRoots_nonempty
    (n : ℕ+) :
    (primitiveRoots (n : ℕ)
      (CyclotomicField (n : ℕ) K)).Nonempty := by
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension (n : ℕ) K).exists_isPrimitiveRoot
      (Set.mem_singleton (n : ℕ)) n.ne_zero
  exact ⟨ζ, (mem_primitiveRoots n.pos).2 hζ⟩

private theorem cyclotomicKummerNormDescent_natCast_ne_zero
    (n : ℕ+) :
    ((n : ℕ) : CyclotomicField (n : ℕ) K) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr n.ne_zero

noncomputable def cyclotomicKummerNormSupport
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let seedAbove :=
    finitePlacesAbove (K := K) (L := C) seed
  let canonicalAbove :=
    sUnitKummerNormSupport (K := C) n seedAbove
  exact seed ∪ canonicalAbove.image
    (fun W => finitePlaceBelow (K := K) W)

theorem subset_cyclotomicKummerNormSupport
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    seed ⊆ cyclotomicKummerNormSupport (K := K) n seed := by
  classical
  intro v hv
  simp only [cyclotomicKummerNormSupport]
  exact Finset.mem_union_left _ hv

noncomputable def cyclotomicKummerNormSupportAbove
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset
      (HeightOneSpectrum
        (𝓞 (CyclotomicField (n : ℕ) K))) := by
  let C := CyclotomicField (n : ℕ) K
  exact finitePlacesAbove (K := K) (L := C)
    (cyclotomicKummerNormSupport (K := K) n seed)

@[simp]
theorem mem_cyclotomicKummerNormSupportAbove_iff
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K)))
    (W :
      HeightOneSpectrum
        (𝓞 (CyclotomicField (n : ℕ) K))) :
    W ∈ cyclotomicKummerNormSupportAbove (K := K) n seed ↔
      finitePlaceBelow (K := K) W ∈
        cyclotomicKummerNormSupport (K := K) n seed := by
  let C := CyclotomicField (n : ℕ) K
  simpa only [cyclotomicKummerNormSupportAbove] using
    (mem_finitePlacesAbove_iff
      (K := K) (L := C)
      (cyclotomicKummerNormSupport (K := K) n seed) W)

theorem sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitKummerNormSupport
        (K := CyclotomicField (n : ℕ) K) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed) =
      cyclotomicKummerNormSupportAbove (K := K) n seed := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let seedAbove :=
    finitePlacesAbove (K := K) (L := C) seed
  let canonicalAbove :=
    sUnitKummerNormSupport (K := C) n seedAbove
  let baseSupport :=
    cyclotomicKummerNormSupport (K := K) n seed
  let saturatedAbove :=
    cyclotomicKummerNormSupportAbove (K := K) n seed
  have hcanonical :
      canonicalAbove ⊆ saturatedAbove := by
    intro W hW
    rw [show saturatedAbove =
      finitePlacesAbove (K := K) (L := C) baseSupport by
        rfl]
    rw [mem_finitePlacesAbove_iff]
    change finitePlaceBelow (K := K) W ∈
      seed ∪ canonicalAbove.image
        (fun V => finitePlaceBelow (K := K) V)
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨W, hW, rfl⟩)
  apply Finset.Subset.antisymm
  · intro W hW
    have hW' :
        (W ∈ saturatedAbove ∨
          W ∈ IdeleGroup.sufficientlyLargeFiniteSet (K := C)) ∨
          W ∈ chosenUnitFiniteSupport
            (K := C)
            (Units.mk0 ((n : ℕ) : C)
              (cyclotomicKummerNormDescent_natCast_ne_zero
                (K := K) n)) := by
      simpa only [sUnitKummerNormSupport, Finset.mem_union] using hW
    rcases hW' with (hWsat | hWlarge) | hWexp
    · exact hWsat
    · apply hcanonical
      simp only [canonicalAbove, sUnitKummerNormSupport,
        Finset.mem_union]
      exact Or.inl (Or.inr hWlarge)
    · apply hcanonical
      simp only [canonicalAbove, sUnitKummerNormSupport,
        Finset.mem_union]
      exact Or.inr hWexp
  · exact subset_sUnitKummerNormSupport
      (K := C) n saturatedAbove

@[simp]
theorem cyclotomicKummerNormSupport_idem
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    cyclotomicKummerNormSupport (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) =
      cyclotomicKummerNormSupport (K := K) n seed := by
  classical
  let C := CyclotomicField (n : ℕ) K
  let S := cyclotomicKummerNormSupport (K := K) n seed
  let SAbove :=
    cyclotomicKummerNormSupportAbove (K := K) n seed
  have hstable :
      sUnitKummerNormSupport (K := C) n SAbove = SAbove := by
    simpa only [C, SAbove] using
      sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
        (K := K) n seed
  apply Finset.Subset.antisymm
  · intro v hv
    change v ∈
      S ∪
        (sUnitKummerNormSupport (K := C) n SAbove).image
          (fun W => finitePlaceBelow (K := K) W) at hv
    rcases Finset.mem_union.mp hv with hvS | hvAbove
    · exact hvS
    · rw [hstable] at hvAbove
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hvAbove
      exact
        (mem_cyclotomicKummerNormSupportAbove_iff
          (K := K) n seed W).mp hW
  · exact subset_cyclotomicKummerNormSupport (K := K) n S

noncomputable abbrev cyclotomicFullSUnitKummerExtension
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IntermediateField
      (CyclotomicField (n : ℕ) K)
      (SeparableClosure (CyclotomicField (n : ℕ) K)) :=
  KummerTheory.fullSUnitKummerExtension
    (K := CyclotomicField (n : ℕ) K)
    (Omega := SeparableClosure (CyclotomicField (n : ℕ) K))
    n (sUnitKummerNormSupport
      (K := CyclotomicField (n : ℕ) K) n
      (cyclotomicKummerNormSupportAbove (K := K) n seed))

theorem cyclotomicFullSUnitKummerExtension_isGalois
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGalois
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) := by
  simpa only [cyclotomicFullSUnitKummerExtension] using
    (KummerTheory.fullSUnitKummerExtension_isGalois
      (K := CyclotomicField (n : ℕ) K)
      (Omega := SeparableClosure (CyclotomicField (n : ℕ) K))
      n (sUnitKummerNormSupport
        (K := CyclotomicField (n : ℕ) K) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed)))

theorem cyclotomicFullSUnitKummerExtension_finiteDimensional
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) := by
  let C := CyclotomicField (n : ℕ) K
  have hmu : (primitiveRoots (n : ℕ) C).Nonempty :=
    cyclotomicKummerNormDescent_primitiveRoots_nonempty
      (K := K) n
  have hnC : ((n : ℕ) : C) ≠ 0 :=
    cyclotomicKummerNormDescent_natCast_ne_zero
      (K := K) n
  simpa only [C, cyclotomicFullSUnitKummerExtension] using
    (KummerTheory.fullSUnitKummerExtension_finiteDimensional
      (K := C) (Omega := SeparableClosure C)
      n hnC hmu
      (sUnitKummerNormSupport (K := C) n
        (cyclotomicKummerNormSupportAbove (K := K) n seed)))

noncomputable local instance
    cyclotomicKummerNormDescent_kummerFiniteDimensional
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  cyclotomicFullSUnitKummerExtension_finiteDimensional
    (K := K) n seed

public theorem cyclotomicKummerNormDescent_kummerNumberField
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  NumberField.of_module_finite
    (CyclotomicField (n : ℕ) K)
    (cyclotomicFullSUnitKummerExtension (K := K) n seed)

private theorem
    cyclotomicFullSUnitKummerExtension_cyclotomicNormRange
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let C := CyclotomicField (n : ℕ) K
    let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    (OrdinaryIdeleClass.normToBase C E).range =
      ideleClassPowerLocalUnitSubgroup (K := C) n S' ∅ := by
  classical
  dsimp only
  let C := CyclotomicField (n : ℕ) K
  let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  have hmu : (primitiveRoots (n : ℕ) C).Nonempty :=
    cyclotomicKummerNormDescent_primitiveRoots_nonempty
      (K := K) n
  have hstable :
      sUnitKummerNormSupport (K := C) n S' = S' := by
    simpa only [C, S'] using
      sUnitKummerNormSupport_cyclotomicKummerNormSupportAbove
        (K := K) n seed
  have hNormCanonical :
      (OrdinaryIdeleClass.normToBase C E).range =
        ideleClassPowerLocalUnitSubgroup (K := C) n
          (sUnitKummerNormSupport (K := C) n S') ∅ := by
    simpa only [C, S', E, cyclotomicFullSUnitKummerExtension] using
      (fullSUnitKummerExtension_ideleClassNormRange_eq_powerLocalUnit
        (K := C) (Omega := SeparableClosure C)
        n hn hmu S')
  exact hNormCanonical.trans
    (congrArg
      (fun T => ideleClassPowerLocalUnitSubgroup (K := C) n T ∅)
      hstable)

noncomputable local instance
    cyclotomicKummerNormDescent_kummerAlgebraOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Algebra K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  ((algebraMap
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed)).comp
    (algebraMap K (CyclotomicField (n : ℕ) K))).toAlgebra

private noncomputable abbrev
    cyclotomicKummerNormDescent_kummerSMulOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    SMul K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  Algebra.toSMul
    (self := cyclotomicKummerNormDescent_kummerAlgebraOverBase
      (K := K) n seed)

private noncomputable abbrev
    cyclotomicKummerNormDescent_kummerModuleOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    Module K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  Algebra.toModule

private theorem
    cyclotomicKummerNormDescent_kummerScalarTower
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    IsScalarTower K
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    cyclotomicKummerNormDescent_kummerFiniteDimensionalOverBase
    (n : ℕ+)
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    FiniteDimensional K
      (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
  by
    let : IsScalarTower K
        (CyclotomicField (n : ℕ) K)
        (cyclotomicFullSUnitKummerExtension (K := K) n seed) :=
      cyclotomicKummerNormDescent_kummerScalarTower (K := K) n seed
    exact FiniteDimensional.trans K
      (CyclotomicField (n : ℕ) K)
      (cyclotomicFullSUnitKummerExtension (K := K) n seed)

theorem
    cyclotomicFullSUnitKummerExtension_ideleClassNormRange_le_powerLocalUnit
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    (OrdinaryIdeleClass.normToBase K E).range ≤
      ideleClassPowerLocalUnitSubgroup
        (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
  classical
  dsimp only
  let C := CyclotomicField (n : ℕ) K
  let S := cyclotomicKummerNormSupport (K := K) n seed
  let S' := cyclotomicKummerNormSupportAbove (K := K) n seed
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : IsScalarTower K C E :=
    cyclotomicKummerNormDescent_kummerScalarTower (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  have hNormC :
      (OrdinaryIdeleClass.normToBase C E).range =
        ideleClassPowerLocalUnitSubgroup (K := C) n S' ∅ :=
    cyclotomicFullSUnitKummerExtension_cyclotomicNormRange
      (K := K) n hn seed
  have hSupport :
      ∀ W : HeightOneSpectrum (𝓞 C),
        W ∈ S' ↔ finitePlaceBelow (K := K) W ∈ S := by
    intro W
    simpa only [C, S, S'] using
      (mem_cyclotomicKummerNormSupportAbove_iff
        (K := K) n seed W)
  rintro _ ⟨c, rfl⟩
  rw [← ordinaryIdeleClassNorm_tower
    (K := K) (M := C) (L := E) c]
  apply
    (ideleClassNorm_map_powerLocalUnitSubgroup_le_of_supports_above
      (K := K) (L := C) n S S' hSupport)
  refine ⟨OrdinaryIdeleClass.normToBase C E c, ?_, rfl⟩
  rw [← hNormC]
  exact ⟨c, rfl⟩

theorem
    cyclotomicFullSUnitKummerFiniteNormalClosure_ideleClassNormRange_le_powerLocalUnit
    (n : ℕ+)
    (hn : 1 < (n : ℕ))
    (seed : Finset (HeightOneSpectrum (𝓞 K))) :
    let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
    letI : NumberField E :=
      cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
    let F := finiteNormalClosure K E
    (OrdinaryIdeleClass.normToBase K F).range ≤
      ideleClassPowerLocalUnitSubgroup
        (K := K) n
        (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
  classical
  dsimp only
  let E := cyclotomicFullSUnitKummerExtension (K := K) n seed
  let : NumberField E :=
    cyclotomicKummerNormDescent_kummerNumberField (K := K) n seed
  let F := finiteNormalClosure K E
  calc
    (OrdinaryIdeleClass.normToBase K F).range ≤
        (OrdinaryIdeleClass.normToBase K E).range := by
      simpa only [F] using
        (finiteNormalClosure_ideleClassNorm_range_le_source
          (K := K) (L := E))
    _ ≤ ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
      simpa only [E] using
        (cyclotomicFullSUnitKummerExtension_ideleClassNormRange_le_powerLocalUnit
          (K := K) n hn seed)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteIndexNormClassField
section
open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain
open GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

noncomputable def closedFiniteIndexNormExponent
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    ℕ+ :=
  if H = ⊤ then 2
  else
    ⟨H.index,
      Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

theorem closedFiniteIndexNormExponent_eq_index
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex]
    (hH : H ≠ ⊤) :
    closedFiniteIndexNormExponent (K := K) H =
      ⟨H.index,
        Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩ := by
  change
    (if H = ⊤ then (2 : ℕ+) else
      H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)) =
      H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  exact ite_eq_right hH

theorem one_lt_closedFiniteIndexNormExponent
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    1 < (closedFiniteIndexNormExponent (K := K) H : ℕ) := by
  by_cases hH : H = ⊤
  · have hexponent : closedFiniteIndexNormExponent (K := K) H = (2 : ℕ+) := by
      change
        (if H = ⊤ then (2 : ℕ+) else
          H.index.toPNat (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)) =
          (2 : ℕ+)
      exact ite_eq_left hH
    have hvalue : (closedFiniteIndexNormExponent (K := K) H : ℕ) = 2 :=
      congrArg PNat.val hexponent
    rw [hvalue]
    decide
  · have hindex : (closedFiniteIndexNormExponent (K := K) H : ℕ) = H.index :=
      congrArg PNat.val (closedFiniteIndexNormExponent_eq_index (K := K) H hH)
    rw [hindex]
    exact Subgroup.one_lt_index_of_ne_top hH

noncomputable def closedFiniteIndexNormSeed
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support

noncomputable abbrev closedFiniteIndexNormCyclotomicField
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] : Type :=
  CyclotomicField
    (closedFiniteIndexNormExponent (K := K) H : ℕ) K

instance closedFiniteIndexNormExponentNeZero
    (H : Subgroup (IdeleClassGroup K))
    [H.FiniteIndex] :
    NeZero (closedFiniteIndexNormExponent (K := K) H : ℕ) :=
  ⟨(closedFiniteIndexNormExponent (K := K) H).ne_zero⟩

noncomputable instance
    closedFiniteIndexNormCyclotomicFieldIsCyclotomicExtension
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    IsCyclotomicExtension
      {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
      (closedFiniteIndexNormCyclotomicField (K := K) H) := by
  unfold closedFiniteIndexNormCyclotomicField
  exact
    CyclotomicField.isCyclotomicExtension
      (closedFiniteIndexNormExponent (K := K) H : ℕ) K

noncomputable instance
    closedFiniteIndexNormCyclotomicFieldFiniteDimensional
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  IsCyclotomicExtension.finiteDimensional
    {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

noncomputable instance closedFiniteIndexNormCyclotomicFieldNumberField
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    NumberField
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  NumberField.of_module_finite K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

noncomputable instance closedFiniteIndexNormCyclotomicFieldIsGalois
    (H : Subgroup (IdeleClassGroup K)) [H.FiniteIndex] :
    IsGalois K
      (closedFiniteIndexNormCyclotomicField (K := K) H) :=
  IsCyclotomicExtension.isGalois
    {(closedFiniteIndexNormExponent (K := K) H : ℕ)} K
    (closedFiniteIndexNormCyclotomicField (K := K) H)

noncomputable abbrev closedFiniteIndexNormKummerField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  cyclotomicFullSUnitKummerExtension
    (K := K) (closedFiniteIndexNormExponent (K := K) H)
    (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  unfold closedFiniteIndexNormCyclotomicField
    closedFiniteIndexNormKummerField
  exact
    cyclotomicFullSUnitKummerExtension_finiteDimensional
      (K := K) (closedFiniteIndexNormExponent (K := K) H)
      (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  unfold closedFiniteIndexNormCyclotomicField
    closedFiniteIndexNormKummerField
  exact
    cyclotomicFullSUnitKummerExtension_isGalois
      (K := K) (closedFiniteIndexNormExponent (K := K) H)
      (closedFiniteIndexNormSeed (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    NumberField (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  NumberField.of_module_finite
    (closedFiniteIndexNormCyclotomicField (K := K) H)
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldAlgebraOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  ((algebraMap
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed)).comp
    (algebraMap K
      (closedFiniteIndexNormCyclotomicField (K := K) H))).toAlgebra

noncomputable instance closedFiniteIndexNormKummerFieldSMulOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    SMul K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  Algebra.toSMul
    (self := closedFiniteIndexNormKummerFieldAlgebraOverBase H hclosed)

noncomputable instance closedFiniteIndexNormKummerFieldModuleOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module K (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  Algebra.toModule

noncomputable instance closedFiniteIndexNormKummerFieldScalarTower
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsScalarTower K
      (closedFiniteIndexNormCyclotomicField (K := K) H)
      (closedFiniteIndexNormKummerField (K := K) H hclosed) := by
  exact IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    closedFiniteIndexNormKummerFieldFiniteDimensionalOverBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormKummerField (K := K) H hclosed) :=
  FiniteDimensional.trans K
    (closedFiniteIndexNormCyclotomicField (K := K) H)
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable abbrev closedFiniteIndexNormAmbient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  finiteNormalClosure K
    (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormAmbientFiniteDimensional
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  infer_instance

noncomputable instance closedFiniteIndexNormAmbientNumberField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    NumberField (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  exact
    finiteNormalClosure_numberField K
      (closedFiniteIndexNormKummerField (K := K) H hclosed)

noncomputable instance closedFiniteIndexNormAmbientIsGalois
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois K (closedFiniteIndexNormAmbient (K := K) H hclosed) := by
  unfold closedFiniteIndexNormAmbient
  exact
    finiteNormalClosure_isGalois K
      (closedFiniteIndexNormKummerField (K := K) H hclosed)

theorem closedFiniteIndexSubgroup_has_finiteGaloisNormNeighborhood
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (OrdinaryIdeleClass.normToBase K
      (closedFiniteIndexNormAmbient (K := K) H hclosed)).range ≤ H := by
  classical
  let n := closedFiniteIndexNormExponent (K := K) H
  let seed := closedFiniteIndexNormSeed (K := K) H hclosed
  have hNormPower :
      (OrdinaryIdeleClass.normToBase K
        (closedFiniteIndexNormAmbient (K := K) H hclosed)).range ≤
        ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ := by
    simpa only [n, seed, closedFiniteIndexNormAmbient,
      closedFiniteIndexNormKummerField,
      closedFiniteIndexNormCyclotomicField] using
      (cyclotomicFullSUnitKummerFiniteNormalClosure_ideleClassNormRange_le_powerLocalUnit
        (K := K) n
        (one_lt_closedFiniteIndexNormExponent (K := K) H) seed)
  have hPower :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n
          (cyclotomicKummerNormSupport (K := K) n seed) ∅ ≤
        H := by
    by_cases hH : H = ⊤
    · simpa only [hH] using
        (le_top :
          ideleClassPowerLocalUnitSubgroup
              (K := K) n
              (cyclotomicKummerNormSupport (K := K) n seed) ∅ ≤
            (⊤ : Subgroup (IdeleClassGroup K)))
    · have hSeed :
          (RayClass.modulusInsideClosedFiniteIndex H hclosed).finitePart.support ⊆
            cyclotomicKummerNormSupport (K := K) n seed := by
        simpa only [seed, closedFiniteIndexNormSeed] using
          (subset_cyclotomicKummerNormSupport
            (K := K) n seed)
      have hIndexPower :=
        ideleClassPowerLocalUnitSubgroup_le_closedFiniteIndexSubgroup
          (K := K) H hclosed
          (cyclotomicKummerNormSupport (K := K) n seed) hSeed
      simpa only [n,
        closedFiniteIndexNormExponent_eq_index (K := K) H hH
      ] using hIndexPower
  exact hNormPower.trans hPower

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.AbstractFixedFieldGlobalNormResidue
section
open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open GlobalClassFields
open KummerTheory
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

noncomputable abbrev rationalEmbeddingSeparableClosureAlgebra
    {F : Type} [Field F] [Algebra ℚ F]
    (i : F →ₐ[ℚ] SeparableClosure ℚ) :
    Algebra F (SeparableClosure ℚ) :=
  i.toRingHom.toAlgebra

theorem exists_numberFieldEmbeddingComparisonAutomorphism
    {F : Type} [Field F] [NumberField F]
    (i j : F →ₐ[ℚ] SeparableClosure ℚ) :
    ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
      ∀ x : F, σ (i x) = j x := by
  let hAlgebra : Algebra F (SeparableClosure ℚ) :=
    rationalEmbeddingSeparableClosureAlgebra i
  let hScalarTower : IsScalarTower ℚ F (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let hSeparable : Algebra.IsSeparable F (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ F (SeparableClosure ℚ)
  obtain ⟨φ, hφ⟩ :=
    (IsSepClosed.surjective_domRestrict_of_isSeparable
      (K := ℚ) (L := F)
      (M := SeparableClosure ℚ)
      (E := SeparableClosure ℚ)) j
  let σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
    AlgEquiv.ofBijective φ
      (Normal.toIsAlgebraic.algHom_bijective₂
        φ (AlgHom.id ℚ (SeparableClosure ℚ))).1
  refine ⟨σ, ?_⟩
  intro x
  have hx :=
    congrArg (fun ψ : F →ₐ[ℚ] SeparableClosure ℚ => ψ x) hφ
  exact hx

noncomputable def numberFieldEmbeddingComparisonAutomorphism
    {F : Type} [Field F] [NumberField F]
    (i j : F →ₐ[ℚ] SeparableClosure ℚ) :
    SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ :=
  Classical.choose
    (exists_numberFieldEmbeddingComparisonAutomorphism i j)

@[simp]
theorem numberFieldEmbeddingComparisonAutomorphism_apply
    {F : Type} [Field F] [NumberField F]
    (i j : F →ₐ[ℚ] SeparableClosure ℚ)
    (x : F) :
    numberFieldEmbeddingComparisonAutomorphism i j (i x) =
      j x :=
  Classical.choose_spec
    (exists_numberFieldEmbeddingComparisonAutomorphism i j) x

set_option synthInstance.maxHeartbeats 300000 in
theorem conjugateClosedFixingSubgroup_embeddingRange
    {F : Type} [Field F] [NumberField F]
    (i j : F →ₐ[ℚ] SeparableClosure ℚ) :
    conjugateClosedSubgroup
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) i.fieldRange)
        (numberFieldEmbeddingComparisonAutomorphism j i) =
      RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) j.fieldRange := by
  let s :=
    numberFieldEmbeddingComparisonAutomorphism j i
  ext τ
  change
    τ ∈ conjugateClosedSubgroup
        (closedFixingSubgroup ℚ (SeparableClosure ℚ) i.fieldRange) s ↔
      τ ∈ closedFixingSubgroup ℚ (SeparableClosure ℚ) j.fieldRange
  rw [conjugateClosedSubgroup_mem]
  change
    s * τ * s.symm ∈ i.fieldRange.fixingSubgroup ↔
      τ ∈ j.fieldRange.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    rcases hx with ⟨y, rfl⟩
    have hi := h (i y) ⟨y, rfl⟩
    have hs :
        s (j y) = i y :=
      numberFieldEmbeddingComparisonAutomorphism_apply j i y
    change s (τ (s.symm (i y))) = i y at hi
    have hpre : s.symm (i y) = j y := by
      rw [← hs, s.symm_apply_apply]
    rw [hpre, ← hs] at hi
    exact s.injective hi
  · intro h x hx
    rcases hx with ⟨y, rfl⟩
    have hj := h (j y) ⟨y, rfl⟩
    have hs :
        s (j y) = i y :=
      numberFieldEmbeddingComparisonAutomorphism_apply j i y
    change s (τ (s.symm (i y))) = i y
    have hpre : s.symm (i y) = j y := by
      rw [← hs, s.symm_apply_apply]
    rw [hpre, hj, hs]

section EmbeddedNumberFieldRealization

local instance numberFieldEmbeddedIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F]
    : IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance numberFieldEmbeddedIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def numberFieldEmbeddedLowerEmbedding
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  j.comp (IsScalarTower.toAlgHom ℚ K L)

noncomputable abbrev numberFieldEmbeddedSeparableClosureAlgebra
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Algebra K (SeparableClosure ℚ) :=
  rationalEmbeddingSeparableClosureAlgebra
    (numberFieldEmbeddedLowerEmbedding K L j)

abbrev numberFieldEmbeddedBaseSubgroup
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedLowerEmbedding K L j).fieldRange

abbrev numberFieldEmbeddedTopSubgroup
    (_K L : Type) [Field L] [NumberField L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ) j.fieldRange

theorem numberFieldEmbeddedTopSubgroup_le_baseSubgroup
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    (numberFieldEmbeddedTopSubgroup K L j).toSubgroup ≤
      (numberFieldEmbeddedBaseSubgroup K L j).toSubgroup := by
  change
    j.fieldRange.fixingSubgroup ≤
      (numberFieldEmbeddedLowerEmbedding K L j).fieldRange.fixingSubgroup
  apply
    (numberFieldEmbeddedLowerEmbedding K L j).fieldRange.fixingSubgroup_le
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap K L y, rfl⟩

noncomputable def numberFieldEmbeddedSeparableClosureEquiv
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldEmbeddedSeparableClosureAlgebra K L j
    SeparableClosure K ≃ₐ[K] SeparableClosure ℚ := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K L j
  letI hScalarTower : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq'
      (numberFieldEmbeddedLowerEmbedding K L j).comp_algebraMap.symm
  letI hseparable : Algebra.IsSeparable K (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ K (SeparableClosure ℚ)
  letI hSepClosure : IsSepClosure K (SeparableClosure ℚ) :=
    ⟨IsSepClosure.sep_closed ℚ, hseparable⟩
  exact
    IsSepClosure.equiv K
      (SeparableClosure K) (SeparableClosure ℚ)

theorem numberFieldEmbeddedExtensionSubgroup_normal
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    (CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)).Normal := by
  let i := numberFieldEmbeddedLowerEmbedding K L j
  let hAlgebra : Algebra K (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K L j
  let e := numberFieldEmbeddedSeparableClosureEquiv K L j
  change
    (CyclicCohomology.extensionSubgroup
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange i))
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange j)) _).Normal
  exact ambientEmbeddedExtensionSubgroup_normal ℚ K L j e

noncomputable local instance
    numberFieldEmbeddedExtensionSubgroupNormal
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    (CyclicCohomology.extensionSubgroup
      (numberFieldEmbeddedBaseSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)).Normal :=
  numberFieldEmbeddedExtensionSubgroup_normal K L j

theorem numberFieldEmbeddedExtensionQuotient_finite
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Finite
      ((numberFieldEmbeddedBaseSubgroup K L j).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) := by
  let i := numberFieldEmbeddedLowerEmbedding K L j
  let hAlgebra : Algebra K (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K L j
  let e := numberFieldEmbeddedSeparableClosureEquiv K L j
  change
    Finite
      ((closedFixingSubgroup ℚ (SeparableClosure ℚ)
          (AlgHom.fieldRange i)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange i))
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange j)) _)
  exact ambientEmbeddedExtensionQuotient_finite ℚ K L j e

noncomputable local instance
    numberFieldEmbeddedExtensionQuotientFinite
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Finite
      ((numberFieldEmbeddedBaseSubgroup K L j).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  numberFieldEmbeddedExtensionQuotient_finite K L j

noncomputable abbrev numberFieldEmbeddedFiniteAbstractField
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  field := numberFieldEmbeddedBaseSubgroup K L j
  finite := by
    simpa only [numberFieldEmbeddedBaseSubgroup] using
      (ambientEmbeddedAbsoluteQuotientFinite
        ℚ K (numberFieldEmbeddedLowerEmbedding K L j))

noncomputable local instance
    numberFieldEmbeddedAbsoluteQuotientFinite
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (numberFieldEmbeddedBaseSubgroup K L j)
          (le_baseField
            (numberFieldEmbeddedBaseSubgroup K L j))) :=
  (numberFieldEmbeddedFiniteAbstractField K L j).finite

noncomputable abbrev numberFieldEmbeddedFiniteGaloisSubextension
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteGaloisSubextension
      (numberFieldEmbeddedBaseSubgroup K L j) where
  field := numberFieldEmbeddedTopSubgroup K L j
  below := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  normal := numberFieldEmbeddedExtensionSubgroup_normal K L j
  finite := numberFieldEmbeddedExtensionQuotient_finite K L j

noncomputable local instance
    numberFieldEmbeddedAbstractFixedFieldFiniteDimensional
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j)) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedBaseSubgroup K L j)
    (numberFieldEmbeddedAbsoluteQuotientFinite K L j)

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldFiniteDimensional
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedBaseSubgroup K L j)
    (numberFieldEmbeddedTopSubgroup K L j)
    (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)
    (numberFieldEmbeddedAbsoluteQuotientFinite K L j)
    (numberFieldEmbeddedExtensionQuotientFinite K L j)

local instance numberFieldEmbeddedAbstractFixedFieldScalarTower
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldAbsoluteFiniteDimensional
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedBaseSubgroup K L j))
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j))

noncomputable local instance
    numberFieldEmbeddedAbstractFixedFieldNumberField
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j)) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedBaseSubgroup K L j))

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldNumberField
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j))

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldRestrictScalarsFiniteDimensional
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteDimensional ℚ
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)).restrictScalars ℚ) := by
  change FiniteDimensional ℚ
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j))
  infer_instance

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldRestrictScalarsNumberField
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    NumberField
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)).restrictScalars ℚ) :=
  NumberField.of_module_finite ℚ _

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldRestrictScalarsAlgebra
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Algebra
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j))
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)).restrictScalars ℚ) :=
  (IntermediateField.inclusion
    (abstractFixedField_le ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j))).toRingHom.toAlgebra

noncomputable local instance
    numberFieldEmbeddedAbstractRelativeFixedFieldIsGalois
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldEmbeddedBaseSubgroup K L j)
    (numberFieldEmbeddedTopSubgroup K L j)
    (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)
    (numberFieldEmbeddedExtensionSubgroupNormal K L j)

noncomputable def
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    (numberFieldEmbeddedFiniteGaloisSubextension K L j).extensionQuotient ≃*
      Gal(L / K) := by
  let i := numberFieldEmbeddedLowerEmbedding K L j
  letI hAlgebra : Algebra K (SeparableClosure ℚ) :=
    numberFieldEmbeddedSeparableClosureAlgebra K L j
  let e := numberFieldEmbeddedSeparableClosureEquiv K L j
  let H₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change j.fieldRange.fixingSubgroup ≤ i.fieldRange.fixingSubgroup
    apply i.fieldRange.fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap K L y, rfl⟩
  letI : (CyclicCohomology.extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal ℚ K L j e
  change
    (H₀.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H₀ J₀ hJH) ≃*
      Gal(L / K)
  exact ambientEmbeddedExtensionQuotientEquivGaloisGroup ℚ K L j e

noncomputable def numberFieldEmbeddedAbstractBaseFieldEquiv
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    K ≃ₐ[ℚ]
      abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedBaseSubgroup K L j) :=
  (numberFieldEmbeddedLowerEmbedding K L j).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (InfiniteGalois.fixedField_fixingSubgroup
        (numberFieldEmbeddedLowerEmbedding K L j).fieldRange).symm)

noncomputable def numberFieldEmbeddedAbstractTopFieldEquiv
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    L ≃ₐ[ℚ]
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup
          K L j)).restrictScalars ℚ :=
  j.equivFieldRange.trans
    (IntermediateField.equivOfEq
      (InfiniteGalois.fixedField_fixingSubgroup j.fieldRange).symm)

@[simp]
theorem numberFieldEmbeddedAbstractFieldEquiv_algebraMap
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (x : K) :
    numberFieldEmbeddedAbstractTopFieldEquiv K L j
        (algebraMap K L x) =
      algebraMap
        (abstractFixedField ℚ (SeparableClosure ℚ)
          (numberFieldEmbeddedBaseSubgroup K L j))
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j))
        (numberFieldEmbeddedAbstractBaseFieldEquiv K L j x) := by
  apply Subtype.ext
  rfl

noncomputable def numberFieldEmbeddedIdeleClassEquivAmbientFixed
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Additive (IdeleClassGroup K) ≃+
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K L j) := by
  let H := numberFieldEmbeddedBaseSubgroup K L j
  exact
    (MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldEmbeddedAbstractBaseFieldEquiv K L j))).trans
      (rationalAbstractFixedFieldIdeleClassEquivFixed H)

noncomputable def
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K L j)
        (numberFieldEmbeddedTopSubgroup K L j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) := by
  let hnormal :=
    numberFieldEmbeddedExtensionSubgroupNormal K L j
  let H := numberFieldEmbeddedBaseSubgroup K L j
  let J := numberFieldEmbeddedTopSubgroup K L j
  let hJH :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  let fixedFieldEquiv :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      H J hJH hnormal
  let actualFieldEquiv :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
      (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
      (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j)
  exact
    fixedFieldEquiv.trans
      (MulEquiv.toAdditive actualFieldEquiv.symm)

private theorem numberFieldEmbeddedOrdinaryNormQuotientCongr_symm_mk
    {K₀ L₀ K₁ L₁ : Type}
    [Field K₀] [NumberField K₀]
    [Field L₀] [NumberField L₀] [Algebra K₀ L₀]
    [Field K₁] [NumberField K₁]
    [Field L₁] [NumberField L₁] [Algebra K₁ L₁]
    (eK : K₀ ≃ₐ[ℚ] K₁)
    (eL : L₀ ≃ₐ[ℚ] L₁)
    (h : ∀ x : K₀,
      eL (algebraMap K₀ L₀ x) =
        algebraMap K₁ L₁ (eK x))
    (c : IdeleClassGroup K₁) :
    (ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h).symm
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K₁ L₁).range c) =
      QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K₀ L₀).range
        ((ideleClassCongr eK).symm c) := by
  let e := ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h
  apply e.injective
  rw [e.apply_symm_apply,
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_mk,
    MulEquiv.apply_symm_apply]

private noncomputable def numberFieldEmbeddedFiniteNormClassPublicValue
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
        K L j
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)
          a)

private noncomputable def numberFieldEmbeddedFiniteNormClassExpectedValue
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  Additive.ofMul
    (QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range
      (Additive.toMul
        ((numberFieldEmbeddedIdeleClassEquivAmbientFixed K L j).symm a)))

private noncomputable def
    numberFieldEmbeddedFiniteNormClassDirectComparisonValue
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  let hnormal :=
    numberFieldEmbeddedExtensionSubgroupNormal K L j
  let H := numberFieldEmbeddedBaseSubgroup K L j
  let J := numberFieldEmbeddedTopSubgroup K L j
  let hJH :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  let fixedFieldEquiv :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      H J hJH hnormal
  let actualFieldEquiv :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
      (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
      (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j)
  exact
    MulEquiv.toAdditive actualFieldEquiv.symm
      (fixedFieldEquiv
        (finiteNormClass rationalIdeleClassRepresentation
          H J hJH a))

private theorem
    numberFieldEmbeddedFiniteNormClassPublicValue_eq_directComparison
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    numberFieldEmbeddedFiniteNormClassPublicValue K L j a =
      numberFieldEmbeddedFiniteNormClassDirectComparisonValue K L j a := by
  unfold numberFieldEmbeddedFiniteNormClassPublicValue
  unfold numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
  unfold numberFieldEmbeddedFiniteNormClassDirectComparisonValue
  rfl

private noncomputable def numberFieldEmbeddedActualNormClassRepresentativeValue
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  let H := numberFieldEmbeddedBaseSubgroup K L j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let actualFieldEquiv :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
      (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
      (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j)
  exact
    Additive.ofMul
      (actualFieldEquiv.symm
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase F E).range
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a))))

private theorem
    numberFieldEmbeddedFiniteNormClassDirectComparison_eq_actualValue
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    numberFieldEmbeddedFiniteNormClassDirectComparisonValue K L j a =
      numberFieldEmbeddedActualNormClassRepresentativeValue K L j a := by
  let hnormal := numberFieldEmbeddedExtensionSubgroupNormal K L j
  let H := numberFieldEmbeddedBaseSubgroup K L j
  let J := numberFieldEmbeddedTopSubgroup K L j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  let actualFieldEquiv :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
      (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
      (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j)
  have hfixed :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      H J hJH hnormal a
  unfold numberFieldEmbeddedFiniteNormClassDirectComparisonValue
  unfold numberFieldEmbeddedActualNormClassRepresentativeValue
  exact congrArg (MulEquiv.toAdditive actualFieldEquiv.symm) hfixed

private theorem numberFieldEmbeddedActualNormClassRepresentativeValue_eq_expected
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    numberFieldEmbeddedActualNormClassRepresentativeValue K L j a =
      numberFieldEmbeddedFiniteNormClassExpectedValue K L j a := by
  let H := numberFieldEmbeddedBaseSubgroup K L j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let actualFieldEquiv :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
      (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
      (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j)
  let c : IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a)
  unfold numberFieldEmbeddedActualNormClassRepresentativeValue
  unfold numberFieldEmbeddedFiniteNormClassExpectedValue
  change
    Additive.ofMul
        (actualFieldEquiv.symm
          (QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase F E).range c)) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range
          ((ideleClassCongr
            (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)).symm c))
  exact
    congrArg Additive.ofMul
      (numberFieldEmbeddedOrdinaryNormQuotientCongr_symm_mk
        (numberFieldEmbeddedAbstractBaseFieldEquiv K L j)
        (numberFieldEmbeddedAbstractTopFieldEquiv K L j)
        (numberFieldEmbeddedAbstractFieldEquiv_algebraMap K L j) c)

@[simp]
theorem
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)) :
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient K L j
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j) a) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range
          (Additive.toMul
            ((numberFieldEmbeddedIdeleClassEquivAmbientFixed K L j).symm a))) := by
  change
    numberFieldEmbeddedFiniteNormClassPublicValue K L j a =
      numberFieldEmbeddedFiniteNormClassExpectedValue K L j a
  exact
    (numberFieldEmbeddedFiniteNormClassPublicValue_eq_directComparison
      K L j a).trans
      ((numberFieldEmbeddedFiniteNormClassDirectComparison_eq_actualValue
        K L j a).trans
        (numberFieldEmbeddedActualNormClassRepresentativeValue_eq_expected
          K L j a))

@[simp]
theorem
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
    [FiniteDimensional K L] [IsGalois K L]
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (c : IdeleClassGroup K) :
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient K L j
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)
          (numberFieldEmbeddedIdeleClassEquivAmbientFixed
            K L j (Additive.ofMul c))) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) := by
  simpa only [AddEquiv.symm_apply_apply, toMul_ofMul] using
    (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      K L j
      (numberFieldEmbeddedIdeleClassEquivAmbientFixed
        K L j (Additive.ofMul c)))

variable [FiniteDimensional K L] [IsAbelianGalois K L]

noncomputable def
    numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Additive
      (Group.Abelianization
        (numberFieldEmbeddedFiniteGaloisSubextension K L j).extensionQuotient) ≃+
      Additive Gal(L / K) :=
  MulEquiv.toAdditive
    ((MulEquiv.abelianizationCongr
      (numberFieldEmbeddedExtensionQuotientEquivGaloisGroup K L j)).trans
        (Group.Abelianization.equivOfComm :
          Gal(L / K) ≃*
            Group.Abelianization Gal(L / K)).symm)

noncomputable def globalNormResidueEquivOfEmbedding
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃+
      Additive Gal(L / K) := by
  let eNorm :
      FiniteNormQuotient rationalIdeleClassRepresentation
          (numberFieldEmbeddedBaseSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup K L j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j) ≃+
        Additive
          (Group.Abelianization
            (numberFieldEmbeddedFiniteGaloisSubextension K L j).extensionQuotient) :=
    rationalCyclotomicDegreeData.normResidueSymbol
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      (numberFieldEmbeddedFiniteAbstractField K L j)
      (numberFieldEmbeddedFiniteGaloisSubextension K L j)
  exact
    (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
        K L j).symm.trans
      (eNorm.trans
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L j))

theorem globalNormResidueEquivOfEmbedding_finiteNormClass
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup K L j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)) :
    globalNormResidueEquivOfEmbedding K L j
        (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K L j x) =
      numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup K L j
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldEmbeddedFiniteAbstractField K L j)
          (numberFieldEmbeddedFiniteGaloisSubextension K L j) x) := by
  simp only [globalNormResidueEquivOfEmbedding, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

noncomputable def globalNormResidueMonoidHomOfEmbedding
    (j : L →ₐ[ℚ] SeparableClosure ℚ) :
    IdeleClassGroup K →* Gal(L / K) := by
  let e :
      (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquivOfEmbedding K L j)
  exact
    e.toMonoidHom.comp
      (QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range)

@[simp]
theorem globalNormResidueMonoidHomOfEmbedding_apply
    (j : L →ₐ[ℚ] SeparableClosure ℚ)
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHomOfEmbedding K L j c =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L j
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldEmbeddedFiniteAbstractField K L j)
            (numberFieldEmbeddedFiniteGaloisSubextension K L j)
            (finiteNormClass rationalIdeleClassRepresentation
              (numberFieldEmbeddedBaseSubgroup K L j)
              (numberFieldEmbeddedTopSubgroup K L j)
              (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L j)
              (numberFieldEmbeddedIdeleClassEquivAmbientFixed
                K L j (Additive.ofMul c))))) := by
  have hclass :=
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L j c
  change
    Additive.toMul
      (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
        K L j
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldEmbeddedFiniteAbstractField K L j)
          (numberFieldEmbeddedFiniteGaloisSubextension K L j)
          ((numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
            K L j).symm
            (Additive.ofMul
              (QuotientGroup.mk'
                (OrdinaryIdeleClass.normToBase K L).range c))))) =
      _
  rw [← hclass,
    (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
      K L j).symm_apply_apply]

omit [FiniteDimensional K L] [IsAbelianGalois K L] in

theorem numberFieldTowerIdeleClassEquivAmbientFixed_eq_embedded_standard :
    numberFieldTowerIdeleClassEquivAmbientFixed K L =
      numberFieldEmbeddedIdeleClassEquivAmbientFixed K L
        (numberFieldSeparableClosureEmbedding L) := by
  let j := numberFieldSeparableClosureEmbedding L
  have hBase :
      numberFieldTowerAbstractBaseFieldEquiv K L =
        numberFieldEmbeddedAbstractBaseFieldEquiv K L j := by
    rfl
  unfold numberFieldTowerIdeleClassEquivAmbientFixed
    numberFieldEmbeddedIdeleClassEquivAmbientFixed
  rw [hBase]
  dsimp only
  congr 1

private theorem numberFieldTowerNormResidueValue_eq_embedded_standard
    (c : IdeleClassGroup K) :
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L)
          (finiteNormClass rationalIdeleClassRepresentation
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
            (numberFieldTowerIdeleClassEquivAmbientFixed K L (Additive.ofMul c)))) =
      numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
        K L (numberFieldSeparableClosureEmbedding L)
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldEmbeddedFiniteAbstractField K L
            (numberFieldSeparableClosureEmbedding L))
          (numberFieldEmbeddedFiniteGaloisSubextension K L
            (numberFieldSeparableClosureEmbedding L))
          (finiteNormClass rationalIdeleClassRepresentation
            (numberFieldEmbeddedBaseSubgroup K L
              (numberFieldSeparableClosureEmbedding L))
            (numberFieldEmbeddedTopSubgroup K L
              (numberFieldSeparableClosureEmbedding L))
            (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K L
              (numberFieldSeparableClosureEmbedding L))
            (numberFieldEmbeddedIdeleClassEquivAmbientFixed K L
              (numberFieldSeparableClosureEmbedding L) (Additive.ofMul c)))) := by
  have hIdeleClassEquiv :
      numberFieldTowerIdeleClassEquivAmbientFixed K L =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed K L
          (numberFieldSeparableClosureEmbedding L) := by
    exact numberFieldTowerIdeleClassEquivAmbientFixed_eq_embedded_standard K L
  have hFiniteAbstractField :
      numberFieldTowerReciprocityFiniteAbstractField K L =
        numberFieldEmbeddedFiniteAbstractField K L
          (numberFieldSeparableClosureEmbedding L) := by
    rfl
  have hSubextension :
      numberFieldTowerFiniteGaloisSubextension K L =
        numberFieldEmbeddedFiniteGaloisSubextension K L
          (numberFieldSeparableClosureEmbedding L) := by
    rfl
  have hGaloisComparison :
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L =
        numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisGroup
          K L (numberFieldSeparableClosureEmbedding L) := by
    rfl
  simp only [← hGaloisComparison]
  cases hFiniteAbstractField
  cases hSubextension
  rw [← hIdeleClassEquiv]
  rfl

theorem globalNormResidueEquiv_eq_ofEmbedding_standard :
    globalNormResidueEquiv K L =
      globalNormResidueEquivOfEmbedding K L
        (numberFieldSeparableClosureEmbedding L) := by
  apply AddEquiv.ext
  intro q
  obtain ⟨c, hc⟩ :=
    QuotientGroup.mk'_surjective
      (OrdinaryIdeleClass.normToBase K L).range (Additive.toMul q)
  have hq :
      Additive.ofMul
          (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase K L).range c) = q :=
    Additive.toMul.injective hc
  rw [← hq]
  have hTower :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L c
  have hEmbedded :=
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L (numberFieldSeparableClosureEmbedding L) c
  conv_lhs =>
    rw [← hTower, globalNormResidueEquiv_finiteNormClass]
  conv_rhs =>
    rw [← hEmbedded, globalNormResidueEquivOfEmbedding_finiteNormClass]
  exact numberFieldTowerNormResidueValue_eq_embedded_standard K L c

theorem globalNormResidueMonoidHom_eq_ofEmbedding_standard :
    globalNormResidueMonoidHom K L =
      globalNormResidueMonoidHomOfEmbedding K L
        (numberFieldSeparableClosureEmbedding L) := by
  apply MonoidHom.ext
  intro c
  apply Additive.toMul.injective
  change
    globalNormResidueEquiv K L
        (Additive.ofMul
          (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase K L).range c)) =
      globalNormResidueEquivOfEmbedding K L
        (numberFieldSeparableClosureEmbedding L)
        (Additive.ofMul
          (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase K L).range c))
  exact congrArg
    (fun e :
      Additive
          (IdeleClassGroup K ⧸
            (OrdinaryIdeleClass.normToBase K L).range) ≃+
        Additive (Gal(L / K)) =>
      e (Additive.ofMul
        (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase K L).range c)))
    (globalNormResidueEquiv_eq_ofEmbedding_standard K L)

end EmbeddedNumberFieldRealization

section EmbeddedNumberFieldRestriction

variable
    (K K' L L' : Type)
    [Field K] [NumberField K]
    [Field K'] [NumberField K']
    [Field L] [NumberField L]
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K L] [Algebra K L']
    [Algebra K' L'] [Algebra L L']
    [IsScalarTower K K' L'] [IsScalarTower K L L']

theorem numberFieldEmbeddedBaseSubgroup_le_of_tower
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
      j.comp (IsScalarTower.toAlgHom ℚ L L')
    (numberFieldEmbeddedBaseSubgroup K' L' j).toSubgroup ≤
      (numberFieldEmbeddedBaseSubgroup K L jLower).toSubgroup := by
  dsimp only
  change
    (numberFieldEmbeddedLowerEmbedding K' L' j).fieldRange.fixingSubgroup ≤
      (numberFieldEmbeddedLowerEmbedding K L
        (j.comp (IsScalarTower.toAlgHom ℚ L L'))).fieldRange.fixingSubgroup
  apply
    (numberFieldEmbeddedLowerEmbedding K L
      (j.comp (IsScalarTower.toAlgHom ℚ L L'))).fieldRange.fixingSubgroup_le
  intro x hx
  rcases hx with ⟨y, rfl⟩
  refine ⟨algebraMap K K' y, ?_⟩
  change
    j (algebraMap K' L' (algebraMap K K' y)) =
      j (algebraMap L L' (algebraMap K L y))
  rw [← IsScalarTower.algebraMap_apply K K' L',
    ← IsScalarTower.algebraMap_apply K L L']

omit [Field K] [NumberField K]
    [Field K'] [NumberField K']
    [Algebra K K'] [Algebra K L] [Algebra K L'] [Algebra K' L']
    [IsScalarTower K K' L'] [IsScalarTower K L L'] in

theorem numberFieldEmbeddedTopSubgroup_le_of_tower
    (j : L' →ₐ[ℚ] SeparableClosure ℚ) :
    let jLower : L →ₐ[ℚ] SeparableClosure ℚ :=
      j.comp (IsScalarTower.toAlgHom ℚ L L')
    (numberFieldEmbeddedTopSubgroup K' L' j).toSubgroup ≤
      (numberFieldEmbeddedTopSubgroup K L jLower).toSubgroup := by
  dsimp only
  change
    j.fieldRange.fixingSubgroup ≤
      (j.comp
        (IsScalarTower.toAlgHom ℚ L L')).fieldRange.fixingSubgroup
  apply
    (j.comp
      (IsScalarTower.toAlgHom ℚ L L')).fieldRange.fixingSubgroup_le
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap L L' y, rfl⟩

end EmbeddedNumberFieldRestriction

variable
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension K.field)

local instance abstractFixedFieldBaseQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K.field (le_baseField K.field)) :=
  K.finite

local instance abstractFixedFieldRelativeQuotientFinite :
    Finite
      (K.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K.field L.field L.below) :=
  L.finite

local instance abstractFixedFieldRelativeQuotientIsMulCommutative :
    IsMulCommutative L.extensionQuotient :=
  L.commutative

noncomputable local instance abstractFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K.field K.finite

noncomputable local instance abstractRelativeFixedFieldFiniteDimensional :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below K.finite L.finite

local instance abstractFixedFieldRelativeScalarTower :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance abstractRelativeFixedFieldAbsoluteFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance abstractFixedFieldNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)

local instance
    abstractFixedFieldIdeleClassGroupIsMulCommutative :
    IsMulCommutative
      (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

noncomputable local instance abstractRelativeFixedFieldNumberField :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance
    abstractRelativeFixedFieldIsGalois :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    K.field L.field L.below L.normal

noncomputable local instance abstractRelativeFixedFieldIsAbelianGalois :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L

local instance
    abstractFixedFieldIdeleClassNormRangeNormal :
    ((OrdinaryIdeleClass.normToBase
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below)).range).Normal := by
  infer_instance

noncomputable def
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    Additive
        (Group.Abelianization
          (FiniteGaloisSubextension.extensionQuotient
            L.toFiniteGaloisExtension)) ≃+
      Additive (Gal(E / F)) := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let e :
      L.extensionQuotient ≃*
        Gal(E / F) :=
    L.extensionQuotientMulEquiv.trans
      (abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        K.field L.field L.below L.normal)
  exact
    MulEquiv.toAdditive
      ((Group.Abelianization.equivOfComm :
          L.extensionQuotient ≃*
            Group.Abelianization L.extensionQuotient).symm.trans e)

noncomputable def abstractFixedFieldGlobalNormResidueEquiv :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    Additive
        (IdeleClassGroup F ⧸
          (OrdinaryIdeleClass.normToBase F E).range) ≃+
      Additive (Gal(E / F)) := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let eNorm :
      FiniteNormQuotient rationalIdeleClassRepresentation
          K.field L.field L.below ≃+
        Additive
          (Group.Abelianization L.toFiniteGaloisExtension.extensionQuotient) :=
    rationalCyclotomicDegreeData.normResidueSymbol
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      K L.toFiniteGaloisExtension
  exact
    (rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        K.field L.field L.below L.normal).symm.trans
      (eNorm.trans
        (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
          K L))

public noncomputable def abstractFixedFieldFiniteNormResidueGaloisEquiv :
    FiniteNormQuotient rationalIdeleClassRepresentation
        K.field L.field L.below ≃+
      Additive
        (Gal(
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below) /
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) := by
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        K.field L.field L.below) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      K.field L.field L.below
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        K.field L.field L.below)
      (Additive
        (Group.Abelianization
          L.toFiniteGaloisExtension.extensionQuotient))
      (Additive
        (Gal(
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below) /
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field))))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        K L.toFiniteGaloisExtension)
      (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
        K L)

noncomputable def ambientFixedGlobalNormResidueAddMonoidHom :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field →+
      Additive (Gal(E / F)) := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  exact
    (abstractFixedFieldFiniteNormResidueGaloisEquiv K L).toAddMonoidHom.comp
      (finiteNormClassHom rationalIdeleClassRepresentation
        K.field L.field L.below)

public noncomputable def abstractFixedFieldIdeleClassToAmbientFixedMonoidHom :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    IdeleClassGroup F →*
      Multiplicative
        (ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K.field) :=
  (rationalAbstractFixedFieldIdeleClassEquivFixed
    K.field).toAddMonoidHom.toMultiplicativeRight

noncomputable def abstractFixedFieldGlobalNormResidueMonoidHom :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    IdeleClassGroup F →* Gal(E / F) :=
  (ambientFixedGlobalNormResidueAddMonoidHom K L).toMultiplicative.comp
    (abstractFixedFieldIdeleClassToAmbientFixedMonoidHom K)

private theorem ambientFixedGlobalNormResidueAddMonoidHom_apply
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field) :
    ambientFixedGlobalNormResidueAddMonoidHom K L a =
      abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
        K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          K L.toFiniteGaloisExtension
          (finiteNormClass rationalIdeleClassRepresentation
            K.field L.field L.below a)) := by
  change
    abstractFixedFieldFiniteNormResidueGaloisEquiv K L
        (finiteNormClass rationalIdeleClassRepresentation
          K.field L.field L.below a) = _
  rfl

private theorem abstractFixedFieldGlobalNormResidueMonoidHom_apply :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) K.field
    ∀ c : IdeleClassGroup F,
      abstractFixedFieldGlobalNormResidueMonoidHom K L c =
        Additive.toMul
          (ambientFixedGlobalNormResidueAddMonoidHom K L
            ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
              (Additive.ofMul c))) := by
  dsimp only
  intro c
  rfl

@[simp]
theorem abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field) :
    abstractFixedFieldGlobalNormResidueMonoidHom K L
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed
            K.field).symm a)) =
      Additive.toMul
        (ambientFixedGlobalNormResidueAddMonoidHom K L a) := by
  rw [abstractFixedFieldGlobalNormResidueMonoidHom_apply]
  change
    Additive.toMul
        (ambientFixedGlobalNormResidueAddMonoidHom K L
          ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
            ((rationalAbstractFixedFieldIdeleClassEquivFixed
              K.field).symm a))) =
      Additive.toMul
        (ambientFixedGlobalNormResidueAddMonoidHom K L a)
  rw [(rationalAbstractFixedFieldIdeleClassEquivFixed
    K.field).apply_symm_apply]

private theorem ambientFixedGlobalNormResidueAddMonoidHom_eq_zero_iff
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field) :
    ambientFixedGlobalNormResidueAddMonoidHom K L a = 0 ↔
      finiteNormClass rationalIdeleClassRepresentation
        K.field L.field L.below a = 0 := by
  rw [ambientFixedGlobalNormResidueAddMonoidHom_apply]
  change
    abstractFixedFieldFiniteNormResidueGaloisEquiv K L
        (finiteNormClass rationalIdeleClassRepresentation
        K.field L.field L.below a) = 0 ↔
      finiteNormClass rationalIdeleClassRepresentation
        K.field L.field L.below a = 0
  exact
    (abstractFixedFieldFiniteNormResidueGaloisEquiv K L).map_eq_zero_iff

private theorem
    rationalAbstractFixedFieldIdeleClassEquivFixed_mem_finiteNormSubgroup_iff
    (c : IdeleClassGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :
    (rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
          (Additive.ofMul c) ∈
        finiteNormSubgroup rationalIdeleClassRepresentation
          K.field L.field L.below ↔
      c ∈
        (OrdinaryIdeleClass.normToBase
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below)).range := by
  let eK := rationalAbstractFixedFieldIdeleClassEquivFixed K.field
  let S :=
    finiteNormSubgroup rationalIdeleClassRepresentation
      K.field L.field L.below
  let N :=
    (OrdinaryIdeleClass.normToBase
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below)).range
  have hmap :=
    map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      K.field L.field L.below L.normal
  have hmem :
      Additive.ofMul c ∈ S.map eK.symm.toAddMonoidHom ↔
        Additive.ofMul c ∈ N.toAddSubgroup :=
    Iff.of_eq (congrArg
      (fun T : AddSubgroup (Additive (IdeleClassGroup
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) =>
        Additive.ofMul c ∈ T) hmap)
  change eK (Additive.ofMul c) ∈ S ↔ Additive.ofMul c ∈ N.toAddSubgroup
  constructor
  · intro hc
    have hmapped :
        Additive.ofMul c ∈ S.map eK.symm.toAddMonoidHom :=
      ⟨eK (Additive.ofMul c), hc, eK.symm_apply_apply _⟩
    exact hmem.mp hmapped
  · intro hc
    have hmapped :
        Additive.ofMul c ∈ S.map eK.symm.toAddMonoidHom := by
      exact hmem.mpr hc
    rcases hmapped with ⟨a, ha, hac⟩
    have hea : a = eK (Additive.ofMul c) :=
      (eK.apply_symm_apply a).symm.trans (congrArg eK hac)
    exact hea ▸ ha

@[simp]
theorem abstractFixedFieldGlobalNormResidueMonoidHom_eq_one_iff
    (c : IdeleClassGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) K.field)) :
      abstractFixedFieldGlobalNormResidueMonoidHom K L c = 1 ↔
        c ∈
          (OrdinaryIdeleClass.normToBase
            (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
            (abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) L.below)).range := by
  calc
    abstractFixedFieldGlobalNormResidueMonoidHom K L c = 1
        ↔ abstractFixedFieldGlobalNormResidueMonoidHom K L
            (Additive.toMul
              ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field).symm
                ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
                  (Additive.ofMul c)))) = 1 := by
          rw [(rationalAbstractFixedFieldIdeleClassEquivFixed
            K.field).symm_apply_apply]
          rfl
    _ ↔ Additive.toMul
          (ambientFixedGlobalNormResidueAddMonoidHom K L
            ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
              (Additive.ofMul c))) = 1 := by
          exact Iff.of_eq (congrArg (fun g => g = 1)
            (abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply K L
              ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
                (Additive.ofMul c))))
    _ ↔ ambientFixedGlobalNormResidueAddMonoidHom K L
          ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
            (Additive.ofMul c)) = 0 :=
      toMul_eq_one
    _ ↔ finiteNormClass rationalIdeleClassRepresentation
          K.field L.field L.below
          ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
            (Additive.ofMul c)) = 0 :=
      ambientFixedGlobalNormResidueAddMonoidHom_eq_zero_iff K L _
    _ ↔ (rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
          (Additive.ofMul c) ∈
          finiteNormSubgroup rationalIdeleClassRepresentation
            K.field L.field L.below :=
      finiteNormClass_eq_zero_iff rationalIdeleClassRepresentation
        K.field L.field L.below _
    _ ↔ c ∈
          (OrdinaryIdeleClass.normToBase
            (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
            (abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) L.below)).range :=
      rationalAbstractFixedFieldIdeleClassEquivFixed_mem_finiteNormSubgroup_iff
        K L c

private theorem ambientFixedGlobalNormResidueAddMonoidHom_surjective :
    Function.Surjective
      (ambientFixedGlobalNormResidueAddMonoidHom K L) := by
  intro y
  obtain ⟨z, hz⟩ :=
    (abstractFixedFieldFiniteNormResidueGaloisEquiv K L).surjective y
  obtain ⟨a, ha⟩ :=
    finiteNormClass_surjective rationalIdeleClassRepresentation
      K.field L.field L.below z
  refine ⟨a, ?_⟩
  rw [ambientFixedGlobalNormResidueAddMonoidHom_apply, ha]
  exact hz

theorem abstractFixedFieldGlobalNormResidueMonoidHom_surjective :
    Function.Surjective
      (abstractFixedFieldGlobalNormResidueMonoidHom K L) := by
  intro y
  obtain ⟨a, ha⟩ :=
    ambientFixedGlobalNormResidueAddMonoidHom_surjective K L
      (Additive.ofMul y)
  refine
    ⟨Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed K.field).symm a), ?_⟩
  rw [abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply, ha]
  rfl

@[simp]
theorem abstractFixedFieldGlobalNormResidueMonoidHom_ker :
    (abstractFixedFieldGlobalNormResidueMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase
        (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
        (abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) L.below)).range := by
  ext c
  change
    abstractFixedFieldGlobalNormResidueMonoidHom K L c = 1 ↔
      c ∈
        (OrdinaryIdeleClass.normToBase
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
          (abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below)).range
  exact
    abstractFixedFieldGlobalNormResidueMonoidHom_eq_one_iff
      K L c

end Reciprocity
end GlobalClassFieldTheory
end
end


-- Catalan.Thaine.PrimaryGoodLift
section
noncomputable section
namespace Catalan.Thaine

lemma exists_good_primary_power
    (R : Type*) [Ring R] (S : Type*) [CommRing S] [Finite S] [IsReduced S]
    (q : ℕ) [Fact q.Prime] [CharP S q] (red : R →+* S)
    (A : Type*) [AddCommGroup A] [Finite A] (rho : R →+* Module.End ℤ A)
    (Theta : R) (hTheta : ∀ a : A, ∃ b : A, rho Theta a = q • b) :
    ∃ n : ℕ, 0 < n ∧ red (Theta ^ n) = red Theta ∧
      ∀ a : A, (∃ k : ℕ, (q ^ k) • a = 0) → rho (Theta ^ n) a = 0 := by
  obtain ⟨N, hN⟩ := exists_primary_action_nilpotence A q (rho Theta) hTheta
  obtain ⟨m, hm, hfix⟩ := exists_large_frobenius_fixed_power S q (red Theta) N
  refine ⟨q ^ m, pow_pos (Fact.out : q.Prime).pos _, ?_, ?_⟩
  · simpa only [map_pow] using hfix
  · intro a ha
    rw [map_pow]
    exact hN (q ^ m) hm a ha

end Catalan.Thaine
end
end


-- Catalan.Classical.Euler.QuarticThree
section
namespace Catalan.Euler

lemma quartic_pell_three (x y : ℤ) (h : x ^ 4 - 3 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0
 := by
  have hxcast : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hycast : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
    simp only [Int.natCast_natAbs, sq_abs]
  have hcomplete : (((x.natAbs ^ 2 : ℕ) : ℤ)) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    rw [hxcast, hycast]
    nlinarith only [h]
  obtain ⟨n, hnX, _⟩ := pell_complete (x.natAbs ^ 2) y.natAbs hcomplete
  have hX : (pellX n : ℤ) = x ^ 2 := by rw [← hnX, hxcast]
  have hnEven : Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · obtain ⟨j, hj⟩ := ho
      have hh := hX
      rw [hj, pell_x_odd, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hh
      have hs := sq_sub_sq_eq_one x ((pellY j + pellY (j + 1) : ℕ) : ℤ)
        (by nlinarith only [hh])
      have hzero : pellY j + pellY (j + 1) = 0 := by exact_mod_cast hs.2
      have hpos := pell_y_pos (j + 1) (by omega)
      omega
  obtain ⟨k, hk⟩ := hnEven
  have hn2 : n = 2 * k := by omega
  have hdouble : (pellX (2 * k) : ℤ) + 1 = 2 * (pellX k : ℤ) ^ 2 := by
    exact_mod_cast pell_x_double k
  have hX2 : (pellX (2 * k) : ℤ) = x ^ 2 := by simpa only [hn2] using hX
  have hnegative : 2 * (pellX k : ℤ) ^ 2 - x ^ 2 = 1 := by
    nlinarith only [hdouble, hX2]
  have hkOdd : Odd (pellX k) := by
    have hmod : (2 : ZMod 4) * (pellX k : ZMod 4) ^ 2 - (x : ZMod 4) ^ 2 = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        using congrArg (fun z : ℤ => (z : ZMod 4)) hnegative
    have hfinite : ∀ a b : ZMod 4, 2 * a ^ 2 - b ^ 2 = 1 → a.val % 2 = 1 := by decide
    have hv := hfinite (pellX k : ZMod 4) (x : ZMod 4) hmod
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at hv
    exact Nat.odd_iff.mpr hv
  obtain ⟨m, hm⟩ := (pell_x_odd_iff k).mp hkOdd
  have hk2 : k = 2 * m := by omega
  have hdoublem : (pellX k : ℤ) + 1 = 2 * (pellX m : ℤ) ^ 2 := by
    rw [hk2]
    exact_mod_cast pell_x_double m
  obtain ⟨a, b, ha, _, hab, hforms⟩ :=
    negative_pell_two_param (pellX k : ℤ) |x| (Int.natCast_nonneg _) (abs_nonneg _)
      (by simpa only [sq_abs] using hnegative)
  have hasq : ∃ A : ℤ, 0 ≤ A ∧ a = A ^ 2 := by
    rcases hforms with hplus | hminus
    · have hcop : IsCoprime a (a + b) := by
        refine ⟨a + 2 * b, -2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a + b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hplus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a + b) (pellX m : ℤ) ha hcop hprod
    · have hcop : IsCoprime a (a - b) := by
        refine ⟨a - 2 * b, 2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a - b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hminus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a - b) (pellX m : ℤ) ha hcop hprod
  obtain ⟨A, _, haA⟩ := hasq
  have hquartic : A ^ 4 - 2 * b ^ 2 = 1 := by
    rw [haA] at hab
    nlinarith only [hab]
  obtain ⟨hA, hb0⟩ := quartic_pell_two A b hquartic
  have ha1 : a = 1 := by
    rcases hA with hA | hA <;> simp only [hA] at haA <;> norm_num at haA ⊢ <;> exact haA
  have hXk : (pellX k : ℤ) = 1 := by
    rcases hforms with hplus | hminus
    · simpa [ha1, hb0] using hplus
    · simpa [ha1, hb0] using hminus
  have hx2 : x ^ 2 = 1 := by nlinarith only [hnegative, hXk]
  have hxpm := (sq_sub_sq_eq_one x 0 (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hx2)).1
  refine ⟨hxpm, ?_⟩
  nlinarith only [h, hx2, sq_nonneg y]

end Catalan.Euler
end


-- Catalan.Classical.KoChao.PellDivisibility
section
namespace Catalan.KoChao

lemma square_base_positive_even
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : 0 < y ∧ Even y ∧ Odd x := by
  have ho : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hyPow : 0 ≤ y ^ q := by have := sq_pos_of_ne_zero hx; omega
  have hyNonneg : 0 ≤ y := ho.pow_le_pow.mp (by
    simpa only [zero_pow hq.ne_zero] using hyPow)
  have hypos : 0 < y := lt_of_le_of_ne hyNonneg (Ne.symm hy)
  have hX : 1 < |x| := by
    have hyPowOne : (1 : ℤ) ≤ y ^ q := one_le_pow₀ (by omega : (1 : ℤ) ≤ y)
    nlinarith [sq_abs x, abs_nonneg x]
  have hyEven : Even y := by
    by_contra hn
    have hnot : ¬ (2 : ℤ) ∣ y := fun hd => hn (even_iff_two_dvd.mpr hd)
    have hpos : |x| ^ 2 = y ^ q + 1 := by simpa only [sq_abs] using h
    have hneg : (-|x|) ^ 2 = y ^ q + 1 := by simpa only [neg_sq, sq_abs] using h
    obtain ⟨a, _, ha⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 |x| y hy hpos hnot
    obtain ⟨b, _, hb⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 (-|x|) y hy hneg hnot
    have hb' : |x| + 1 = (-b) ^ q := by rw [ho.neg_pow]; omega
    have haPos : 1 ≤ a := by
      have hpowPos : (0 : ℤ) ^ q < a ^ q := by rw [zero_pow hq.ne_zero]; omega
      have := ho.pow_lt_pow.mp hpowPos
      omega
    have hab : a < -b := ho.pow_lt_pow.mp (by omega)
    have hmon : (a + 1) ^ q ≤ (-b) ^ q := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap q a haPos
    have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    omega
  refine ⟨hypos, hyEven, ?_⟩
  have hxsq : Odd (x ^ 2) := by rw [h]; exact (hyEven.pow_of_ne_zero hq.ne_zero).add_one
  exact (Int.odd_pow' (by decide : 2 ≠ 0)).mp hxsq

lemma square_base_q_dvd_x
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (q : ℤ) ∣ x := by
  obtain ⟨hypos, hyEven, _⟩ := square_base_positive_even q hq hq2 x y hx hy h
  have ho : Odd q := hq.odd_of_ne_two hq2
  by_contra hqx
  let Q : ℤ := casselsCyclo q (-y)
  have hprod : (y + 1) * Q = x ^ 2 := by
    have hh := int_pow_sub_one_factor q (-y)
    rw [ho.neg_pow] at hh
    change -y ^ q - 1 = (-y - 1) * Q at hh
    nlinarith only [hh, h]
  have hgcd : Int.gcd (y + 1) Q = 1 := by
    rcases gcd_x_sub_one_cyclotomic q hq (-y) with hg | hg
    · have he : -y - 1 = -(y + 1) := by ring
      simpa only [he, Int.neg_gcd, Q] using hg
    · have hqA : (q : ℤ) ∣ y + 1 := by
        have hd := Int.gcd_dvd_left (-y - 1) (casselsCyclo q (-y))
        rw [hg] at hd
        have he : -y - 1 = -(y + 1) := by ring
        rwa [he, dvd_neg] at hd
      have hqpow : (q : ℤ) ∣ x ^ 2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hqA Q
      exact (hqx (cassels_prime_dvd_of_dvd_pow q hq x 2 hqpow)).elim
  obtain ⟨r, hr0, hroot⟩ := Euler.sq_of_nonneg_coprime_product (y + 1) Q x
    (by omega) (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hprod
  let D : ℕ := y.natAbs
  let u : ℕ := r.natAbs
  have hD : (D : ℤ) = y := by
    dsimp only [D]
    rw [Int.natCast_natAbs, abs_of_nonneg hypos.le]
  have hu : (u : ℤ) = r := by
    dsimp only [u]
    rw [Int.natCast_natAbs, abs_of_nonneg hr0]
  have hDpos : 0 < D := by exact_mod_cast (hD ▸ hypos : (0 : ℤ) < D)
  have hDeven : Even D := hyEven.natAbs
  have hDu : D + 1 = u ^ 2 := by
    have he : (D : ℤ) + 1 = (u : ℤ) ^ 2 := by rw [hD, hu]; exact hroot
    exact_mod_cast he
  have hu1 : 1 < u := by nlinarith only [hDu, hDpos]
  have hcop : u.Coprime D := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have hd := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u D) u) (Nat.gcd_dvd_right u D)
    have he : u * u = D + 1 := by nlinarith only [hDu]
    rwa [he, Nat.add_sub_cancel_left] at hd
  let k : ℕ := (q - 1) / 2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hkpos : 0 < k := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hqk : q = 2 * k + 1 := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hnat : x.natAbs ^ 2 = D ^ q + 1 := by
    have he : (x.natAbs : ℤ) ^ 2 = (D : ℤ) ^ q + 1 := by
      rw [Int.natCast_natAbs, sq_abs, hD]
      exact h
    exact_mod_cast he
  have hdiscr : u * u - 1 = D := by
    have he : u * u = D + 1 := by nlinarith only [hDu]
    omega
  have hpow : D ^ q = D * (D ^ k) * (D ^ k) := by
    rw [hqk, pow_succ, Nat.mul_comm 2 k, pow_mul]
    ring
  have hpell : x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1 := by
    rw [hdiscr]
    rw [pow_two, hpow] at hnat
    omega
  obtain ⟨n, _, hyn⟩ : ∃ n : ℕ,
      x.natAbs = Pell.xn hu1 n ∧ D ^ k = Pell.yn hu1 n := by
    apply Pell.eq_pell hu1
    change x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1
    exact hpell
  have htwo : 2 ∣ Pell.yn hu1 n := by
    rw [← hyn]
    exact even_iff_two_dvd.mp (hDeven.pow_of_ne_zero hkpos.ne')
  have hnEven : 2 ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((Pell.yn_modEq_two hu1 n).symm.trans (Nat.modEq_zero_iff_dvd.mpr htwo))
  have hdiv := (Pell.y_dvd_iff hu1 2 n).mpr hnEven
  have hy2 : Pell.yn hu1 2 = 2 * u := by
    simpa only [Pell.xn_one, Pell.yn_one, one_mul, two_mul] using Pell.yn_succ hu1 1
  rw [hy2, ← hyn] at hdiv
  have hudvd : u ∣ D ^ k := (dvd_mul_left u 2).trans hdiv
  have hueq : u = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) dvd_rfl hudvd
  omega

end Catalan.KoChao
end


-- Catalan.Classical.KoChao.SecondCongruence
section
open scoped BigOperators
namespace Catalan.KoChao

lemma prime_dvd_or_square_of_pow_sub_pow_eq_sq
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (A B C : ℤ)
    (hcop : IsCoprime A B) (h : A ^ q - B ^ q = C ^ 2) :
    (q : ℤ) ∣ C ∨ ∃ r : ℤ, A - B = r ^ 2 := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hprod : (A - B) * S = C ^ 2 := by
    rw [mul_comm]
    exact (geom_sum₂_mul A B q).trans h
  rcases gcd_sub_homogeneous_sum q hq A B hcop with hg | hg
  · right
    have hnonneg : 0 ≤ A - B := by
      have hle : B ^ q ≤ A ^ q := by nlinarith only [h, sq_nonneg C]
      exact sub_nonneg.mpr ((hq.odd_of_ne_two hq2).pow_le_pow.mp hle)
    obtain ⟨r, _, hr⟩ := Euler.sq_of_nonneg_coprime_product (A - B) S C hnonneg
      (Int.isCoprime_iff_gcd_eq_one.mpr hg) hprod
    exact ⟨r, hr⟩
  · left
    have hqd : (q : ℤ) ∣ A - B := by
      have hd := Int.gcd_dvd_left (A - B) S
      change Int.gcd (A - B) S = q at hg
      rwa [hg] at hd
    apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    rw [← hprod]
    exact dvd_mul_of_dvd_left hqd S

lemma oriented_second_congruence
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (z a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) (hcop : IsCoprime (b ^ 2) (2 * a)) :
    (q : ℤ) ∣ z - 3 := by
  have halt := prime_dvd_or_square_of_pow_sub_pow_eq_sq q hq (by omega)
    (b ^ 2) (2 * a) (b ^ q - 2) hcop (oriented_square_identity q hq.pos z a b hminus hplus)
  rcases halt with hdvd | hsq
  · have he : z - 3 = 2 * (b ^ q - 2) := by linarith only [hplus]
    rw [he]
    exact dvd_mul_of_dvd_right hdvd 2
  · exact False.elim (oriented_difference_not_square q hq5 z a b ha hb hminus hplus hsq)

lemma prime_eq_three_of_two_congruences
    (q : ℕ) (hq : q.Prime) (z : ℤ) (hz : (q : ℤ) ∣ z)
    (hz3 : (q : ℤ) ∣ z - 3) : q = 3 := by
  have h3 : (q : ℤ) ∣ 3 := by
    have hd := dvd_sub hz hz3
    have he : z - (z - 3) = 3 := by ring
    rwa [he] at hd
  have hn : q ∣ 3 := by exact_mod_cast h3
  exact ((Nat.dvd_prime Nat.prime_three).mp hn).resolve_left hq.ne_one

end Catalan.KoChao
end


-- Catalan.Classical.Lebesgue.Normalize
section
namespace Catalan.Lebesgue

lemma gaussian_root_normalization
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ℤ) (hy : Even y) (hy0 : y ≠ 0)
    (z : GaussianInt) (hz : z ^ p = (⟨1, y⟩ : GaussianInt)) :
    ∃ v : ℤ, Even v ∧ v ≠ 0 ∧ z = (⟨1, v⟩ : GaussianInt)
 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : z.re ∣ (1 : ℤ) := by
    simpa only [hz] using gaussian_re_dvd_re_pow_odd z p hpodd
  have hrepm : z.re = 1 ∨ z.re = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)
  have hre2 : z.re ^ 2 = 1 := by
    rcases hrepm with h | h <;> simp [h]
  have hnormpow : z.norm ^ p = 1 + y ^ 2 := by
    calc
      z.norm ^ p = (z ^ p).norm :=
        (map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) z p).symm
      _ = (⟨1, y⟩ : GaussianInt).norm := congrArg Zsqrtd.norm hz
      _ = 1 + y ^ 2 := by simp [Zsqrtd.norm_def, pow_two]
  have hnormodd : Odd z.norm := by
    apply (Int.odd_pow' hp.ne_zero).mp
    rw [hnormpow]
    exact (hy.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).one_add
  have hnorm : z.norm = 1 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    nlinarith only [hre2]
  have him2 : Even (z.im ^ 2) := by
    rw [hnorm] at hnormodd
    exact (Int.odd_add.mp hnormodd).mp odd_one
  have him : Even z.im := by
    by_contra h
    have ho : Odd z.im := Int.not_even_iff_odd.mp h
    exact (Int.not_even_iff_odd.mpr (ho.pow (n := 2))) him2
  have hre : z.re = 1 := by
    rcases hrepm with h | h
    · exact h
    · have hm := gaussian_re_pow_mod_four_of_even_im z him p
      rw [hz, h, hpodd.neg_one_pow] at hm
      norm_num [Int.ModEq] at hm
  refine ⟨z.im, him, ?_, ?_⟩
  · intro hi0
    have hz1 : z = 1 := by
      apply Zsqrtd.ext
      · exact hre
      · exact hi0
    rw [hz1, one_pow] at hz
    have hy1 := congrArg Zsqrtd.im hz
    exact hy0 (by simpa using hy1.symm)
  · exact Zsqrtd.ext hre rfl

end Catalan.Lebesgue
end


-- Catalan.Classical.Euler
section
namespace Catalan.Euler

lemma pell_x_square_index_zero (n a : ℕ) (h : pellX n = a ^ 2) : n = 0 := by
  have hp := pell_identity n
  rw [h, Nat.cast_pow] at hp
  have hquartic : (a : ℤ) ^ 4 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
    nlinarith only [hp]
  obtain ⟨ha, _⟩ := quartic_pell_three (a : ℤ) (pellY n : ℤ) hquartic
  have ha1 : a = 1 := by
    rcases ha with ha | ha <;> omega
  apply (pell_x_eq_one_iff n).mp
  simpa only [ha1, one_pow] using h

lemma pell_y_plus_one_twice_square (n a : ℕ)
    (h : pellY n + 1 = 2 * a ^ 2) : n = 1 :=
  pell_y_plus_one_twice_square_of_x_square_trivial pell_x_square_index_zero n a h

end Catalan.Euler

namespace Catalan

theorem euler_square_cube (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) :
    (x = 3 ∨ x = -3) ∧ y = 2 := by
  obtain ⟨a, n, hya, hn⟩ := Euler.euler_solution_pell x y hx hy h
  have hn1 := Euler.pell_y_plus_one_twice_square n a hn
  have hY1 : Euler.pellY 1 = 1 := by norm_num [Euler.pellY, Pell.yn_succ]
  rw [hn1, hY1] at hn
  have ha : a ^ 2 = 1 := by omega
  have haZ : (a : ℤ) ^ 2 = 1 := by exact_mod_cast ha
  have hy2 : y = 2 := by rw [haZ] at hya; omega
  refine ⟨?_, hy2⟩
  have hx9 : x ^ 2 = (3 : ℤ) ^ 2 := by norm_num [hy2] at h ⊢; exact h
  exact eq_or_eq_neg_of_sq_eq_sq x 3 hx9

end Catalan
end


-- Catalan.Classical.KoChao
section
namespace Catalan

theorem koChao_p_two (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (x = 3 ∨ x = -3) ∧ y = 2 ∧ q = 3 := by
  have hq3 : q = 3 := by
    by_contra hq3
    have hq5 : 5 ≤ q := by
      have hqge := hq.two_le
      have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    have hqx := KoChao.square_base_q_dvd_x q hq hq2 x y hx hy h
    have hxodd := (KoChao.square_base_positive_even q hq hq2 x y hx hy h).2.2
    obtain ⟨z, a, b, hz, ha, hb, _, hminus, hplus, hcop⟩ :=
      KoChao.square_base_oriented_factors q hq hq2 x y hx hy hxodd h
    have hqz : (q : ℤ) ∣ z := by
      rcases hz with hz | hz
      · simpa only [hz] using hqx
      · simpa only [hz, dvd_neg] using hqx
    have hqz3 := KoChao.oriented_second_congruence q hq hq5 z a b ha hb hminus hplus hcop
    exact hq3 (KoChao.prime_eq_three_of_two_congruences q hq z hqz hqz3)
  have heuler := euler_square_cube x y hx hy (by simpa only [hq3] using h)
  exact ⟨heuler.1, heuler.2, hq3⟩

end Catalan
end

