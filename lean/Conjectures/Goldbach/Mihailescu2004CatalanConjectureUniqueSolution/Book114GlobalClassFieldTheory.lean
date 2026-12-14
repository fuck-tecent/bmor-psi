import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book110GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book111GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Degree
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

theorem closedFiniteIndexClassField_finrank_eq_index
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module.finrank K
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
      H.index := by
  calc
    Module.finrank K
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
        (OrdinaryIdeleClass.normToBase K
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.index :=
      (ideleClassNorm_index_eq_finrank_abelian K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).symm
    _ = H.index :=
      congrArg Subgroup.index
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.QuotientTransport
section
noncomputable section

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

noncomputable def quotientContinuousMulEquivOfEq
    {N H : Subgroup G} [N.Normal] [H.Normal]
    (h : N = H) :
    G ⧸ N ≃ₜ* G ⧸ H := by
  subst H
  exact ContinuousMulEquiv.refl _

@[simp]
theorem quotientContinuousMulEquivOfEq_apply
    {N H : Subgroup G} [N.Normal] [H.Normal]
    (h : N = H) (x : G ⧸ N) :
    quotientContinuousMulEquivOfEq h x =
      QuotientGroup.quotientMulEquivOfEq h x := by
  subst H
  refine QuotientGroup.induction_on x ?_
  intro g
  exact
    (QuotientGroup.quotientMulEquivOfEq_mk
      (G := G) (M := N) (N := N) rfl g).symm

end QuotientGroup
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Construction
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

noncomputable local instance closedFiniteIndexTopologicalClassGroupCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance closedFiniteIndexTopologicalClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance closedFiniteIndexTopologicalSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance closedFiniteIndexTopologicalQuotientCommGroup
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) :
    CommGroup (IdeleClassGroup F ⧸ N) :=
  QuotientGroup.Quotient.commGroup N

variable {K : Type} [Field K] [NumberField K]

noncomputable def
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Gal((closedFiniteIndexClassField
          (K := K) H hclosed) / K) ≃ₜ*
      IdeleClassGroup K ⧸ H :=
  (globalReciprocityContinuousMulEquiv K
    (closedFiniteIndexClassField
      (K := K) H hclosed)).trans
      (QuotientGroup.quotientContinuousMulEquivOfEq
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationValue
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

noncomputable local instance closedFiniteIndexEvaluationValueClassGroupCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance closedFiniteIndexEvaluationValueClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance closedFiniteIndexEvaluationValueSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance closedFiniteIndexEvaluationValueQuotientCommGroup
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) :
    CommGroup (IdeleClassGroup F ⧸ N) :=
  QuotientGroup.Quotient.commGroup N

variable {K : Type} [Field K] [NumberField K]

noncomputable abbrev closedFiniteIndexClassFieldReciprocityValue
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    IdeleClassGroup K ⧸ H :=
  QuotientGroup.quotientMulEquivOfEq
      (closedFiniteIndexClassField_ideleClassNorm_range
        (K := K) H hclosed)
    (Additive.toMul
      ((globalNormResidueEquiv K
          (closedFiniteIndexClassField
            (K := K) H hclosed)).symm
        (Additive.ofMul σ)))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationCore
section
open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

noncomputable local instance closedFiniteIndexEvaluationCoreClassGroupCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance closedFiniteIndexEvaluationCoreClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance closedFiniteIndexEvaluationCoreSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance closedFiniteIndexEvaluationCoreQuotientCommGroup
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) :
    CommGroup (IdeleClassGroup F ⧸ N) :=
  QuotientGroup.Quotient.commGroup N

variable
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem globalReciprocityContinuousMulEquiv_trans_quotientOfEq_apply
    (H : Subgroup (IdeleClassGroup K))
    (hNorm : (OrdinaryIdeleClass.normToBase K L).range = H)
    (σ : Gal(L / K)) :
    ((globalReciprocityContinuousMulEquiv K L).trans
      (QuotientGroup.quotientContinuousMulEquivOfEq hNorm)) σ =
      QuotientGroup.quotientMulEquivOfEq hNorm
        (Additive.toMul
          ((globalNormResidueEquiv K L).symm
            (Additive.ofMul σ))) := by
  calc
    _ = QuotientGroup.quotientContinuousMulEquivOfEq hNorm
        (globalReciprocityContinuousMulEquiv K L σ) := rfl
    _ = QuotientGroup.quotientMulEquivOfEq hNorm
        (globalReciprocityContinuousMulEquiv K L σ) :=
      QuotientGroup.quotientContinuousMulEquivOfEq_apply _ _
    _ = _ :=
      congrArg
        (QuotientGroup.quotientMulEquivOfEq hNorm)
        (globalReciprocityContinuousMulEquiv_apply K L σ)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Evaluation
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
@[simp]
theorem
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient_apply
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
        (K := K) H hclosed σ =
      closedFiniteIndexClassFieldReciprocityValue
        (K := K) H hclosed σ :=
  globalReciprocityContinuousMulEquiv_trans_quotientOfEq_apply
    H
    (closedFiniteIndexClassField_ideleClassNorm_range
      (K := K) H hclosed)
    σ

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Construction
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

noncomputable local instance closedFiniteIndexAlgebraicClassGroupCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance closedFiniteIndexAlgebraicClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance closedFiniteIndexAlgebraicSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance closedFiniteIndexAlgebraicQuotientCommGroup
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) :
    CommGroup (IdeleClassGroup F ⧸ N) :=
  QuotientGroup.Quotient.commGroup N

variable {K : Type} [Field K] [NumberField K]

noncomputable abbrev closedFiniteIndexClassFieldGaloisEquivNormQuotient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Gal((closedFiniteIndexClassField
          (K := K) H hclosed) / K) ≃*
      IdeleClassGroup K ⧸ H :=
  (closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
    (K := K) H hclosed).toMulEquiv

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Evaluation
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable {K : Type} [Field K] [NumberField K]

@[simp]
theorem closedFiniteIndexClassFieldGaloisEquivNormQuotient_apply
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) H hclosed σ =
      closedFiniteIndexClassFieldReciprocityValue
        (K := K) H hclosed σ :=
  closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient_apply
    (K := K) H hclosed σ

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.GlobalNormResidue
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

noncomputable local instance closedFiniteIndexNormResidueClassGroupCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance closedFiniteIndexNormResidueClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance closedFiniteIndexNormResidueSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

variable {K : Type} [Field K] [NumberField K]

private theorem quotientTransport_inverse_apply
    {G A : Type*} [Group G] [Group A]
    (N H : Subgroup G) [N.Normal] [H.Normal]
    (e : Additive (G ⧸ N) ≃+ Additive A)
    (h : N = H) (c : G) :
    QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          (e.symm
            (e (Additive.ofMul (QuotientGroup.mk' N c))))) =
      QuotientGroup.mk' H c := by
  calc
    _ = QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            (Additive.ofMul (QuotientGroup.mk' N c))) :=
      congrArg
        (fun z => QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul z))
        (e.symm_apply_apply _)
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

@[simp]
theorem
    closedFiniteIndexClassFieldGaloisEquivNormQuotient_globalNormResidue
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (c : IdeleClassGroup K) :
    closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) H hclosed
        (globalNormResidueMonoidHom K
          (closedFiniteIndexClassField
            (K := K) H hclosed) c) =
      QuotientGroup.mk' H c := by
  have hNormResidue :
      Additive.ofMul
          (globalNormResidueMonoidHom K
            (closedFiniteIndexClassField
              (K := K) H hclosed) c) =
        globalNormResidueEquiv K
          (closedFiniteIndexClassField
            (K := K) H hclosed)
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).range c)) :=
    congrArg (fun σ => Additive.ofMul σ)
      (globalNormResidueMonoidHom_apply K
        (closedFiniteIndexClassField
          (K := K) H hclosed) c)
  calc
    _ = QuotientGroup.quotientMulEquivOfEq
          (closedFiniteIndexClassField_ideleClassNorm_range
            (K := K) H hclosed)
          (Additive.toMul
            ((globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).symm
              (Additive.ofMul
                (globalNormResidueMonoidHom K
                  (closedFiniteIndexClassField
                    (K := K) H hclosed) c)))) :=
      closedFiniteIndexClassFieldGaloisEquivNormQuotient_apply
        (K := K) H hclosed _
    _ = QuotientGroup.quotientMulEquivOfEq
          (closedFiniteIndexClassField_ideleClassNorm_range
            (K := K) H hclosed)
          (Additive.toMul
            ((globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).symm
              (globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)
                (Additive.ofMul
                  (QuotientGroup.mk'
                    (OrdinaryIdeleClass.normToBase K
                      (closedFiniteIndexClassField
                        (K := K) H hclosed)).range c))))) :=
      congrArg
        (fun τ =>
          QuotientGroup.quotientMulEquivOfEq
              (closedFiniteIndexClassField_ideleClassNorm_range
                (K := K) H hclosed)
            (Additive.toMul
              ((globalNormResidueEquiv K
                  (closedFiniteIndexClassField
                    (K := K) H hclosed)).symm τ)))
        hNormResidue
    _ = QuotientGroup.mk' H c :=
      quotientTransport_inverse_apply
      ((OrdinaryIdeleClass.normToBase K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range)
      H
      (globalNormResidueEquiv K
        (closedFiniteIndexClassField
          (K := K) H hclosed))
      (closedFiniteIndexClassField_ideleClassNorm_range
        (K := K) H hclosed)
      c

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldRealization
section
open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

instance bigHilbertClassFieldNormSubgroupFiniteIndex :
    (bigHilbertClassFieldNormSubgroup (K := K)).FiniteIndex := by
  unfold bigHilbertClassFieldNormSubgroup
  infer_instance

noncomputable abbrev bigHilbertClassFieldNormAmbient (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K)
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev smallHilbertClassFieldNormAmbient (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K)
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev bigHilbertClassFieldBaseSubgroup (K : Type)
    [Field K] [NumberField K] :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev bigHilbertClassFieldSubextension (K : Type)
    [Field K] [NumberField K] :
    FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev bigHilbertClassFieldBase (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev bigHilbertClassField (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassField
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev bigHilbertClassFieldBaseEquiv :
    K ≃ₐ[ℚ] bigHilbertClassFieldBase K :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

def bigHilbertClassFieldTransportedNormSubgroup :
    Subgroup (IdeleClassGroup (bigHilbertClassFieldBase K)) :=
  (bigHilbertClassFieldNormSubgroup (K := K)).map
    (ideleClassCongr
      (bigHilbertClassFieldBaseEquiv (K := K))).toMonoidHom

theorem bigHilbertClassField_ideleClassNorm_range :
    (OrdinaryIdeleClass.normToBase
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).range =
      bigHilbertClassFieldTransportedNormSubgroup (K := K) := by
  simpa only [bigHilbertClassFieldTransportedNormSubgroup,
    bigHilbertClassFieldBaseEquiv, bigHilbertClassField,
    bigHilbertClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
      (bigHilbertClassFieldNormSubgroup_isClosed (K := K)))

private theorem
    closedFiniteIndexClassField_finrank_over_base_eq_index
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module.finrank
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
      H.index := by
  calc
    Module.finrank
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
        (OrdinaryIdeleClass.normToBase
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.index :=
      (ideleClassNorm_index_eq_finrank_abelian
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).symm
    _ = (H.map
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed)).toMonoidHom).index :=
      congrArg Subgroup.index
        (closedFiniteIndexClassField_ideleClassNorm_range_over_base
          (K := K) H hclosed)
    _ = H.index :=
      Subgroup.index_map_equiv H
        (ideleClassCongr
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed))

theorem bigHilbertClassField_finrank_eq_narrowClassGroup_card :
    Module.finrank
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K) =
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    Module.finrank
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K) =
        (bigHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_over_base_eq_index
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (bigHilbertClassFieldNormSubgroup (K := K))
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

noncomputable abbrev smallHilbertClassFieldBaseSubgroup (K : Type)
    [Field K] [NumberField K] :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev smallHilbertClassFieldSubextension (K : Type)
    [Field K] [NumberField K] :
    FiniteAbelianSubextension
      (smallHilbertClassFieldBaseSubgroup K) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev smallHilbertClassFieldBase (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev smallHilbertClassField (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassField
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

noncomputable abbrev smallHilbertClassFieldBaseEquiv :
    K ≃ₐ[ℚ] smallHilbertClassFieldBase K :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

def smallHilbertClassFieldTransportedNormSubgroup :
    Subgroup (IdeleClassGroup (smallHilbertClassFieldBase K)) :=
  (smallHilbertClassFieldNormSubgroup (K := K)).map
    (ideleClassCongr
      (smallHilbertClassFieldBaseEquiv (K := K))).toMonoidHom

theorem smallHilbertClassField_ideleClassNorm_range :
    (OrdinaryIdeleClass.normToBase
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range =
      smallHilbertClassFieldTransportedNormSubgroup (K := K) := by
  simpa only [smallHilbertClassFieldTransportedNormSubgroup,
    smallHilbertClassFieldBaseEquiv, smallHilbertClassField,
    smallHilbertClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
      (smallHilbertClassFieldNormSubgroup_isClosed (K := K)))

theorem smallHilbertClassField_finrank_eq_classNumber :
    Module.finrank
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K) =
      NumberField.classNumber K := by
  calc
    Module.finrank
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K) =
        (smallHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_over_base_eq_index
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (smallHilbertClassFieldNormSubgroup (K := K))
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.Transport
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

theorem hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativeLocal
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

theorem hilbertClassFieldQuotientTransport_inverse_apply_with
    {G A I : Type} [Group G] [Group A] [Group I]
    (N H : Subgroup G) [N.Normal] [H.Normal]
    (e : Additive (G ⧸ N) ≃+ Additive A)
    (h : N = H) (f : G ⧸ H ≃* I) (c : G) :
    f (QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          (e.symm (e
            (Additive.ofMul (QuotientGroup.mk' N c)))))) =
      f (QuotientGroup.mk' H c) := by
  apply congrArg f
  calc
    _ = QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            (Additive.ofMul (QuotientGroup.mk' N c))) :=
      congrArg
        (fun z => QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul z))
        (e.symm_apply_apply _)
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

noncomputable def hilbertClassFieldGlobalReciprocityTransportEquiv
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (OrdinaryIdeleClass.normToBase F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I) :
    Gal(E / F) ≃* I :=
  (AddEquiv.toMultiplicative
      (globalReciprocityEquiv F E)).trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans f)

theorem hilbertClassFieldGlobalReciprocityTransport_globalNormResidue
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (OrdinaryIdeleClass.normToBase F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I)
    (c : IdeleClassGroup F) :
    hilbertClassFieldGlobalReciprocityTransportEquiv H h f
        (globalNormResidueMonoidHom F E c) =
      f (QuotientGroup.mk' H c) := by
  have hNormResidue :
      Additive.ofMul (globalNormResidueMonoidHom F E c) =
        globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase F E).range c)) :=
    congrArg (fun σ => Additive.ofMul σ)
      (globalNormResidueMonoidHom_apply F E c)
  calc
    _ = f (QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            ((globalNormResidueEquiv F E).symm
              (Additive.ofMul
                (globalNormResidueMonoidHom F E c))))) := rfl
    _ = f (QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            ((globalNormResidueEquiv F E).symm
              (globalNormResidueEquiv F E
                (Additive.ofMul
                  (QuotientGroup.mk'
                    (OrdinaryIdeleClass.normToBase F E).range c)))))) :=
      congrArg
        (fun τ =>
          f (QuotientGroup.quotientMulEquivOfEq h
            (Additive.toMul
              ((globalNormResidueEquiv F E).symm τ))))
        hNormResidue
    _ = f (QuotientGroup.mk' H c) :=
      hilbertClassFieldQuotientTransport_inverse_apply_with
        ((OrdinaryIdeleClass.normToBase F E).range) H
        (globalNormResidueEquiv F E) h f c

noncomputable def hilbertClassFieldGlobalReciprocityTransportData
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (OrdinaryIdeleClass.normToBase F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I) :
    {e : Gal(E / F) ≃* I //
      ∀ c : IdeleClassGroup F,
        e (globalNormResidueMonoidHom F E c) =
          f (QuotientGroup.mk' H c)} :=
  ⟨hilbertClassFieldGlobalReciprocityTransportEquiv H h f,
    hilbertClassFieldGlobalReciprocityTransport_globalNormResidue H h f⟩

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldOverOriginalBase
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable (K : Type) [Field K] [NumberField K]

noncomputable instance smallHilbertClassFieldBaseAlgebraOverOriginal :
    Algebra K (smallHilbertClassFieldBase K) :=
  (smallHilbertClassFieldBaseEquiv (K := K)).toRingHom.toAlgebra

noncomputable def smallHilbertClassFieldBaseEquivOverOriginal :
    K ≃ₐ[K] smallHilbertClassFieldBase K :=
  AlgEquiv.ofRingEquiv
    (f :=
      (smallHilbertClassFieldBaseEquiv (K := K)).toRingEquiv)
    (fun _ => rfl)

noncomputable instance smallHilbertClassFieldAlgebraOverOriginal :
    Algebra K (smallHilbertClassField K) :=
  ((algebraMap
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).comp
    (algebraMap K
      (smallHilbertClassFieldBase K))).toAlgebra

@[simp]
theorem smallHilbertClassField_algebraMap_original
    (x : K) :
    algebraMap K (smallHilbertClassField K) x =
      algebraMap
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K)
        (smallHilbertClassFieldBaseEquiv (K := K) x) :=
  rfl

noncomputable instance
    smallHilbertClassFieldBaseFiniteDimensionalOverOriginal :
    FiniteDimensional K (smallHilbertClassFieldBase K) :=
  (smallHilbertClassFieldBaseEquivOverOriginal K)
    |>.toLinearEquiv.finiteDimensional

noncomputable instance smallHilbertClassFieldScalarTowerOverOriginal :
    IsScalarTower K
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    smallHilbertClassFieldFiniteDimensionalOverOriginal :
    FiniteDimensional K (smallHilbertClassField K) :=
  FiniteDimensional.trans K
    (smallHilbertClassFieldBase K)
    (smallHilbertClassField K)

@[simp]
theorem smallHilbertClassFieldBase_finrank_over_original :
    Module.finrank K (smallHilbertClassFieldBase K) = 1 := by
  simpa only [Module.finrank_self] using
    (LinearEquiv.finrank_eq
      (smallHilbertClassFieldBaseEquivOverOriginal K).toLinearEquiv).symm

theorem smallHilbertClassField_finrank_over_original_eq_classNumber :
    Module.finrank K (smallHilbertClassField K) =
      NumberField.classNumber K := by
  calc
    Module.finrank K (smallHilbertClassField K) =
        (smallHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_eq_index
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ = Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (smallHilbertClassFieldNormSubgroup (K := K))
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

noncomputable instance smallHilbertClassFieldIsGaloisOverOriginal :
    IsGalois K (smallHilbertClassField K) := by
  let e :=
    smallHilbertClassFieldBaseEquiv (K := K)
  apply IsGalois.of_equiv_equiv
    (F := smallHilbertClassFieldBase K)
    (E := smallHilbertClassField K)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl (smallHilbertClassField K))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K (smallHilbertClassField K)).comp
        e.symm.toRingEquiv) x =
        algebraMap K (smallHilbertClassField K) (e.symm x) := rfl
    _ = algebraMap
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)
          (smallHilbertClassFieldBaseEquiv (K := K) (e.symm x)) :=
      smallHilbertClassField_algebraMap_original
        (K := K) (e.symm x)
    _ = algebraMap
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K))
          ((smallHilbertClassFieldBaseEquiv
            (K := K)).apply_symm_apply x)
    _ = ((RingEquiv.refl
            (smallHilbertClassField K)).toRingHom.comp
          (algebraMap
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K))) x := rfl

noncomputable instance
    smallHilbertClassFieldIsAbelianGaloisOverOriginal :
    IsAbelianGalois K (smallHilbertClassField K) :=
  IsAbelianGalois.of_base_equiv
    (smallHilbertClassFieldBaseEquiv (K := K)).toRingEquiv
    (smallHilbertClassField_algebraMap_original (K := K))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigActual
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    bigHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

theorem bigHilbertClassField_ideleClassNorm_range_eq_intrinsic :
    (OrdinaryIdeleClass.normToBase
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).range =
      bigHilbertClassFieldNormSubgroup
        (K := bigHilbertClassFieldBase K) := by
  rw [bigHilbertClassField_ideleClassNorm_range]
  exact
    bigHilbertClassFieldNormSubgroup_map_ideleClassCongr
      (bigHilbertClassFieldBaseEquiv (K := K))

public noncomputable def bigHilbertClassFieldReciprocityData :
    {e : Gal((bigHilbertClassField K) /
          (bigHilbertClassFieldBase K)) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup (bigHilbertClassFieldBase K),
        e (globalNormResidueMonoidHom
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K) c) =
          bigHilbertNarrowClassGroupCongr
            (bigHilbertClassFieldBaseEquiv (K := K)).symm
            (bigHilbertClassFieldQuotientEquivNarrowClassGroup
              (K := bigHilbertClassFieldBase K)
              (QuotientGroup.mk'
                (bigHilbertClassFieldNormSubgroup
                  (K := bigHilbertClassFieldBase K)) c))} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (F := bigHilbertClassFieldBase K) (E := bigHilbertClassField K)
    (I := RayClass.NarrowClassGroup K)
    (bigHilbertClassFieldNormSubgroup
      (K := bigHilbertClassFieldBase K))
    (bigHilbertClassField_ideleClassNorm_range_eq_intrinsic
      (K := K))
    ((bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := bigHilbertClassFieldBase K)).trans
      (bigHilbertNarrowClassGroupCongr (K := bigHilbertClassFieldBase K) (M := K)
        (bigHilbertClassFieldBaseEquiv (K := K)).symm))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

noncomputable def bigHilbertClassFieldGaloisEquivNarrowClassGroup :
    Gal((bigHilbertClassField K) /
        (bigHilbertClassFieldBase K)) ≃*
      RayClass.NarrowClassGroup K :=
  (bigHilbertClassFieldReciprocityData (K := K)).1

@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroup_globalNormResidue
    (c : IdeleClassGroup (bigHilbertClassFieldBase K)) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroup (K := K)
        (globalNormResidueMonoidHom
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K) c) =
      bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := bigHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (bigHilbertClassFieldNormSubgroup
              (K := bigHilbertClassFieldBase K)) c)) := by
  exact (bigHilbertClassFieldReciprocityData (K := K)).2 c

@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroup_idele
    (a : IdeleGroup (bigHilbertClassFieldBase K)) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroup (K := K)
        (globalNormResidueMonoidHom
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (bigHilbertClassFieldBase K)) a)) =
      bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm
        (QuotientGroup.mk'
          (RayClass.narrowDenominator
            (K := bigHilbertClassFieldBase K)) a) := by
  calc
    _ = bigHilbertNarrowClassGroupCongr
          (bigHilbertClassFieldBaseEquiv (K := K)).symm
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := bigHilbertClassFieldBase K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup
                (K := bigHilbertClassFieldBase K))
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup
                  (bigHilbertClassFieldBase K)) a))) :=
      (bigHilbertClassFieldReciprocityData (K := K)).2 _
    _ = _ :=
      congrArg
        (bigHilbertNarrowClassGroupCongr
          (bigHilbertClassFieldBaseEquiv (K := K)).symm)
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
          (K := bigHilbertClassFieldBase K) a)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldOverOriginalBase
section
open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable (K : Type) [Field K] [NumberField K]

noncomputable instance bigHilbertClassFieldBaseAlgebraOverOriginal :
    Algebra K (bigHilbertClassFieldBase K) :=
  (bigHilbertClassFieldBaseEquiv (K := K)).toRingHom.toAlgebra

noncomputable def bigHilbertClassFieldBaseEquivOverOriginal :
    K ≃ₐ[K] bigHilbertClassFieldBase K :=
  AlgEquiv.ofRingEquiv
    (f :=
      (bigHilbertClassFieldBaseEquiv (K := K)).toRingEquiv)
    (fun _ => rfl)

noncomputable instance bigHilbertClassFieldAlgebraOverOriginal :
    Algebra K (bigHilbertClassField K) :=
  ((algebraMap
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).comp
    (algebraMap K
      (bigHilbertClassFieldBase K))).toAlgebra

@[simp]
theorem bigHilbertClassField_algebraMap_original
    (x : K) :
    algebraMap K (bigHilbertClassField K) x =
      algebraMap
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K)
        (bigHilbertClassFieldBaseEquiv (K := K) x) :=
  rfl

noncomputable instance
    bigHilbertClassFieldBaseFiniteDimensionalOverOriginal :
    FiniteDimensional K (bigHilbertClassFieldBase K) :=
  (bigHilbertClassFieldBaseEquivOverOriginal K)
    |>.toLinearEquiv.finiteDimensional

noncomputable instance bigHilbertClassFieldScalarTowerOverOriginal :
    IsScalarTower K
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    bigHilbertClassFieldFiniteDimensionalOverOriginal :
    FiniteDimensional K (bigHilbertClassField K) :=
  FiniteDimensional.trans K
    (bigHilbertClassFieldBase K)
    (bigHilbertClassField K)

@[simp]
theorem bigHilbertClassFieldBase_finrank_over_original :
    Module.finrank K (bigHilbertClassFieldBase K) = 1 := by
  simpa only [Module.finrank_self] using
    (LinearEquiv.finrank_eq
      (bigHilbertClassFieldBaseEquivOverOriginal K).toLinearEquiv).symm

theorem bigHilbertClassField_finrank_over_original_eq_narrowClassGroup_card :
    Module.finrank K (bigHilbertClassField K) =
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    Module.finrank K (bigHilbertClassField K) =
        (bigHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_eq_index
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ = Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (bigHilbertClassFieldNormSubgroup (K := K))
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

noncomputable instance bigHilbertClassFieldIsGaloisOverOriginal :
    IsGalois K (bigHilbertClassField K) := by
  let e :=
    bigHilbertClassFieldBaseEquiv (K := K)
  apply IsGalois.of_equiv_equiv
    (F := bigHilbertClassFieldBase K)
    (E := bigHilbertClassField K)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl (bigHilbertClassField K))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K (bigHilbertClassField K)).comp
        e.symm.toRingEquiv) x =
        algebraMap K (bigHilbertClassField K) (e.symm x) := rfl
    _ = algebraMap
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)
          (bigHilbertClassFieldBaseEquiv (K := K) (e.symm x)) :=
      bigHilbertClassField_algebraMap_original
        (K := K) (e.symm x)
    _ = algebraMap
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K))
          ((bigHilbertClassFieldBaseEquiv
            (K := K)).apply_symm_apply x)
    _ = ((RingEquiv.refl
            (bigHilbertClassField K)).toRingHom.comp
          (algebraMap
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K))) x := rfl

noncomputable instance bigHilbertClassFieldIsAbelianGaloisOverOriginal :
    IsAbelianGalois K (bigHilbertClassField K) :=
  IsAbelianGalois.of_base_equiv
    (bigHilbertClassFieldBaseEquiv (K := K)).toRingEquiv
    (bigHilbertClassField_algebraMap_original (K := K))

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallActual
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

theorem smallHilbertClassField_ideleClassNorm_range_eq_intrinsic :
    (OrdinaryIdeleClass.normToBase
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range =
      smallHilbertClassFieldNormSubgroup
        (K := smallHilbertClassFieldBase K) := by
  rw [smallHilbertClassField_ideleClassNorm_range]
  exact
    smallHilbertClassFieldNormSubgroup_map_ideleClassCongr
      (smallHilbertClassFieldBaseEquiv (K := K))

public noncomputable def smallHilbertClassFieldReciprocityData :
    {e : Gal((smallHilbertClassField K) /
          (smallHilbertClassFieldBase K)) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup (smallHilbertClassFieldBase K),
        e (globalNormResidueMonoidHom
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K) c) =
          smallHilbertClassGroupCongr
            (smallHilbertClassFieldBaseEquiv (K := K)).symm
            (smallHilbertClassFieldQuotientEquivClassGroup
              (K := smallHilbertClassFieldBase K)
              (QuotientGroup.mk'
                (smallHilbertClassFieldNormSubgroup
                  (K := smallHilbertClassFieldBase K)) c))} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (smallHilbertClassFieldNormSubgroup
      (K := smallHilbertClassFieldBase K))
    (smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
      (K := K))
    ((smallHilbertClassFieldQuotientEquivClassGroup
        (K := smallHilbertClassFieldBase K)).trans
      (smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

noncomputable def smallHilbertClassFieldGaloisEquivClassGroup :
    Gal((smallHilbertClassField K) /
        (smallHilbertClassFieldBase K)) ≃*
      ClassGroup (𝓞 K) :=
  (smallHilbertClassFieldReciprocityData (K := K)).1

@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_globalNormResidue
    (c : IdeleClassGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K) c) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup
              (K := smallHilbertClassFieldBase K)) c)) := by
  exact (smallHilbertClassFieldReciprocityData (K := K)).2 c

@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_idele
    (a : IdeleGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (smallHilbertClassFieldBase K)) a)) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (IdeleGroup.idealClass a) := by
  calc
    _ = smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm
          (smallHilbertClassFieldQuotientEquivClassGroup
            (K := smallHilbertClassFieldBase K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup
                (K := smallHilbertClassFieldBase K))
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup
                  (smallHilbertClassFieldBase K)) a))) :=
      (smallHilbertClassFieldReciprocityData (K := K)).2 _
    _ = _ :=
      congrArg
        (smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm)
        (smallHilbertClassFieldQuotientEquivClassGroup_mk
          (K := smallHilbertClassFieldBase K) a)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigOriginal
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    bigHilbertClassFieldReciprocityOverOriginalIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

theorem bigHilbertClassField_ideleClassNorm_range_over_original :
    (OrdinaryIdeleClass.normToBase K (bigHilbertClassField K)).range =
      bigHilbertClassFieldNormSubgroup (K := K) := by
  let e :=
    bigHilbertClassFieldBaseEquiv (K := K)
  let g :=
    (ideleClassCongr e).toMonoidHom
  apply
    Subgroup.map_injective
      (f := g)
      (ideleClassCongr e).injective
  calc
    ((OrdinaryIdeleClass.normToBase K
          (bigHilbertClassField K)).range).map g =
        (OrdinaryIdeleClass.normToBase
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ) (A₁ := bigHilbertClassField K))
          (fun x => by
            exact bigHilbertClassField_algebraMap_original K x)
    _ =
        bigHilbertClassFieldNormSubgroup
          (K := bigHilbertClassFieldBase K) :=
      bigHilbertClassField_ideleClassNorm_range_eq_intrinsic
        (K := K)
    _ =
        (bigHilbertClassFieldNormSubgroup (K := K)).map g :=
      (bigHilbertClassFieldNormSubgroup_map_ideleClassCongr e).symm

public noncomputable def
    bigHilbertClassFieldReciprocityOverOriginalData :
    {e : Gal((bigHilbertClassField K) / K) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup K,
        e (globalNormResidueMonoidHom K
            (bigHilbertClassField K) c) =
          bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)) c)} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassField_ideleClassNorm_range_over_original
      (K := K))
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

noncomputable def
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal :
    Gal((bigHilbertClassField K) / K) ≃*
      RayClass.NarrowClassGroup K :=
  (bigHilbertClassFieldReciprocityOverOriginalData (K := K)).1

@[simp]
theorem
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (bigHilbertClassField K) c) =
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact
    (bigHilbertClassFieldReciprocityOverOriginalData (K := K)).2 c

@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  exact
    ((bigHilbertClassFieldReciprocityOverOriginalData (K := K)).2
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)).trans
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
        (K := K) a)

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallOriginal
section
open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    smallHilbertClassFieldReciprocityOverOriginalIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

theorem smallHilbertClassField_ideleClassNorm_range_over_original :
    (OrdinaryIdeleClass.normToBase K (smallHilbertClassField K)).range =
      smallHilbertClassFieldNormSubgroup (K := K) := by
  let e :=
    smallHilbertClassFieldBaseEquiv (K := K)
  let g :=
    (ideleClassCongr e).toMonoidHom
  apply
    Subgroup.map_injective
      (f := g)
      (ideleClassCongr e).injective
  calc
    ((OrdinaryIdeleClass.normToBase K
          (smallHilbertClassField K)).range).map g =
        (OrdinaryIdeleClass.normToBase
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ) (A₁ := smallHilbertClassField K))
          (fun x => by
            exact smallHilbertClassField_algebraMap_original K x)
    _ =
        smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassFieldBase K) :=
      smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
        (K := K)
    _ =
        (smallHilbertClassFieldNormSubgroup (K := K)).map g :=
      (smallHilbertClassFieldNormSubgroup_map_ideleClassCongr e).symm

public noncomputable def
    smallHilbertClassFieldReciprocityOverOriginalData :
    {e : Gal((smallHilbertClassField K) / K) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup K,
        e (globalNormResidueMonoidHom K
            (smallHilbertClassField K) c) =
          smallHilbertClassFieldQuotientEquivClassGroup
            (K := K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup (K := K)) c)} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassField_ideleClassNorm_range_over_original
      (K := K))
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

noncomputable def smallHilbertClassFieldGaloisEquivClassGroupOverOriginal :
    Gal((smallHilbertClassField K) / K) ≃*
      ClassGroup (𝓞 K) :=
  (smallHilbertClassFieldReciprocityOverOriginalData (K := K)).1

@[simp]
theorem
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (smallHilbertClassField K) c) =
      smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact
    (smallHilbertClassFieldReciprocityOverOriginalData (K := K)).2 c

@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  exact
    ((smallHilbertClassFieldReciprocityOverOriginalData (K := K)).2
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)).trans
      (smallHilbertClassFieldQuotientEquivClassGroup_mk
        (K := K) a)

end GlobalClassFields
end GlobalClassFieldTheory
end
end

