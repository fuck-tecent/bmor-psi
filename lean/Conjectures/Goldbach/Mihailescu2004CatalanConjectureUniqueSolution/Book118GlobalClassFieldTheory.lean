import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book114GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book115GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book116GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book117Density
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility
section
open scoped NumberField Classical BigOperators IsMulCommutative
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

theorem
    globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin :
    (globalNormResidueMonoidHom K L).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) =
      globalArtinMonoidHom (K := K) (L := L) := by
  apply MonoidHom.ext
  intro a
  let a₀ :=
    artinFiniteSupportApproximation
      (K := K) (L := L) a
  have hnormApprox :
      globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a) =
        globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a₀) := by
    rw [globalNormResidueMonoidHom_apply,
      globalNormResidueMonoidHom_apply]
    change
      Additive.toMul
          (globalNormResidueEquiv K L
            (Additive.ofMul
              (globalNormClassFromIdele K L a))) =
        Additive.toMul
          (globalNormResidueEquiv K L
            (Additive.ofMul
              (globalNormClassFromIdele K L a₀)))
    exact
      congrArg
        (fun q =>
          Additive.toMul
            (globalNormResidueEquiv K L
              (Additive.ofMul q)))
        (by
          simpa only [a₀] using
            (globalNormClassFromIdele_eq_artinFiniteSupportApproximation
              (K := K) (L := L) a))
  calc
    globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
        globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a₀) :=
      hnormApprox
    _ =
        globalArtinMonoidHom
          (K := K) (L := L) a₀ := by
      dsimp only [a₀]
      rw [artinFiniteSupportApproximation]
      simp only [map_mul, map_prod]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro v _
        change
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                (IdeleGroup.infiniteComponent v a)) =
            globalArtinMonoidHom
              (K := K) (L := L)
              (infinitePlaceIdele v
                (IdeleGroup.infiniteComponent v a))
        rw [globalArtinMonoidHom_infinitePlaceIdele]
        exact
          DFunLike.congr_fun
            (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
              (K := K) (L := L) v)
            (IdeleGroup.infiniteComponent v a)
      · apply Finset.prod_congr rfl
        intro v _
        change
          globalNormResidueMonoidHom K L
              (IdeleGroup.finitePlaceIdeleClass v.1
                (IdeleGroup.finiteComponent v.1 a)) =
            globalArtinMonoidHom
              (K := K) (L := L)
              (finitePlaceIdele v.1
                (IdeleGroup.finiteComponent v.1 a))
        rw [globalArtinMonoidHom_finitePlaceIdele]
        exact
          DFunLike.congr_fun
            (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
              (K := K) (L := L) v.1)
            (IdeleGroup.finiteComponent v.1 a)
    _ =
        globalArtinMonoidHom
          (K := K) (L := L) a :=
      (globalArtinMonoidHom_eq_artinFiniteSupportApproximation
        (K := K) (L := L) a).symm

@[simp]
theorem globalArtinMonoidHom_principalIdele
    (x : Kˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.principalIdele K x) =
      1 := by
  rw [← DFunLike.congr_fun
    (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
      (K := K) (L := L))
    (IdeleGroup.principalIdele K x)]
  change
    globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x)) =
      1
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) =
        1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2
      ⟨x, rfl⟩
  rw [hclass, map_one]

theorem chosenLocalArtin_product_principalIdele
    (x : Kˣ) :
    (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.principalIdele K x))) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.principalIdele K x)) =
      1 := by
  rw [← globalArtinMonoidHom_apply]
  exact
    globalArtinMonoidHom_principalIdele
      (K := K) (L := L) x

noncomputable def globalIdeleClassArtinMonoidHom :
    IdeleClassGroup K →* (L ≃ₐ[K] L) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup K)
    (globalArtinMonoidHom (K := K) (L := L))
    (by
      intro a ha
      change
        globalArtinMonoidHom (K := K) (L := L) a = 1
      rcases ha with ⟨x, rfl⟩
      exact
        globalArtinMonoidHom_principalIdele
          (K := K) (L := L) x)

@[simp]
theorem globalIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      globalArtinMonoidHom (K := K) (L := L) a := by
  rw [globalIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

theorem globalIdeleClassArtinMonoidHom_continuous :
    Continuous
      (globalIdeleClassArtinMonoidHom
        (K := K) (L := L)) := by
  refine
    (QuotientGroup.isQuotientMap_mk
      (G := IdeleGroup K)
      (N := IdeleGroup.principalSubgroup K)).continuous_iff.2 ?_
  convert
    (globalArtinMonoidHom_continuous
      (K := K) (L := L)) using 1
  funext a
  exact globalIdeleClassArtinMonoidHom_mk
    (K := K) (L := L) a

noncomputable def globalIdeleClassArtinContinuousMonoidHom :
    IdeleClassGroup K →ₜ* (L ≃ₐ[K] L) where
  toMonoidHom :=
    globalIdeleClassArtinMonoidHom
      (K := K) (L := L)
  continuous_toFun :=
    globalIdeleClassArtinMonoidHom_continuous
      (K := K) (L := L)

theorem
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) =
      globalNormResidueMonoidHom K L := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [globalIdeleClassArtinMonoidHom_mk]
  exact
    (DFunLike.congr_fun
      (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := L)) a).symm

theorem
    globalIdeleClassArtinContinuousMonoidHom_eq_globalNormResidueContinuousMonoidHom :
    globalIdeleClassArtinContinuousMonoidHom
        (K := K) (L := L) =
      globalNormResidueContinuousMonoidHom K L := by
  apply ContinuousMonoidHom.ext
  intro c
  change
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) c =
      globalNormResidueMonoidHom K L c
  exact
    DFunLike.congr_fun
      (globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom
        (K := K) (L := L)) c

theorem globalIdeleClassArtinMonoidHom_surjective :
    Function.Surjective
      (globalIdeleClassArtinMonoidHom
        (K := K) (L := L)) := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom]
  exact globalNormResidueMonoidHom_surjective K L

@[simp]
theorem globalIdeleClassArtinMonoidHom_ker :
    (globalIdeleClassArtinMonoidHom
      (K := K) (L := L)).ker =
      (OrdinaryIdeleClass.normToBase K L).range := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom,
    globalNormResidueMonoidHom_ker]

@[simp]
theorem globalIdeleClassArtinMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) c = 1 ↔
      c ∈ (OrdinaryIdeleClass.normToBase K L).range := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom,
    globalNormResidueMonoidHom_eq_one_iff]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization
section
open scoped IsMulCommutative NumberField
open NumberField IsDedekindDomain
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

noncomputable local instance arithmeticNormIdeleClassCommGroup
    (K : Type) [Field K] [NumberField K] :
    CommGroup (IdeleClassGroup K) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup K)

noncomputable local instance arithmeticNormIdeleClassIsMulCommutative
    (K : Type) [Field K] [NumberField K] :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance arithmeticNormIdeleClassSubgroupNormal
    (K : Type) [Field K] [NumberField K]
    (N : Subgroup (IdeleClassGroup K)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance arithmeticNormIdeleClassNormQuotientCommGroup
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] :
    CommGroup (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) :=
  QuotientGroup.Quotient.commGroup (OrdinaryIdeleClass.normToBase K L).range

def commutativeGroupInversionContinuousMulEquiv
    (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    G ≃ₜ* G :=
  { MulEquiv.inv G with
    continuous_toFun := continuous_inv
    continuous_invFun := continuous_inv }

section FiniteGalois

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance
    arithmeticGlobalNormResidueAbelianization_galoisAbelianizationTopology :
    TopologicalSpace (Group.Abelianization (Gal(L / K))) :=
  topologicalGlobalNormResidueAbelianization_galoisAbelianizationTopology
    K L

local instance
    arithmeticGlobalNormResidueAbelianization_galoisAbelianizationIsTopologicalGroup :
    IsTopologicalGroup (Group.Abelianization (Gal(L / K))) := by
  change
    IsTopologicalGroup
      (Gal(L / K) ⧸ commutator (Gal(L / K)))
  infer_instance

noncomputable def arithmeticGlobalNormResidueAbelianizationMonoidHom :
    IdeleClassGroup K →*
      Group.Abelianization (Gal(L / K)) :=
  (MulEquiv.inv
      (Group.Abelianization (Gal(L / K)))).toMonoidHom.comp
    (globalNormResidueAbelianizationMonoidHom K L)

@[simp]
theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_apply
    (c : IdeleClassGroup K) :
    arithmeticGlobalNormResidueAbelianizationMonoidHom K L c =
      (globalNormResidueAbelianizationMonoidHom K L c)⁻¹ := by
  rfl

@[simp]
theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_ker :
    (arithmeticGlobalNormResidueAbelianizationMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase K L).range := by
  ext c
  simp only [MonoidHom.mem_ker,
    arithmeticGlobalNormResidueAbelianizationMonoidHom_apply,
    inv_eq_one]
  exact globalNormResidueAbelianizationMonoidHom_eq_one_iff K L c

theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_surjective :
    Function.Surjective
      (arithmeticGlobalNormResidueAbelianizationMonoidHom K L) :=
  (MulEquiv.inv
      (Group.Abelianization (Gal(L / K)))).surjective.comp
    (globalNormResidueAbelianizationMonoidHom_surjective K L)

noncomputable def
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) ≃ₜ*
      Group.Abelianization (Gal(L / K)) :=
  (globalNormResidueAbelianizationContinuousMulEquiv K L).trans
    (commutativeGroupInversionContinuousMulEquiv
      (Group.Abelianization (Gal(L / K))))

@[simp]
theorem
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv_apply
    (q :
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv K L q =
      (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ := by
  calc
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv K L q =
        commutativeGroupInversionContinuousMulEquiv
          (Group.Abelianization (Gal(L / K)))
          (globalNormResidueAbelianizationContinuousMulEquiv K L q) :=
      ContinuousMulEquiv.trans_apply
        (globalNormResidueAbelianizationContinuousMulEquiv K L)
        (commutativeGroupInversionContinuousMulEquiv
          (Group.Abelianization (Gal(L / K)))) q
    _ = (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ :=
      rfl

noncomputable def
    arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv :
    Group.Abelianization (Gal(L / K)) ≃ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
    K L).symm

@[simp]
theorem
    arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv_symm_mk
    (c : IdeleClassGroup K) :
    (arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv
        K L).symm
      (QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range c) =
      arithmeticGlobalNormResidueAbelianizationMonoidHom K L c := by
  let q :=
    QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range c
  calc
    (arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv
        K L).symm q =
        arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
          K L q :=
      DFunLike.congr_fun
        (ContinuousMulEquiv.symm_symm
          (arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
            K L)) q
    _ = (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ :=
      arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv_apply
        K L q
    _ = (globalNormResidueAbelianizationMonoidHom K L c)⁻¹ := by
      rw [globalNormResidueAbelianizationContinuousMulEquiv_apply,
        globalNormResidueAbelianizationMonoidHom_apply]
    _ = arithmeticGlobalNormResidueAbelianizationMonoidHom K L c :=
      (arithmeticGlobalNormResidueAbelianizationMonoidHom_apply
        K L c).symm

end FiniteGalois

section FiniteAbelian

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

noncomputable def arithmeticGlobalNormResidueMonoidHom :
    IdeleClassGroup K →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (globalNormResidueMonoidHom K L)

@[simp]
theorem arithmeticGlobalNormResidueMonoidHom_apply
    (c : IdeleClassGroup K) :
    arithmeticGlobalNormResidueMonoidHom K L c =
      (globalNormResidueMonoidHom K L c)⁻¹ := by
  rfl

@[simp]
theorem arithmeticGlobalNormResidueMonoidHom_ker :
    (arithmeticGlobalNormResidueMonoidHom K L).ker =
      (OrdinaryIdeleClass.normToBase K L).range := by
  ext c
  simp only [MonoidHom.mem_ker,
    arithmeticGlobalNormResidueMonoidHom_apply, inv_eq_one]
  exact globalNormResidueMonoidHom_eq_one_iff K L c

theorem arithmeticGlobalNormResidueMonoidHom_surjective :
    Function.Surjective
      (arithmeticGlobalNormResidueMonoidHom K L) :=
  (MulEquiv.inv (Gal(L / K))).surjective.comp
    (globalNormResidueMonoidHom_surjective K L)

theorem arithmeticGlobalNormResidueMonoidHom_continuous :
    Continuous (arithmeticGlobalNormResidueMonoidHom K L) := by
  exact continuous_inv.comp
    (globalNormResidueMonoidHom_continuous K L)

noncomputable def arithmeticGlobalNormResidueContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) ≃ₜ*
      Gal(L / K) :=
  (globalNormResidueContinuousMulEquiv K L).trans
    (commutativeGroupInversionContinuousMulEquiv
      (Gal(L / K)))

@[simp]
theorem arithmeticGlobalNormResidueContinuousMulEquiv_apply
    (q :
      IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :
    arithmeticGlobalNormResidueContinuousMulEquiv K L q =
      (globalNormResidueContinuousMulEquiv K L q)⁻¹ := by
  rfl

noncomputable def arithmeticGlobalReciprocityContinuousMulEquiv :
    Gal(L / K) ≃ₜ*
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  (arithmeticGlobalNormResidueContinuousMulEquiv K L).symm

@[simp]
theorem arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk
    (c : IdeleClassGroup K) :
    (arithmeticGlobalReciprocityContinuousMulEquiv K L).symm
      (QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range c) =
      arithmeticGlobalNormResidueMonoidHom K L c := by
  rfl

@[simp]
theorem arithmeticGlobalReciprocityContinuousMulEquiv_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticGlobalReciprocityContinuousMulEquiv K L
        (arithmeticGlobalNormResidueMonoidHom K L c) =
      QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K L).range c := by
  let e := arithmeticGlobalReciprocityContinuousMulEquiv K L
  calc
    e (arithmeticGlobalNormResidueMonoidHom K L c) =
        e
          (e.symm
            (QuotientGroup.mk'
              (OrdinaryIdeleClass.normToBase K L).range c)) :=
      congrArg e
        (arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk
          K L c).symm
    _ = QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c :=
      e.apply_symm_apply _

noncomputable def arithmeticChosenFinitePlaceArtinMonoidHom
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (chosenFinitePlaceArtinMonoidHom
      (K := K) (L := L) v)

omit [NumberField L] in

@[simp]
theorem arithmeticChosenFinitePlaceArtinMonoidHom_apply
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    arithmeticChosenFinitePlaceArtinMonoidHom K L v x =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹ := by
  rfl

theorem
    arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
    (v : HeightOneSpectrum (𝓞 K)) :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (IdeleGroup.finitePlaceIdeleClass v) =
      arithmeticChosenFinitePlaceArtinMonoidHom K L v := by
  apply MonoidHom.ext
  intro x
  change
    (globalNormResidueMonoidHom K L
      (IdeleGroup.finitePlaceIdeleClass v x))⁻¹ =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
          (K := K) (L := L) v) x)

noncomputable def arithmeticChosenInfinitePlaceArtinMonoidHom
    (v : InfinitePlace K) :
    v.Completionˣ →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem arithmeticChosenInfinitePlaceArtinMonoidHom_apply
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    arithmeticChosenInfinitePlaceArtinMonoidHom K L v x =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹ := by
  rfl

theorem
    arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      arithmeticChosenInfinitePlaceArtinMonoidHom K L v := by
  apply MonoidHom.ext
  intro x
  change
    (globalNormResidueMonoidHom K L
      (IdeleGroup.infinitePlaceIdeleClass v x))⁻¹ =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
          (K := K) (L := L) v) x)

noncomputable def arithmeticGlobalArtinMonoidHom :
    IdeleGroup K →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (globalArtinMonoidHom (K := K) (L := L))

omit [FiniteDimensional K L] in

@[simp]
theorem arithmeticGlobalArtinMonoidHom_apply
    (a : IdeleGroup K) :
    arithmeticGlobalArtinMonoidHom K L a =
      (globalArtinMonoidHom (K := K) (L := L) a)⁻¹ := by
  rfl

@[simp]
theorem arithmeticGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (finitePlaceIdele v x) =
      arithmeticChosenFinitePlaceArtinMonoidHom K L v x := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_finitePlaceIdele,
    arithmeticChosenFinitePlaceArtinMonoidHom_apply]

omit [FiniteDimensional K L] in

@[simp]
theorem arithmeticGlobalArtinMonoidHom_infinitePlaceIdele
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (infinitePlaceIdele v x) =
      arithmeticChosenInfinitePlaceArtinMonoidHom K L v x := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_infinitePlaceIdele,
    arithmeticChosenInfinitePlaceArtinMonoidHom_apply]

@[simp]
theorem arithmeticGlobalArtinMonoidHom_principalIdele
    (x : Kˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (IdeleGroup.principalIdele K x) =
      1 := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_principalIdele, inv_one]

theorem
    arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) =
      arithmeticGlobalArtinMonoidHom K L := by
  apply MonoidHom.ext
  intro a
  change
    (globalNormResidueMonoidHom K L
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a))⁻¹ =
      (globalArtinMonoidHom (K := K) (L := L) a)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K) (L := L)) a)

end FiniteAbelian

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticUnramifiedPrimeArtin
section
open scoped Classical NumberField ValuativeRel
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [hKLfinite : FiniteDimensional K L] [IsAbelianGalois K L]

noncomputable def chosenFinitePlaceLocalArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v ≃ₐ[
      ChosenFinitePlaceBaseCompletion (K := K) v]
      ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v := by
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  letI : IsGalois C E :=
    chosenFinitePlaceLocalizedIsGalois (K := K) (L := L) v
  letI : Valuation.HasExtension
      (ValuativeRel.valuation C) (ValuativeRel.valuation E) :=
    chosenFinitePlaceLocalizedValuationHasExtension (K := K) (L := L) v
  letI : IsIntegralClosure 𝒪[E] 𝒪[C] E :=
    chosenFinitePlaceLocalizedIsIntegralClosure (K := K) (L := L) v
  letI : Module.Finite 𝒪[C] 𝒪[E] :=
    chosenFinitePlaceLocalizedIntegerModuleFinite (K := K) (L := L) v
  letI : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      C E := hunram
  exact arithmeticFrobeniusOfUnramifiedValuation C E

theorem chosenFinitePlaceLocalArtin_eq_arithmeticFrobenius_inv_of_unramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    finitePlaceLocalArtinMonoidHom (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) =
      (chosenFinitePlaceLocalArithmeticFrobenius
        (K := K) (L := L) v hunram)⁻¹ := by
  let w := chosenFinitePlaceExtension (L := L) v
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let x : (v.adicCompletion K)ˣ :=
    FiniteIdeleGroup.chosenLocalOrderSection v 1
  let : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois v w hKLfinite
  let : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : IsIntegralClosure 𝒪[E] 𝒪[C] E :=
    chosenFinitePlaceLocalizedIsIntegralClosure (K := K) (L := L) v
  let : Module.Finite 𝒪[C] 𝒪[E] :=
    chosenFinitePlaceLocalizedIntegerModuleFinite (K := K) (L := L) v
  let : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension C E := hunram
  have hval :
      IsNonarchimedeanLocalField.valuationMap C
        (Additive.ofMul (finitePlaceLocalArtinInput v x)) = -1 :=
    finitePlaceLocalArtinInput_chosenLocalOrderSection_valuationMap v
  have hfrob :=
    LocalClassFieldTheory.abelianLocalArtinMonoidHom_eq_frobenius_zpow
      C E (finitePlaceLocalArtinInput v x)
  have hnorm :
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
          (finitePlaceLocalArtinInput v x) =
        (arithmeticFrobeniusOfUnramifiedValuation C E)⁻¹ := by
    simpa only [hval, zpow_neg_one] using hfrob
  calc
    finitePlaceLocalArtinMonoidHom (K := K) (L := L) v w x =
        LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
          (finitePlaceLocalArtinInput v x) := by
      rfl
    _ = (chosenFinitePlaceLocalArithmeticFrobenius
          (K := K) (L := L) v hunram)⁻¹ := by
      exact hnorm

end Reciprocity
end GlobalClassFieldTheory

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

noncomputable def arithmeticFinitePlacePrimeArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    L ≃ₐ[K] L :=
  Reciprocity.arithmeticGlobalArtinMonoidHom K L
    (finitePrimeIdele v)

@[simp]
theorem arithmeticFinitePlacePrimeArtin_eq_arithmeticChosenFinitePlaceArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
        K L v (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [arithmeticFinitePlacePrimeArtin, finitePrimeIdele,
    Reciprocity.arithmeticGlobalArtinMonoidHom_finitePlaceIdele]

@[simp]
theorem arithmeticFinitePlacePrimeArtin_eq_inv
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      (finitePlacePrimeArtin (K := K) (L := L) v)⁻¹ := by
  rw [arithmeticFinitePlacePrimeArtin,
    Reciprocity.arithmeticGlobalArtinMonoidHom_apply,
    finitePlacePrimeArtin]

noncomputable def chosenFinitePlaceArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    L ≃ₐ[K] L := by
  let w := chosenFinitePlaceExtension (L := L) v
  exact Reciprocity.finitePlaceLocalToGlobalMonoidHom
    (K := K) (L := L) v w
    (Reciprocity.chosenFinitePlaceLocalArithmeticFrobenius
      (K := K) (L := L) v hunram)

theorem arithmeticFinitePlacePrimeArtin_eq_chosenFinitePlaceArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hunram := by
  let w := chosenFinitePlaceExtension (L := L) v
  let x : (v.adicCompletion K)ˣ :=
    FiniteIdeleGroup.chosenLocalOrderSection v 1
  have hgeometric :
      Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x =
        (chosenFinitePlaceArithmeticFrobenius
          (K := K) (L := L) v hunram)⁻¹ := by
    change Reciprocity.finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w x = _
    rw [Reciprocity.finitePlaceArtinMonoidHomOfExtension_factor]
    change Reciprocity.finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w
        (Reciprocity.finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w x) = _
    rw [Reciprocity.chosenFinitePlaceLocalArtin_eq_arithmeticFrobenius_inv_of_unramified
      (K := K) (L := L) v hunram, map_inv]
    rfl
  rw [arithmeticFinitePlacePrimeArtin_eq_arithmeticChosenFinitePlaceArtin,
    Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply]
  rw [hgeometric, inv_inv]

theorem
    orderOf_arithmeticFinitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      finitePlaceLocalDegree
        (K := K) (L := L) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv,
    orderOf_inv]
  exact
    orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
      (K := K) (L := L) v hunram

theorem
    arithmeticFinitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv, inv_eq_one]
  exact
    finitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
      (K := K) (L := L) v hunram

end GlobalClassFields
end GlobalClassFieldTheory
end
end
end


-- Catalan.Density.ClassGroupArtin
section
open NumberField
noncomputable section
namespace Catalan.A3

local instance classGroupArtinIdeleClassComm (K : Type) [Field K] [NumberField K] :
    IsMulCommutative (IdeleClassGroup K) := ⟨⟨fun a b => mul_comm a b⟩⟩

public lemma ramifiedBaseFinitePlaces_eq_empty
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (hunram : IsEverywhereUnramified K L) :
    ramifiedBaseFinitePlaces (K := K) (L := L) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨Q, _, hQ⟩ := (mem_ramifiedBaseFinitePlaces_iff (K := K) (L := L) P).mp hP
  exact hQ (hunram.finitePlaces Q)

def classGroupArtinOfEverywhereUnramified
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (hunram : IsEverywhereUnramified K L) :
    ClassGroup (𝓞 K) →* (L ≃ₐ[K] L) := by
  let instInfiniteUnramified : IsUnramifiedAtInfinitePlaces K L := hunram.infinitePlaces
  exact (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv K L).symm.toMulEquiv.toMonoidHom.comp
    (GlobalClassFieldTheory.GlobalClassFields.classGroupToIdeleClassNormQuotient
      (K := K) (L := L) (ramifiedBaseFinitePlaces_eq_empty K L hunram))

lemma classGroupArtinOfEverywhereUnramified_surjective
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (hunram : IsEverywhereUnramified K L) :
    Function.Surjective (classGroupArtinOfEverywhereUnramified K L hunram) := by
  let instInfiniteUnramified : IsUnramifiedAtInfinitePlaces K L := hunram.infinitePlaces
  exact (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv K L).symm.surjective.comp
    (GlobalClassFieldTheory.GlobalClassFields.classGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) (ramifiedBaseFinitePlaces_eq_empty K L hunram))

def classGroupToHGal (p q : ℕ) (hq : Odd q) :
    ClassGroup (𝓞 (F p)) →* (Hsub p q ≃ₐ[F p] Hsub p q) := by
  have instNumberFieldH : NumberField (Hsub p q) := numberField_Hsub p q hq
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instAbelianH : IsAbelianGalois (F p) (Hsub p q) := { is_comm.comm := Hsub_gal_mul_comm p q }
  have hw := unramifiedAbelianQ_Hsub p q hq
  exact classGroupArtinOfEverywhereUnramified (F p) (Hsub p q)
    ⟨unramifiedAbelianQ_finitePlaces p q (Hsub p q) hw,
      unramifiedAbelianQ_infinitePlaces p q hq (Hsub p q) hw⟩

lemma classGroupToHGal_surjective (p q : ℕ) (hq : Odd q) :
    Function.Surjective (classGroupToHGal p q hq) := by
  have instNumberFieldH : NumberField (Hsub p q) := numberField_Hsub p q hq
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instAbelianH : IsAbelianGalois (F p) (Hsub p q) := { is_comm.comm := Hsub_gal_mul_comm p q }
  have hw := unramifiedAbelianQ_Hsub p q hq
  exact classGroupArtinOfEverywhereUnramified_surjective (F p) (Hsub p q)
    ⟨unramifiedAbelianQ_finitePlaces p q (Hsub p q) hw,
      unramifiedAbelianQ_infinitePlaces p q hq (Hsub p q) hw⟩

lemma classGroupToHGal_pow (p q : ℕ) (hq : Odd q) (c : ClassGroup (𝓞 (F p))) :
    classGroupToHGal p q hq (c ^ q) = 1 := by
  rw [map_pow]
  exact Hsub_gal_pow_eq_one p q _

def classGroupModQToHGal (p q : ℕ) (hq : Odd q) :
    (ClassGroup (𝓞 (F p)) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 (F p))) q) →*
      (Hsub p q ≃ₐ[F p] Hsub p q) :=
  QuotientGroup.lift _ (classGroupToHGal p q hq) (by
    rintro c ⟨b, rfl⟩
    exact classGroupToHGal_pow p q hq b)

lemma classGroupModQToHGal_mk (p q : ℕ) (hq : Odd q) (c : ClassGroup (𝓞 (F p))) :
    classGroupModQToHGal p q hq (QuotientGroup.mk c) = classGroupToHGal p q hq c := rfl

lemma classGroupModQToHGal_surjective (p q : ℕ) (hq : Odd q) :
    Function.Surjective (classGroupModQToHGal p q hq) := by
  intro σ
  obtain ⟨c, hc⟩ := classGroupToHGal_surjective p q hq σ
  exact ⟨QuotientGroup.mk c, hc⟩

end Catalan.A3
end
end


-- Catalan.Density.PrimeArtinDecomposition
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

lemma chosenFinitePlace_unramified_of_finitePlaces
    (hunram : IsUnramifiedAtFinitePlaces K L) (v : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceIsUnramified (K := K) (L := L) v := by
  exact chosenFinitePlaceIsUnramified_of_isUnramifiedAt (K := K) (L := L) v
    (hunram (finitePlaceExtensionCentre (K := K) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)))

lemma primeArtin_zpowers_of_unramified
    (hunram : IsUnramifiedAtFinitePlaces K L) (v : HeightOneSpectrum (𝓞 K)) :
    finitePlaceDecompositionGroup (K := K) (L := L) v =
      Subgroup.zpowers
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) := by
  rw [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_inv,
    Subgroup.zpowers_inv]
  exact GlobalClassFieldTheory.GlobalClassFields.finitePlaceDecompositionGroup_eq_zpowers_finitePlacePrimeArtin_of_chosenUnramified
    v (chosenFinitePlace_unramified_of_finitePlaces K L hunram v)

lemma preservesPrime_iff_mem_zpowers_primeArtin
    (hunram : IsUnramifiedAtFinitePlaces K L) (P : HeightOneSpectrum (𝓞 L))
    (sigma : L ≃ₐ[K] L) :
    PreservesPrime sigma P.asIdeal ↔
      sigma ∈ Subgroup.zpowers
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) (finitePlaceBelow (K := K) P)) := by
  let instPlaceAction := finitePlaceMulAction K L
  have hiff : PreservesPrime sigma P.asIdeal ↔ finitePlaceEquiv K L sigma P = P := by
    let eO : 𝓞 L ≃+* 𝓞 L := (RingOfIntegers.mapAlgEquiv sigma).toRingEquiv
    constructor
    · intro hpres
      apply HeightOneSpectrum.ext
      rw [finitePlaceEquiv_asIdeal]
      apply Ideal.ext
      intro y
      obtain ⟨x, rfl⟩ := eO.surjective y
      exact (Ideal.apply_mem_of_equiv_iff).trans (hpres x).symm
    · intro hfix
      have hmap : P.asIdeal.map eO = P.asIdeal := by
        change P.asIdeal.map (RingOfIntegers.mapAlgEquiv sigma).toRingEquiv = P.asIdeal
        rw [← finitePlaceEquiv_asIdeal, hfix]
      intro x
      change eO x ∈ P.asIdeal ↔ x ∈ P.asIdeal
      calc
        eO x ∈ P.asIdeal ↔ eO x ∈ P.asIdeal.map eO := by rw [hmap]
        _ ↔ x ∈ P.asIdeal := Ideal.apply_mem_of_equiv_iff
  let v := finitePlaceBelow (K := K) P
  let w := (finitePlaceExtensionEquivAbove (K := K) (L := L) v).symm ⟨P, rfl⟩
  have hw : finitePlaceExtensionCentre (K := K) (L := L) v w = P := by
    have h := congrArg Subtype.val
      ((finitePlaceExtensionEquivAbove (K := K) (L := L) v).apply_symm_apply ⟨P, rfl⟩)
    exact h
  have hgroups : finitePlaceDecompositionGroup (K := K) (L := L) v =
      MulAction.stabilizer (L ≃ₐ[K] L) P := by
    change HilbertRamification.absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1 = _
    rw [absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
      (HeightOneSpectrum.adicAbv K v) (RayClass.adicAbv_isNontrivial v)
      (chosenFinitePlaceExtension (L := L) v) w]
    rw [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer v w, hw]
  rw [← primeArtin_zpowers_of_unramified K L hunram v, hgroups, MulAction.mem_stabilizer_iff]
  exact hiff

end Catalan.A3
end
end


-- Catalan.Density.ArtinIdele
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma classGroupArtinOfEverywhereUnramified_idele
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (hunram : IsEverywhereUnramified K L) (a : IdeleGroup K) :
    classGroupArtinOfEverywhereUnramified K L hunram (IdeleGroup.idealClass a) =
      GlobalClassFieldTheory.Reciprocity.arithmeticGlobalArtinMonoidHom K L a := by
  let instIdeleClassComm : IsMulCommutative (IdeleClassGroup K) :=
    ⟨⟨fun x y => mul_comm x y⟩⟩
  let instInfiniteUnramified : IsUnramifiedAtInfinitePlaces K L := hunram.infinitePlaces
  let E := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
    (K := K)
  have hclass : E.symm (IdeleGroup.idealClass a) =
      QuotientGroup.mk'
        (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldNormSubgroup (K := K))
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) := by
    apply E.injective
    rw [E.apply_symm_apply]
    rfl
  dsimp only [classGroupArtinOfEverywhereUnramified,
    GlobalClassFieldTheory.GlobalClassFields.classGroupToIdeleClassNormQuotient,
    MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom]
  rw [hclass,
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassFieldQuotientToIdeleClassNormQuotient_mk]
  change (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv K L).symm
    ((QuotientGroup.mk' (ideleClassNorm K L).range)
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup K)) a)) = _
  rw [GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk]
  exact DFunLike.congr_fun
    (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
      K L) a

end Catalan.A3
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticHilbertClassFieldReciprocity
section
open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    arithmeticHilbertClassFieldIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

public theorem
    arithmeticReciprocity_quotientTransport_globalNormResidue
    {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (H : Subgroup (IdeleClassGroup F))
    (h : (OrdinaryIdeleClass.normToBase F E).range = H)
    (c : IdeleClassGroup F) :
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
      QuotientGroup.mk' H c := by
  let e := arithmeticGlobalReciprocityContinuousMulEquiv F E
  let q :=
    QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase F E).range c
  have hsymm :
      e.symm q = arithmeticGlobalNormResidueMonoidHom F E c :=
    arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk F E c
  have he :
      e (arithmeticGlobalNormResidueMonoidHom F E c) = q := by
    calc
      e (arithmeticGlobalNormResidueMonoidHom F E c) =
          e (e.symm q) :=
        congrArg (fun σ => e σ) hsymm.symm
      _ = q := e.apply_symm_apply q
  calc
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
        QuotientGroup.quotientMulEquivOfEq h q :=
      congrArg
        (fun x => QuotientGroup.quotientMulEquivOfEq h x) he
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

public theorem
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
    {F E A : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group A]
    (H : Subgroup (IdeleClassGroup F))
    (h : (OrdinaryIdeleClass.normToBase F E).range = H)
    (f : (IdeleClassGroup F ⧸ H) ≃* A)
    (c : IdeleClassGroup F) :
    ((arithmeticGlobalReciprocityContinuousMulEquiv F E).toMulEquiv.trans
        ((QuotientGroup.quotientMulEquivOfEq h).trans f))
        (arithmeticGlobalNormResidueMonoidHom F E c) =
      f (QuotientGroup.mk' H c) := by
  calc
    ((arithmeticGlobalReciprocityContinuousMulEquiv F E).toMulEquiv.trans
        ((QuotientGroup.quotientMulEquivOfEq h).trans f))
        (arithmeticGlobalNormResidueMonoidHom F E c) =
      f
        (QuotientGroup.quotientMulEquivOfEq h
          (arithmeticGlobalReciprocityContinuousMulEquiv F E
            (arithmeticGlobalNormResidueMonoidHom F E c))) := rfl
    _ = f (QuotientGroup.mk' H c) :=
      congrArg f
        (arithmeticReciprocity_quotientTransport_globalNormResidue
          H h c)

public noncomputable def arithmeticBigHilbertClassFieldReciprocityData
    (K : Type) [Field K] [NumberField K] :
    { e : Gal((bigHilbertClassField K) / K) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup K,
        e (arithmeticGlobalNormResidueMonoidHom
            K (bigHilbertClassField K) c) =
          bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)) c) } :=
  ⟨(arithmeticGlobalReciprocityContinuousMulEquiv
      K (bigHilbertClassField K)).toMulEquiv.trans
      ((QuotientGroup.quotientMulEquivOfEq
        (bigHilbertClassField_ideleClassNorm_range_over_original
          (K := K))).trans
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K))),
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
      (bigHilbertClassFieldNormSubgroup (K := K))
      (bigHilbertClassField_ideleClassNorm_range_over_original
        (K := K))
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K))⟩

public noncomputable def arithmeticSmallHilbertClassFieldReciprocityData
    (K : Type) [Field K] [NumberField K] :
    { e : Gal((smallHilbertClassField K) / K) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup K,
        e (arithmeticGlobalNormResidueMonoidHom
            K (smallHilbertClassField K) c) =
          smallHilbertClassFieldQuotientEquivClassGroup
            (K := K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup (K := K)) c) } :=
  ⟨(arithmeticGlobalReciprocityContinuousMulEquiv
      K (smallHilbertClassField K)).toMulEquiv.trans
      ((QuotientGroup.quotientMulEquivOfEq
        (smallHilbertClassField_ideleClassNorm_range_over_original
          (K := K))).trans
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K))),
    arithmeticReciprocity_quotientTransport_trans_globalNormResidue
      (smallHilbertClassFieldNormSubgroup (K := K))
      (smallHilbertClassField_ideleClassNorm_range_over_original
        (K := K))
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K))⟩

noncomputable def
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal :
    Gal((bigHilbertClassField K) / K) ≃*
      RayClass.NarrowClassGroup K :=
  (arithmeticBigHilbertClassFieldReciprocityData K).1

@[simp]
theorem
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (bigHilbertClassField K) c) =
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact (arithmeticBigHilbertClassFieldReciprocityData K).2 c

@[simp]
theorem
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  rw [
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue,
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk]

noncomputable def
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal :
    Gal((smallHilbertClassField K) / K) ≃*
      ClassGroup (𝓞 K) :=
  (arithmeticSmallHilbertClassFieldReciprocityData K).1

@[simp]
theorem
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (smallHilbertClassField K) c) =
      smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact (arithmeticSmallHilbertClassFieldReciprocityData K).2 c

@[simp]
theorem
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (arithmeticGlobalNormResidueMonoidHom
          K (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  rw [
    arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue,
    smallHilbertClassFieldQuotientEquivClassGroup_mk]

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Density.PrimeFrobenius
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
noncomputable local instance instancePrimeFrobenius1IntegerAutSMulCommClass :
    CatalanProofSupport.instanceType (@integerAutSMulCommClass) := @integerAutSMulCommClass


lemma zpowers_canonicalFrob_eq_zpowers_primeArtin
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (hunram : IsUnramifiedAtFinitePlaces K L) (P : HeightOneSpectrum (𝓞 L))
    (rho : L ≃ₐ[K] L) (hfrob : IsArithFrobAt (𝓞 K) rho P.asIdeal) :
    Subgroup.zpowers rho = Subgroup.zpowers
      (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) (finitePlaceBelow (K := K) P)) := by
  have hinertia : InertiaTrivial K L P.asIdeal :=
    (inertiaTrivial_iff_isUnramifiedAt K L P.asIdeal P.ne_bot).mpr (hunram P)
  ext sigma
  exact (preservesPrime_iff_mem_zpowers_of_canonicalFrob K L P.asIdeal P.isMaximal P.ne_bot
    rho hinertia hfrob sigma).symm.trans
      (preservesPrime_iff_mem_zpowers_primeArtin K L hunram P sigma)

end Catalan.A3
end
end


-- Catalan.Density.PrimeArtinFormula
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma classGroupArtinOfEverywhereUnramified_prime
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (hunram : IsEverywhereUnramified K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    classGroupArtinOfEverywhereUnramified K L hunram
      (ClassGroup.mk K (FractionalIdealGroup.prime v)) =
        GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v := by
  rw [← IdeleGroup.idealClass_finitePrimeIdele]
  simpa only [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin] using
    (classGroupArtinOfEverywhereUnramified_idele K L hunram
      (IdeleGroup.finitePrimeIdele v))

end Catalan.A3
end
end


-- Catalan.Density.HPrimeFrobenius
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3
noncomputable local instance instanceHPrimeFrobenius1IntegerAutSMulCommClass :
    CatalanProofSupport.instanceType (@integerAutSMulCommClass) := @integerAutSMulCommClass


lemma classGroupToHGal_prime_zpowers_of_rationalFrob
    (p q : ℕ) [Fact q.Prime] (hq : Odd q)
    (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (ell : ℕ) (hell : ell.Prime) (P : Ideal (𝓞 (T p q)))
    (hfrob : IsArithmeticFrob ell P (sigmaB.restrictScalars ℚ))
    (v : HeightOneSpectrum (𝓞 (F p))) (hv : v.asIdeal = P.under (𝓞 (F p))) :
    Subgroup.zpowers
      (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) =
        Subgroup.zpowers (restrictTToH p q sigmaB) := by
  have instNumberFieldH : NumberField (Hsub p q) := numberField_Hsub p q hq
  have instNumberFieldT : NumberField (T p q) := numberField_T p q hq
  have instFiniteH : FiniteDimensional (F p) (Hsub p q) := finiteDimensional_Hsub p q hq
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instAbelianH : IsAbelianGalois (F p) (Hsub p q) :=
    { is_comm.comm := Hsub_gal_mul_comm p q }
  have instMaxP : P.IsMaximal := hfrob.1
  have hPbot : P ≠ ⊥ := hfrob.2.1
  let Q : HeightOneSpectrum (𝓞 (Hsub p q)) :=
    ⟨P.under (𝓞 (Hsub p q)), inferInstance,
      Ideal.under_ne_bot (𝓞 (Hsub p q)) hPbot⟩
  have hbelow : finitePlaceBelow (K := F p) Q = v := by
    apply HeightOneSpectrum.ext
    rw [finitePlaceBelow_asIdeal]
    change (P.under (𝓞 (Hsub p q))).under (𝓞 (F p)) = v.asIdeal
    rw [Ideal.under_under, hv]
  have hcard : Nat.card (𝓞 (F p) ⧸ Q.asIdeal.under (𝓞 (F p))) = ell := by
    change Nat.card (𝓞 (F p) ⧸ (P.under (𝓞 (Hsub p q))).under (𝓞 (F p))) = ell
    rw [Ideal.under_under]
    apply card_quotient_under_of_arithmeticFrob_fixes (F p) (T p q) ell hell P
      (sigmaB.restrictScalars ℚ) hfrob
    intro x
    exact (sigmaB.restrictScalars (F p)).commutes x
  have hfrobH : IsArithFrobAt (𝓞 (F p)) (restrictTToH p q sigmaB) Q.asIdeal := by
    apply relativeFrob_congruence_of_rationalFrob_compatible (F p) (Hsub p q) (T p q)
      ell P (sigmaB.restrictScalars ℚ) (restrictTToH p q sigmaB) hfrob _ hcard
    intro x
    exact (restrictTToH_commutes p q sigmaB x).symm
  have hw := unramifiedAbelianQ_Hsub p q hq
  have hunram : IsUnramifiedAtFinitePlaces (F p) (Hsub p q) :=
    unramifiedAbelianQ_finitePlaces p q (Hsub p q) hw
  have hclass :
      classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v)) =
        GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := F p) (L := Hsub p q) v := by
    exact classGroupArtinOfEverywhereUnramified_prime (F p) (Hsub p q)
      ⟨hunram, unramifiedAbelianQ_infinitePlaces p q hq (Hsub p q) hw⟩ v
  rw [hclass, ← hbelow]
  exact (zpowers_canonicalFrob_eq_zpowers_primeArtin (F p) (Hsub p q) hunram Q
    (restrictTToH p q sigmaB) hfrobH).symm

lemma exists_H_prime_class_of_rationalFrob
    (p q : ℕ) [Fact q.Prime] (hq : Odd q)
    (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (ell : ℕ) (hell : ell.Prime) (P : Ideal (𝓞 (T p q)))
    (hfrob : IsArithmeticFrob ell P (sigmaB.restrictScalars ℚ)) :
    ∃ v : HeightOneSpectrum (𝓞 (F p)),
      v.asIdeal = P.under (𝓞 (F p)) ∧ Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell ∧
      Subgroup.zpowers
        (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) =
          Subgroup.zpowers (restrictTToH p q sigmaB) := by
  have instNumberFieldT : NumberField (T p q) := numberField_T p q hq
  have instMaxP : P.IsMaximal := hfrob.1
  let v : HeightOneSpectrum (𝓞 (F p)) :=
    ⟨P.under (𝓞 (F p)), inferInstance, Ideal.under_ne_bot (𝓞 (F p)) hfrob.2.1⟩
  refine ⟨v, rfl, ?_, classGroupToHGal_prime_zpowers_of_rationalFrob
    p q hq sigmaB ell hell P hfrob v rfl⟩
  apply card_quotient_under_of_arithmeticFrob_fixes (F p) (T p q) ell hell P
    (sigmaB.restrictScalars ℚ) hfrob
  intro x
  exact (sigmaB.restrictScalars (F p)).commutes x

end Catalan.A3
end
end


-- Catalan.Density.SelectorPrimes
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

private lemma zpowers_pow_eq_of_prime_exponent {G : Type*} [Group G]
    (q : ℕ) (hq : q.Prime) (g : G) (hg : g ^ q = 1)
    (a : ℕ) (ha0 : 0 < a) (haq : a < q) :
    Subgroup.zpowers (g ^ a) = Subgroup.zpowers g := by
  have hcop : a.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 haq)).symm
  have hord : a.Coprime (orderOf g) := Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hg) hcop
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) a)
  · exact Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hord)

lemma exists_prime_class_of_selector_avoiding
    (p q : ℕ) [Fact q.Prime] (hp : 0 < p) (hq : Odd q)
    (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (hselector : Selector p q (sigmaB.restrictScalars ℚ)) (S : Finset ℕ) :
    ∃ ell : ℕ, ell.Prime ∧ ell ∉ S ∧
      ∃ (P : Ideal (𝓞 (T p q))) (a : ℕ) (v : HeightOneSpectrum (𝓞 (F p))),
        0 < a ∧ a < q ∧ IsArithmeticFrob ell P ((sigmaB.restrictScalars ℚ) ^ a) ∧
        v.asIdeal = P.under (𝓞 (F p)) ∧ Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell ∧
        Subgroup.zpowers
          (classGroupToHGal p q hq (ClassGroup.mk (F p) (FractionalIdealGroup.prime v))) =
            Subgroup.zpowers (restrictTToH p q sigmaB) := by
  have instNumberFieldT : NumberField (T p q) := numberField_T p q hq
  have instGaloisT : IsGalois ℚ (T p q) := isGalois_T_rat p q hp hq.pos
  obtain ⟨ell, hell, havoid, P, a, ha0, haq, hfrob⟩ :=
    exists_arithmeticFrob_nonzero_power (T p q) q (Fact.out : q.Prime)
      (sigmaB.restrictScalars ℚ) hselector.ne_one hselector.pow_eq_one
      hselector.centralizer_exponent S
  have hfrob' : IsArithmeticFrob ell P ((sigmaB ^ a).restrictScalars ℚ) := by
    have heq : (sigmaB ^ a).restrictScalars ℚ = (sigmaB.restrictScalars ℚ) ^ a :=
      (AlgEquiv.restrictScalarsHom ℚ).map_pow sigmaB a
    rw [heq]
    exact hfrob
  obtain ⟨v, hv, hnorm, hcycle⟩ :=
    exists_H_prime_class_of_rationalFrob p q hq (sigmaB ^ a) ell hell P hfrob'
  refine ⟨ell, hell, havoid, P, a, v, ha0, haq, hfrob, hv, hnorm, ?_⟩
  rw [hcycle, map_pow]
  exact zpowers_pow_eq_of_prime_exponent q (Fact.out : q.Prime)
    (restrictTToH p q sigmaB) (Hsub_gal_pow_eq_one p q _) a ha0 haq

end Catalan.A3
end
end

