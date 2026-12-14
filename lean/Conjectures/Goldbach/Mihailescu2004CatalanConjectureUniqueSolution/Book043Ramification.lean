import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book038LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book041Valuation

-- ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
section
noncomputable section

universe u v w

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open RamificationTheory.HilbertRamification.ValuationSubring

variable (K : Type u) {L : Type w} [Field K] [Field L] [Algebra K L]

def absoluteValueDecompositionGroup (w : AbsoluteValue L ℝ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := { σ | ∀ x : L, w (σ x) < 1 ↔ w x < 1 }
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    exact (hσ (τ x)).trans (hτ x)
  inv_mem' := by
    intro σ hσ x
    have h := hσ (σ⁻¹ x)
    simpa using h.symm

@[simp] theorem mem_absoluteValueDecompositionGroup_iff
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    σ ∈ absoluteValueDecompositionGroup K w ↔
      ∀ x : L, w (σ x) < 1 ↔ w x < 1 :=
  Iff.rfl

theorem mem_absoluteValueDecompositionGroup_iff_equivalent
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    σ ∈ absoluteValueDecompositionGroup K w ↔
      LubinTate.Valuations.EquivalentAbsoluteValues
        (w.comp (f := σ.toRingEquiv.toRingHom) σ.injective) w := by
  rw [LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv,
    AbsoluteValue.isEquiv_iff_lt_one_iff]
  rfl

theorem mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
    {K₀ : Type u} {L₀ : Type w} [Field K₀] [Field L₀] [Algebra K₀ L₀]
    (vK : AbsoluteValue K₀ ℝ) (hvK : vK.IsNontrivial)
    (vL : AbsoluteValueExtension vK L₀) (σ : L₀ ≃ₐ[K₀] L₀) :
    σ ∈ absoluteValueDecompositionGroup K₀ vL.1 ↔
      absoluteValueExtensionConjugate vK vL σ = vL := by
  rw [mem_absoluteValueDecompositionGroup_iff_equivalent]
  change
    LubinTate.Valuations.EquivalentAbsoluteValues
        (absoluteValueExtensionConjugate vK vL σ).1 vL.1 ↔ _
  constructor
  · exact equivalent_exactExtensions_eq vK hvK
      (absoluteValueExtensionConjugate vK vL σ) vL
  · intro h
    rw [h]
    exact LubinTate.Valuations.equivalentAbsoluteValues_refl vL.1

section IntermediateField

variable {M : Type v} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

theorem decompositionGroupRestriction_restrictAutomorphismScalars_injective :
    Function.Injective
      (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
        (K := K) (M := M) (L := L)) := by
  intro σ τ h
  ext x
  exact DFunLike.congr_fun h x

theorem decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[M] L) :
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars (K := K) (M := M) σ ∈
        absoluteValueDecompositionGroup K w ↔
      σ ∈ absoluteValueDecompositionGroup M w :=
  Iff.rfl

theorem decompositionGroupRestriction_absoluteValueDecompositionGroup_range_eq_inf
    (w : AbsoluteValue L ℝ) :
    Subgroup.map
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars (K := K) (M := M))
        (absoluteValueDecompositionGroup M w) =
      absoluteValueDecompositionGroup K w ⊓
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := K) (M := M) w τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := K) (M := M) w τ).mp hσ,
        rfl⟩

end IntermediateField

namespace ValuationSubring

section NonarchimedeanIntermediateField

variable {M : Type v} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

theorem decompositionGroupRestriction_inertiaGroupInAut_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (inertiaGroupInAut M A) =
      inertiaGroupInAut K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, ⟨δ, hδ, rfl⟩, rfl⟩
    refine ⟨?_, ⟨(δ : L ≃ₐ[M] L), rfl⟩⟩
    exact
      ⟨decompositionGroupRestrictScalars (K := K) (M := M) A δ,
        (mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A δ).mpr hδ,
        rfl⟩
  · rintro ⟨hσ, τ, rfl⟩
    rcases hσ with ⟨δ, hδ, hδτ⟩
    let δM : decompositionGroup M A :=
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp (hδτ ▸ δ.property)⟩
    have hrestrict :
        decompositionGroupRestrictScalars (K := K) (M := M) A δM = δ := by
      apply Subtype.ext
      exact hδτ.symm
    have hδM : δM ∈ inertiaGroup M A :=
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A δM).mp (hrestrict ▸ hδ)
    refine ⟨τ, ?_, rfl⟩
    exact ⟨δM, hδM, rfl⟩

theorem decompositionGroupRestriction_ramificationGroupInAut_range_eq_inf
    (A : ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (ramificationGroupInAut M A) =
      ramificationGroupInAut K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, ⟨ι, hι, rfl⟩, rfl⟩
    refine ⟨?_, ⟨inertiaGroupToAut (K := M) A ι, rfl⟩⟩
    exact
      ⟨inertiaGroupRestrictScalars (K := K) (M := M) A ι,
        (mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A ι).mpr hι,
        rfl⟩
  · rintro ⟨hσ, τ, rfl⟩
    rcases hσ with ⟨ι, hι, hιτ⟩
    let δM : decompositionGroup M A :=
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp
            (hιτ ▸ (ι : decompositionGroup K A).property)⟩
    have hrestrictD :
        decompositionGroupRestrictScalars (K := K) (M := M) A δM =
          (ι : decompositionGroup K A) := by
      apply Subtype.ext
      exact hιτ.symm
    have hδM : δM ∈ inertiaGroup M A :=
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A δM).mp (hrestrictD ▸ ι.property)
    let ιM : inertiaGroup M A := ⟨δM, hδM⟩
    have hrestrictI :
        inertiaGroupRestrictScalars (K := K) (M := M) A ιM = ι := by
      apply Subtype.ext
      exact hrestrictD
    have hιM : ιM ∈ ramificationGroup M A :=
      (mem_ramificationGroup_restrictScalars_iff
        (K := K) (M := M) A ιM).mp (hrestrictI ▸ hι)
    refine ⟨τ, ?_, rfl⟩
    exact ⟨ιM, hιM, rfl⟩

end NonarchimedeanIntermediateField

end ValuationSubring

end HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
section
noncomputable section

universe u v u' v'

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open scoped Pointwise

variable {K : Type u} {L : Type v} {K' : Type u'} {L' : Type v'}
variable [Field K] [Field L] [Field K'] [Field L']
variable [Algebra K L] [Algebra K' L']

section GaloisPullback

variable (tauK : K →+* K') (tauL : L →+* L')
variable (hsquare : tauL.comp (algebraMap K L) =
  (algebraMap K' L').comp tauK)
variable [Normal K L]

include hsquare in
def galoisPullbackElement (sigma : L' ≃ₐ[K'] L') : L ≃ₐ[K] L := by
  letI : Algebra K K' := tauK.toAlgebra
  letI : Algebra K L' := ((algebraMap K' L').comp tauK).toAlgebra
  letI : Algebra L L' := tauL.toAlgebra
  letI : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      simpa only [RingHom.algebraMap_toAlgebra] using hsquare.symm)
  let tauLK : L →ₐ[K] L' :=
    { tauL with
      commutes' := fun x => by
        exact (congrFun (RingHom.coe_coe tauL) _).trans
          (DFunLike.congr_fun hsquare x) }
  exact
    Normal.algHomEquivAut K L' L
      ((sigma.restrictScalars K).toAlgHom.comp
        tauLK)

private theorem galoisPullbackElement_commutes
    (sigma : L' ≃ₐ[K'] L') (x : L) :
    tauL (galoisPullbackElement tauK tauL hsquare sigma x) =
      sigma (tauL x) := by
  let : Algebra K K' := tauK.toAlgebra
  let : Algebra K L' := ((algebraMap K' L').comp tauK).toAlgebra
  let : Algebra L L' := tauL.toAlgebra
  let : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      simpa only [RingHom.algebraMap_toAlgebra] using hsquare.symm)
  let tauLK : L →ₐ[K] L' :=
    { tauL with
      commutes' := fun y => by
        exact (congrFun (RingHom.coe_coe tauL) _).trans
          (DFunLike.congr_fun hsquare y) }
  change algebraMap L L'
      (galoisPullbackElement tauK tauL hsquare sigma x) = _
  change algebraMap L L'
      ((((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal' L) x) = _
  rw [show
      (((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal' L) x =
        (((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal L) x by
      apply congrFun
      exact AlgEquiv.coe_ofBijective _ _]
  rw [AlgHom.restrictNormal_commutes]
  rfl

include hsquare in

def galoisPullback_galoisPullback : (L' ≃ₐ[K'] L') →* (L ≃ₐ[K] L) where
  toFun := galoisPullbackElement tauK tauL hsquare
  map_one' := by
    ext x
    apply tauL.injective
    rw [galoisPullbackElement_commutes]
    simp
  map_mul' sigma rho := by
    ext x
    apply tauL.injective
    rw [galoisPullbackElement_commutes]
    change sigma (rho (tauL x)) =
      tauL (galoisPullbackElement tauK tauL hsquare sigma
        (galoisPullbackElement tauK tauL hsquare rho x))
    rw [galoisPullbackElement_commutes, galoisPullbackElement_commutes]

@[simp] theorem galoisPullback_galoisPullback_commutes
    (sigma : L' ≃ₐ[K'] L') (x : L) :
    tauL (galoisPullback_galoisPullback tauK tauL hsquare sigma x) =
      sigma (tauL x) :=
  galoisPullbackElement_commutes tauK tauL hsquare sigma x

include hsquare in

def galoisPullback_absoluteValueDecompositionGroupMap (w' : AbsoluteValue L' ℝ) :
    absoluteValueDecompositionGroup K' w' →*
      absoluteValueDecompositionGroup K (w'.comp (f := tauL) tauL.injective) where
  toFun sigma :=
    ⟨galoisPullback_galoisPullback tauK tauL hsquare (sigma : L' ≃ₐ[K'] L'), by
      intro x
      change w' (tauL
          (galoisPullback_galoisPullback tauK tauL hsquare
            (sigma : L' ≃ₐ[K'] L') x)) < 1 ↔
        w' (tauL x) < 1
      rw [galoisPullback_galoisPullback_commutes]
      exact sigma.property (tauL x)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_galoisPullback tauK tauL hsquare)
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_galoisPullback tauK tauL hsquare)
      (sigma : L' ≃ₐ[K'] L') (rho : L' ≃ₐ[K'] L')

namespace ValuationSubring

open RamificationTheory.HilbertRamification.ValuationSubring

variable (A' : ValuationSubring L')

abbrev pulledValuationSubring : ValuationSubring L :=
  A'.comap tauL

theorem mem_nonunits_pulled_iff (x : L) :
    x ∈ (pulledValuationSubring tauL A').nonunits ↔
      tauL x ∈ A'.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  constructor
  · rintro (rfl | hx)
    · exact Or.inl (map_zero tauL)
    · exact Or.inr (by
        simpa only [map_inv₀, ValuationSubring.mem_comap] using hx)
  · rintro (hx | hx)
    · exact Or.inl (tauL.injective (by simpa using hx))
    · exact Or.inr (by
        simpa only [map_inv₀, ValuationSubring.mem_comap] using hx)

private theorem units_map_mem_principalUnitGroup_iff (x : Lˣ) :
    Units.map tauL x ∈ A'.principalUnitGroup ↔
      x ∈ (pulledValuationSubring tauL A').principalUnitGroup := by
  rw [ValuationSubring.mem_principalUnitGroup_iff,
    ValuationSubring.mem_principalUnitGroup_iff]
  have h := (mem_nonunits_pulled_iff tauL A' ((x : L) - 1)).symm
  have hcoe :
      (↑(Units.map (tauL : L →* L') x) : L') = tauL (x : L) :=
    (Units.coe_map (tauL : L →* L') x).trans
      (congrFun (RingHom.coe_coe tauL) _)
  rw [hcoe]
  simpa only [ValuationSubring.mem_nonunits_iff, map_sub, map_one] using h

theorem mem_inertiaGroup_iff_sub_mem_nonunits_baseChange
    {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E]
    (A : ValuationSubring E) (sigma : decompositionGroup F A) :
    sigma ∈ inertiaGroup F A ↔
      ∀ x : A,
        ((sigma : E ≃ₐ[F] E) (x : E) - (x : E)) ∈ A.nonunits := by
  change residueAction F A sigma = 1 ↔ _
  constructor
  · intro hsigma x
    have happ := congrArg
      (fun e : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A =>
        e (IsLocalRing.residue A x)) hsigma
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x at happ
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
      at happ
    exact A.coe_mem_nonunits_iff.mpr happ
  · intro hsigma
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    exact A.coe_mem_nonunits_iff.mp (hsigma x)

include hsquare in

def galoisPullback_decompositionGroupMap :
    decompositionGroup K' A' →*
      decompositionGroup K (pulledValuationSubring tauL A') where
  toFun sigma :=
    ⟨galoisPullback_galoisPullback tauK tauL hsquare (sigma : L' ≃ₐ[K'] L'), by
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change tauL
          ((galoisPullback_galoisPullback tauK tauL hsquare
            (sigma : L' ≃ₐ[K'] L'))⁻¹ x) ∈ A' ↔
        tauL x ∈ A'
      have hinv := galoisPullback_galoisPullback_commutes
        tauK tauL hsquare ((sigma : L' ≃ₐ[K'] L')⁻¹) x
      rw [← map_inv, hinv]
      have hsigma : (sigma : L' ≃ₐ[K'] L') • A' = A' := sigma.property
      have hmem :=
        congrArg (fun B : ValuationSubring L' => tauL x ∈ B) hsigma
      simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        AlgEquiv.smul_def] at hmem
      exact ⟨fun h => hmem.mp h, fun h => hmem.symm.mp h⟩⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_galoisPullback tauK tauL hsquare)
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_galoisPullback tauK tauL hsquare)
      (sigma : L' ≃ₐ[K'] L') (rho : L' ≃ₐ[K'] L')

theorem decompositionGroupMap_commutes
    (sigma : decompositionGroup K' A') (x : L) :
    tauL ((((galoisPullback_decompositionGroupMap tauK tauL hsquare A' sigma :
      decompositionGroup K (pulledValuationSubring tauL A')) :
        L ≃ₐ[K] L) x)) =
      (sigma : L' ≃ₐ[K'] L') (tauL x) :=
  galoisPullback_galoisPullback_commutes tauK tauL hsquare
    (sigma : L' ≃ₐ[K'] L') x

include hsquare in

def galoisPullback_inertiaGroupMap :
    inertiaGroup K' A' →*
      inertiaGroup K (pulledValuationSubring tauL A') where
  toFun sigma := by
    let delta := galoisPullback_decompositionGroupMap tauK tauL hsquare A'
      (sigma : decompositionGroup K' A')
    refine ⟨delta, ?_⟩
    rw [mem_inertiaGroup_iff_sub_mem_nonunits_baseChange]
    intro x
    rw [mem_nonunits_pulled_iff]
    rw [map_sub, decompositionGroupMap_commutes]
    exact (mem_inertiaGroup_iff_sub_mem_nonunits_baseChange A'
      (sigma : decompositionGroup K' A')).mp sigma.property
      ⟨tauL (x : L), x.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_decompositionGroupMap tauK tauL hsquare A')
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_decompositionGroupMap tauK tauL hsquare A')
      (sigma : decompositionGroup K' A') (rho : decompositionGroup K' A')

private theorem inertiaGroupMap_commutes
    (sigma : inertiaGroup K' A') (x : L) :
    tauL (((((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
      inertiaGroup K (pulledValuationSubring tauL A')) :
        decompositionGroup K (pulledValuationSubring tauL A')) :
          L ≃ₐ[K] L) x)) =
      (((sigma : inertiaGroup K' A') : decompositionGroup K' A') :
        L' ≃ₐ[K'] L') (tauL x) := by
  simpa [galoisPullback_inertiaGroupMap] using
    decompositionGroupMap_commutes tauK tauL hsquare A'
      (sigma : decompositionGroup K' A') x

private theorem automorphismUnitQuotient_map
    (sigma : inertiaGroup K' A') (x : Lˣ) :
    Units.map tauL
        (automorphismUnitQuotient K (pulledValuationSubring tauL A')
          ((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
            inertiaGroup K (pulledValuationSubring tauL A')) :
              decompositionGroup K (pulledValuationSubring tauL A')) x) =
      automorphismUnitQuotient K' A'
        (sigma : decompositionGroup K' A') (Units.map tauL x) := by
  ext
  simp [automorphismUnitQuotient, inertiaGroupMap_commutes]

private theorem ramificationPredicate_map
    (sigma : inertiaGroup K' A')
    (hsigma : ∀ y : L'ˣ,
      automorphismUnitQuotient K' A' (sigma : decompositionGroup K' A') y ∈
        A'.principalUnitGroup) :
    ∀ x : Lˣ,
    automorphismUnitQuotient K (pulledValuationSubring tauL A')
        ((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
          inertiaGroup K (pulledValuationSubring tauL A')) :
            decompositionGroup K (pulledValuationSubring tauL A')) x ∈
      (pulledValuationSubring tauL A').principalUnitGroup := by
  intro x
  specialize hsigma (Units.map tauL x)
  rw [← units_map_mem_principalUnitGroup_iff tauL A']
  rw [automorphismUnitQuotient_map]
  exact hsigma

include hsquare in

def galoisPullback_ramificationGroupMap :
    ramificationGroup K' A' →*
      ramificationGroup K (pulledValuationSubring tauL A') :=
  ((galoisPullback_inertiaGroupMap tauK tauL hsquare A').domRestrict
      (ramificationGroup K' A')).codRestrict
    (ramificationGroup K (pulledValuationSubring tauL A'))
    (fun sigma => by
      change ∀ x : Lˣ,
        automorphismUnitQuotient K (pulledValuationSubring tauL A')
            ((galoisPullback_inertiaGroupMap tauK tauL hsquare A'
              (sigma : inertiaGroup K' A') :
                inertiaGroup K (pulledValuationSubring tauL A')) :
                  decompositionGroup K (pulledValuationSubring tauL A')) x ∈
          (pulledValuationSubring tauL A').principalUnitGroup
      apply ramificationPredicate_map tauK tauL hsquare A'
      have hsigma := sigma.property
      change ∀ y : L'ˣ,
        automorphismUnitQuotient K' A'
            ((sigma : inertiaGroup K' A') : decompositionGroup K' A') y ∈
          A'.principalUnitGroup at hsigma
      exact hsigma)

end ValuationSubring

end GaloisPullback

end HilbertRamification

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.DecompositionField
section
noncomputable section

universe u v

namespace HilbertRamification

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

abbrev absoluteValueDecompositionField (w : AbsoluteValue L ℝ) :
    IntermediateField K L :=
  IntermediateField.fixedField (absoluteValueDecompositionGroup K w)

@[simp] theorem mem_absoluteValueDecompositionField_iff
    (w : AbsoluteValue L ℝ) (x : L) :
    x ∈ absoluteValueDecompositionField K w ↔
      ∀ σ ∈ absoluteValueDecompositionGroup K w, σ x = x :=
  IntermediateField.mem_fixedField_iff (H := absoluteValueDecompositionGroup K w) x

theorem absoluteValueDecompositionGroup_isClosed
    [Algebra.IsAlgebraic K L] (w : AbsoluteValue L ℝ) :
    IsClosed (absoluteValueDecompositionGroup K w : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun σ hσ => by
    rw [Set.mem_compl_iff, SetLike.mem_coe,
      mem_absoluteValueDecompositionGroup_iff] at hσ
    rcases Classical.not_forall.mp hσ with ⟨x, hx⟩
    let E : IntermediateField K L := IntermediateField.adjoin K {x}
    let : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral x)
    apply mem_nhds_iff.mpr
    refine ⟨σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
    · intro τ hτ
      rcases Set.mem_smul_set.mp hτ with ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe,
        mem_absoluteValueDecompositionGroup_iff]
      intro hmem
      apply hx
      have hgx : g x = x :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg x
          (IntermediateField.subset_adjoin (F := K) (S := {x}) (by simp))
      simpa [AlgEquiv.mul_apply, hgx] using hmem x
    · exact E.fixingSubgroup_isOpen.smul σ
    · exact ⟨1, E.fixingSubgroup.one_mem, by simp⟩

theorem absoluteValueDecompositionField_fixingSubgroup_eq
    [IsGalois K L] (w : AbsoluteValue L ℝ) :
    (absoluteValueDecompositionField K w).fixingSubgroup =
      absoluteValueDecompositionGroup K w := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨absoluteValueDecompositionGroup K w, absoluteValueDecompositionGroup_isClosed K w⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

end HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
section
noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section LocalizationLift

variable (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)

def valuationPreservingWithAbsRingEquiv
    (σ : L ≃ₐ[K] L) : WithAbs w.1 ≃+* WithAbs w.1 :=
  (WithAbs.equiv w.1).trans
    (σ.toRingEquiv.trans (WithAbs.equiv w.1).symm)

@[simp] theorem valuationPreservingWithAbsRingEquiv_apply
    (σ : L ≃ₐ[K] L) (x : L) :
    WithAbs.equiv w.1
        (valuationPreservingWithAbsRingEquiv vK w σ
          ((WithAbs.equiv w.1).symm x)) = σ x :=
  rfl

theorem valuationPreservingWithAbsRingEquiv_isometry
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    Isometry (valuationPreservingWithAbsRingEquiv vK w σ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  exact hσ (WithAbs.equiv w.1 x)

theorem valuationPreservingWithAbsRingEquiv_symm_isometry
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    Isometry (valuationPreservingWithAbsRingEquiv vK w σ).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  have h := hσ (σ⁻¹ (WithAbs.equiv w.1 x))
  simpa [valuationPreservingWithAbsRingEquiv] using h.symm

def valuationPreservingCompletionRingEquiv
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    w.1.Completion ≃+* w.1.Completion :=
  ((AbsoluteValue.Completion.equiv w.1).trans
    (UniformSpace.Completion.mapRingEquiv
      (valuationPreservingWithAbsRingEquiv vK w σ)
      (valuationPreservingWithAbsRingEquiv_isometry vK w σ hσ).continuous
      (valuationPreservingWithAbsRingEquiv_symm_isometry vK w σ hσ).continuous)).trans
    (AbsoluteValue.Completion.equiv w.1).symm

@[simp] theorem valuationPreservingCompletionRingEquiv_toCompletion
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) (x : L) :
    valuationPreservingCompletionRingEquiv vK w σ hσ
        (AbsoluteValue.toCompletion w.1 x) =
      AbsoluteValue.toCompletion w.1 (σ x) := by
  apply AbsoluteValue.Completion.toCompletion_injective w.1
  simp only [valuationPreservingCompletionRingEquiv, RingEquiv.trans_apply,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.Completion.toCompletion_ofCompletion, AbsoluteValue.toCompletion_apply,
    AbsoluteValue.Completion.toCompletion_coe, UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe
      (valuationPreservingWithAbsRingEquiv_isometry vK w σ hσ).uniformContinuous]
  rfl

theorem valuationPreservingCompletionRingEquiv_completionMap
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    (x : vK.Completion) :
    valuationPreservingCompletionRingEquiv vK w σ hσ
        (AbsoluteValue.completionMap vK w.1 w.2 x) =
      AbsoluteValue.completionMap vK w.1 w.2 x := by
  have hfun :
      (fun y : vK.Completion =>
        valuationPreservingCompletionRingEquiv vK w σ hσ
          (AbsoluteValue.completionMap vK w.1 w.2 y)) =
        AbsoluteValue.completionMap vK w.1 w.2 := by
    apply AbsoluteValue.Completion.ext
    · simp only [valuationPreservingCompletionRingEquiv, RingEquiv.trans_apply, AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.equiv_apply, UniformSpace.Completion.mapRingEquiv_apply]
      exact (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp
        (UniformSpace.Completion.continuous_map.comp
          ((AbsoluteValue.Completion.continuous_toCompletion w.1).comp
            (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous))
    · exact (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
    · intro y
      have hy : (y : vK.Completion) =
          algebraMap K vK.Completion (WithAbs.equiv vK y) := by
        rw [← AbsoluteValue.toCompletion_eq_algebraMap]
        simp
      rw [hy, AbsoluteValue.completionMap_coe]
      change
        valuationPreservingCompletionRingEquiv vK w σ hσ
            (AbsoluteValue.toCompletion w.1
              (algebraMap K L (WithAbs.equiv vK y))) =
          AbsoluteValue.toCompletion w.1
            (algebraMap K L (WithAbs.equiv vK y))
      rw [valuationPreservingCompletionRingEquiv_toCompletion, σ.commutes]
  exact congrFun hfun x

theorem valuationPreservingCompletionRingEquiv_mem_localization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    {z : w.1.Completion} (hz : z ∈ AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    valuationPreservingCompletionRingEquiv vK w σ hσ z ∈
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  apply IntermediateField.adjoin_induction
      (motive := fun x (_ : x ∈ E) =>
        valuationPreservingCompletionRingEquiv vK w σ hσ x ∈ E)
      (s := Set.range (AbsoluteValue.toCompletion w.1))
  · intro x hx
    rcases hx with ⟨a, rfl⟩
    rw [valuationPreservingCompletionRingEquiv_toCompletion]
    exact IntermediateField.subset_adjoin vK.Completion _ ⟨σ a, rfl⟩
  · intro x
    change
      valuationPreservingCompletionRingEquiv vK w σ hσ
          (AbsoluteValue.completionMap vK w.1 w.2 x) ∈ E
    rw [valuationPreservingCompletionRingEquiv_completionMap]
    exact E.algebraMap_mem x
  · intro x y hx hy hx' hy'
    simpa only [map_add] using E.add_mem hx' hy'
  · intro x hx hx'
    simpa only [map_inv₀] using E.inv_mem hx'
  · intro x y hx hy hx' hy'
    simpa only [map_mul] using E.mul_mem hx' hy'
  · exact hz

theorem valuationPreservingCompletionRingEquiv_symm_mem_localization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    {z : w.1.Completion} (hz : z ∈ AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    (valuationPreservingCompletionRingEquiv vK w σ hσ).symm z ∈
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  apply IntermediateField.adjoin_induction
      (motive := fun x (_ : x ∈ E) =>
        (valuationPreservingCompletionRingEquiv vK w σ hσ).symm x ∈ E)
      (s := Set.range (AbsoluteValue.toCompletion w.1))
  · intro x hx
    rcases hx with ⟨a, rfl⟩
    have hgen := valuationPreservingCompletionRingEquiv_toCompletion
      vK w σ hσ (σ⁻¹ a)
    have hsymm :
        (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
            (AbsoluteValue.toCompletion w.1 a) =
          AbsoluteValue.toCompletion w.1 (σ⁻¹ a) := by
      rw [← (valuationPreservingCompletionRingEquiv vK w σ hσ).injective.eq_iff,
        (valuationPreservingCompletionRingEquiv vK w σ hσ).apply_symm_apply]
      simpa using hgen.symm
    rw [hsymm]
    exact IntermediateField.subset_adjoin vK.Completion _ ⟨σ⁻¹ a, rfl⟩
  · intro x
    have hbase := valuationPreservingCompletionRingEquiv_completionMap
      vK w σ hσ x
    have hsymm :
        (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
            (AbsoluteValue.completionMap vK w.1 w.2 x) =
          AbsoluteValue.completionMap vK w.1 w.2 x := by
      rw [← (valuationPreservingCompletionRingEquiv vK w σ hσ).injective.eq_iff,
        (valuationPreservingCompletionRingEquiv vK w σ hσ).apply_symm_apply]
      exact hbase.symm
    change
      (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
          (AbsoluteValue.completionMap vK w.1 w.2 x) ∈ E
    rw [hsymm]
    exact E.algebraMap_mem x
  · intro x y hx hy hx' hy'
    simpa only [map_add] using E.add_mem hx' hy'
  · intro x hx hx'
    simpa only [map_inv₀] using E.inv_mem hx'
  · intro x y hx hy hx' hy'
    simpa only [map_mul] using E.mul_mem hx' hy'
  · exact hz

def valuationPreservingLocalizationAlgEquiv
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let e := valuationPreservingCompletionRingEquiv vK w σ hσ
  exact
    { toFun := fun z =>
        ⟨e z, valuationPreservingCompletionRingEquiv_mem_localization
          vK w σ hσ z.property⟩
      invFun := fun z =>
        ⟨e.symm z,
          valuationPreservingCompletionRingEquiv_symm_mem_localization
            vK w σ hσ z.property⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact e.symm_apply_apply z
      right_inv := fun z => by
        apply Subtype.ext
        exact e.apply_symm_apply z
      map_mul' := fun x y => by
        apply Subtype.ext
        exact e.map_mul x y
      map_add' := fun x y => by
        apply Subtype.ext
        exact e.map_add x y
      commutes' := fun x => by
        apply Subtype.ext
        exact valuationPreservingCompletionRingEquiv_completionMap
          vK w σ hσ x }

@[simp] theorem valuationPreservingLocalizationAlgEquiv_toLocalization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    valuationPreservingLocalizationAlgEquiv vK w σ hσ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (σ x) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  apply Subtype.ext
  exact valuationPreservingCompletionRingEquiv_toCompletion vK w σ hσ x

end LocalizationLift

section DecompositionEquiv

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)

include hvK

theorem absoluteValueDecompositionGroup_preserves_absoluteValue
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    w.1 ((σ : L ≃ₐ[K] L) x) = w.1 x := by
  have hσ :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w (σ : L ≃ₐ[K] L)).mp σ.property
  have hx := congrArg (fun q : AbsoluteValueExtension vK L => q.1 x) hσ
  simpa [absoluteValueExtensionConjugate,
    absoluteValueConjugate, AbsoluteValue.comp] using hx

omit hvK

variable [IsGalois K L]

include hvK

theorem localizationAbsoluteValue_algEquiv
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2)
    (x :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 (τ x) =
      AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 x := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let vhat := AbsoluteValue.completionAbsoluteValue vK
  let wloc := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  let : Algebra.IsAlgebraic vK.Completion E :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  let R := AbsoluteValue.uniqueAlgebraicExtension
    (K := vK.Completion) (L := E) vhat
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)
  have hwloc : wloc = R.extension := by
    apply R.unique
    intro y
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
  let wconj : AbsoluteValue E ℝ :=
    wloc.comp (f := τ.toRingEquiv.toRingHom) τ.injective
  have hwconj : wconj = R.extension := by
    apply R.unique
    intro y
    change wloc (τ (algebraMap vK.Completion E y)) = vhat y
    rw [τ.commutes]
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
  have h := congrArg (fun q : AbsoluteValue E ℝ => q x)
    (hwconj.trans hwloc.symm)
  exact h

omit hvK

def localizationAlgEquivRestrict
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) : L ≃ₐ[K] L := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let i : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  letI : Algebra K E := (i.comp (algebraMap K L)).toAlgebra
  let iAlg : L →ₐ[K] E :=
    { __ := i
      commutes' := fun x => by
        change i (algebraMap K L x) = (i.comp (algebraMap K L)) x
        rfl }
  letI : Algebra L E := i.toAlgebra
  letI : IsScalarTower K L E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let τK : E ≃ₐ[K] E :=
    { __ := τ.toRingEquiv
      commutes' := fun x => by
        change τ (i (algebraMap K L x)) = i (algebraMap K L x)
        rw [AbsoluteValue.toAlgebraicLocalization_algebraMap, τ.commutes] }
  exact Normal.algHomEquivAut K E L (τK.toAlgHom.comp iAlg)

theorem localizationAlgEquivRestrict_toLocalization
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2)
    (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        (localizationAlgEquivRestrict vK w τ x) =
      τ (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let i : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let : Algebra K E := (i.comp (algebraMap K L)).toAlgebra
  let iAlg : L →ₐ[K] E :=
    { __ := i
      commutes' := fun x => by
        change i (algebraMap K L x) = (i.comp (algebraMap K L)) x
        rfl }
  let : Algebra L E := i.toAlgebra
  let : IsScalarTower K L E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let τK : E ≃ₐ[K] E :=
    { __ := τ.toRingEquiv
      commutes' := fun y => by
        change τ (i (algebraMap K L y)) = i (algebraMap K L y)
        rw [AbsoluteValue.toAlgebraicLocalization_algebraMap, τ.commutes] }
  change i (Normal.algHomEquivAut K E L (τK.toAlgHom.comp iAlg) x) =
    τ (i x)
  simpa [iAlg, τK, AlgHom.restrictNormal', RingHom.algebraMap_toAlgebra] using
    ((τK.toAlgHom.comp iAlg).restrictNormal_commutes L x)

def localizationToDecompositionGroup
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    absoluteValueDecompositionGroup K w.1 := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let σ := localizationAlgEquivRestrict vK w τ
  refine ⟨σ, ?_⟩
  intro x
  have habs : w.1 (σ x) = w.1 x := by
    calc
      w.1 (σ x) = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (σ x)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 (σ x)).symm
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (τ (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) := by
        rw [localizationAlgEquivRestrict_toLocalization]
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) :=
        localizationAbsoluteValue_algEquiv vK hvK w τ _
      _ = w.1 x :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 x
  rw [habs]

include hvK

def decompositionGroupToLocalization
    (σ : absoluteValueDecompositionGroup K w.1) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
      AbsoluteValue.algebraicLocalization vK w.1 w.2 :=
  valuationPreservingLocalizationAlgEquiv vK w (σ : L ≃ₐ[K] L)
    (absoluteValueDecompositionGroup_preserves_absoluteValue vK hvK w σ)

omit [IsGalois K L] in
@[simp] theorem decompositionGroupToLocalization_toLocalization
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w σ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 ((σ : L ≃ₐ[K] L) x) :=
  valuationPreservingLocalizationAlgEquiv_toLocalization vK w
    (σ : L ≃ₐ[K] L)
    (absoluteValueDecompositionGroup_preserves_absoluteValue vK hvK w σ) x

omit hvK

include hvK

theorem localizationToDecompositionGroup_decompositionGroupToLocalization
    (σ : absoluteValueDecompositionGroup K w.1) :
    localizationToDecompositionGroup vK hvK w
        (decompositionGroupToLocalization vK hvK w σ) = σ := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  apply i.injective
  calc
    i ((localizationToDecompositionGroup vK hvK w
          (decompositionGroupToLocalization vK hvK w σ) :
        L ≃ₐ[K] L) x) =
        decompositionGroupToLocalization vK hvK w σ (i x) :=
      localizationAlgEquivRestrict_toLocalization vK w
        (decompositionGroupToLocalization vK hvK w σ) x
    _ = i ((σ : L ≃ₐ[K] L) x) :=
      decompositionGroupToLocalization_toLocalization vK hvK w σ x

theorem decompositionGroupToLocalization_localizationToDecompositionGroup
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w
        (localizationToDecompositionGroup vK hvK w τ) = τ := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let ρ := decompositionGroupToLocalization vK hvK w
    (localizationToDecompositionGroup vK hvK w τ)
  have hρ : ρ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rcases hz with ⟨x, rfl⟩
    change ρ (i x) = τ (i x)
    rw [decompositionGroupToLocalization_toLocalization]
    change i (localizationAlgEquivRestrict vK w τ x) = τ (i x)
    exact localizationAlgEquivRestrict_toLocalization vK w τ x
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hρ x

omit hvK

include hvK

omit [IsGalois K L] in

theorem decompositionGroupToLocalization_mul
    (σ τ : absoluteValueDecompositionGroup K w.1) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w (σ * τ) =
      decompositionGroupToLocalization vK hvK w σ *
        decompositionGroupToLocalization vK hvK w τ := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let ρL := decompositionGroupToLocalization vK hvK w (σ * τ)
  let ρR := decompositionGroupToLocalization vK hvK w σ *
    decompositionGroupToLocalization vK hvK w τ
  have hρ : ρL.toAlgHom = ρR.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rcases hz with ⟨x, rfl⟩
    change ρL (i x) = ρR (i x)
    calc
      ρL (i x) = i (((σ * τ : absoluteValueDecompositionGroup K w.1) :
          L ≃ₐ[K] L) x) :=
        decompositionGroupToLocalization_toLocalization vK hvK w (σ * τ) x
      _ = i ((σ : L ≃ₐ[K] L) ((τ : L ≃ₐ[K] L) x)) := rfl
      _ = decompositionGroupToLocalization vK hvK w σ
          (i ((τ : L ≃ₐ[K] L) x)) :=
        (decompositionGroupToLocalization_toLocalization
          vK hvK w σ ((τ : L ≃ₐ[K] L) x)).symm
      _ = decompositionGroupToLocalization vK hvK w σ
          (decompositionGroupToLocalization vK hvK w τ (i x)) := by
        exact congrArg (decompositionGroupToLocalization vK hvK w σ)
          (decompositionGroupToLocalization_toLocalization
            vK hvK w τ x).symm
      _ = ρR (i x) := rfl
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hρ x

omit hvK

include hvK

def decompositionGroupEquivAlgebraicLocalizationAut :
    absoluteValueDecompositionGroup K w.1 ≃*
      (letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
       letI : SMul K w.1.Completion := hK.toSMul
       letI := AbsoluteValue.completionAlgebra vK w.1 w.2
       AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
         AbsoluteValue.algebraicLocalization vK w.1 w.2) where
  toFun := decompositionGroupToLocalization vK hvK w
  invFun := localizationToDecompositionGroup vK hvK w
  left_inv := localizationToDecompositionGroup_decompositionGroupToLocalization
    vK hvK w
  right_inv :=
    decompositionGroupToLocalization_localizationToDecompositionGroup vK hvK w
  map_mul' := decompositionGroupToLocalization_mul vK hvK w

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_apply
    (σ : absoluteValueDecompositionGroup K w.1) :
    decompositionGroupEquivAlgebraicLocalizationAut vK hvK w σ =
      decompositionGroupToLocalization vK hvK w σ :=
  rfl

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_symm_apply
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).symm τ =
      localizationToDecompositionGroup vK hvK w τ :=
  rfl

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_toLocalization
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupEquivAlgebraicLocalizationAut vK hvK w σ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 ((σ : L ≃ₐ[K] L) x) :=
  decompositionGroupToLocalization_toLocalization vK hvK w σ x

omit hvK

end DecompositionEquiv

end HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.LocalizationDensity
section
noncomputable section

universe u v

namespace HilbertRamification
open RamificationTheory.HilbertRamification.ValuationSubring

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section AbsoluteValuePrincipalUnits

variable {F : Type*} [Field F]

theorem algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one
    (a : AbsoluteValue F ℝ) (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : F) :
    x ∈ (absoluteValueValuationSubring a ha).nonunits ↔
      a x < 1 := by
  let A := absoluteValueValuationSubring a ha
  change x ∈ A.nonunits ↔ a x < 1
  rw [A.mem_nonunits_iff_exists_mem_maximalIdeal]
  constructor
  · rintro ⟨hxA, hx⟩
    exact
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        a ha ⟨x, hxA⟩).mp hx
  · intro hx
    have hxA : x ∈ A :=
      (mem_absoluteValueValuationSubring_iff
        a ha x).mpr hx.le
    refine ⟨hxA, ?_⟩
    exact
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        a ha ⟨x, hxA⟩).mpr hx

theorem algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one
    (a : AbsoluteValue F ℝ) (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : Fˣ) :
    x ∈ (absoluteValueValuationSubring a ha).principalUnitGroup ↔
      a ((x : F) - 1) < 1 := by
  let A := absoluteValueValuationSubring a ha
  change A.valuation ((x : F) - 1) < 1 ↔ a ((x : F) - 1) < 1
  rw [← A.mem_nonunits_iff,
    algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one a ha]

end AbsoluteValuePrincipalUnits

namespace ValuationSubring

theorem mem_inertiaGroup_iff_sub_mem_nonunits
    {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E]
    (A : ValuationSubring E) (sigma : decompositionGroup F A) :
    sigma ∈ inertiaGroup F A ↔
      ∀ x : A,
        ((sigma : E ≃ₐ[F] E) (x : E) - (x : E)) ∈ A.nonunits := by
  change residueAction F A sigma = 1 ↔ _
  constructor
  · intro hsigma x
    have happ := congrArg
      (fun e : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A ↦
        e (IsLocalRing.residue A x)) hsigma
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x at happ
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
      at happ
    exact A.coe_mem_nonunits_iff.mpr happ
  · intro hsigma
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    exact A.coe_mem_nonunits_iff.mp (hsigma x)

end ValuationSubring

section Localization

variable (vK : AbsoluteValue K ℝ)
variable (w : AbsoluteValueExtension vK L)

local instance completionBaseAlgebra : Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance completionBaseSMul : SMul K w.1.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.1).toSMul

local instance completionAlgebra : Algebra vK.Completion w.1.Completion :=
  AbsoluteValue.completionAlgebra vK w.1 w.2

abbrev localization : IntermediateField vK.Completion w.1.Completion :=
  AbsoluteValue.algebraicLocalization vK w.1 w.2

abbrev toLocalization : L →+* localization vK w :=
  AbsoluteValue.toAlgebraicLocalization vK w.1 w.2

abbrev localizationAbsoluteValue :
    AbsoluteValue (localization vK w) ℝ :=
  AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2

theorem algebraicLocalizationDensity_localization_exists_close
    (z : localization vK w) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ x : L,
      localizationAbsoluteValue vK w (z - toLocalization vK w x) < epsilon := by
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion w.1).exists_dist_lt
      (z : w.1.Completion) hepsilon
  refine ⟨x, ?_⟩
  change ‖(z : w.1.Completion) -
      AbsoluteValue.toCompletion w.1 x‖ < epsilon
  simpa only [dist_eq_norm] using hx

theorem algebraicLocalizationDensity_localization_nonarchimedean
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue (localizationAbsoluteValue vK w) := by
  rcases hw with ⟨C, hC⟩
  refine ⟨C, fun n ↦ ?_⟩
  have hrestrict :=
    AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 (n : L)
  simpa using hrestrict.trans_le (hC n)

abbrev extensionValuationSubring
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1) :
    ValuationSubring L :=
  absoluteValueValuationSubring w.1 hw

abbrev localizationValuationSubring
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1) :
    ValuationSubring (localization vK w) :=
  absoluteValueValuationSubring
    (localizationAbsoluteValue vK w)
    (algebraicLocalizationDensity_localization_nonarchimedean vK w hw)

theorem algebraicLocalizationDensity_localizationValuationSubring_comap
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1) :
    (localizationValuationSubring vK w hw).comap (toLocalization vK w) =
      extensionValuationSubring vK w hw := by
  ext x
  rw [ValuationSubring.mem_comap]
  rw [mem_absoluteValueValuationSubring_iff,
    mem_absoluteValueValuationSubring_iff,
    AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization]

theorem algebraicLocalizationDensity_localizationAbsoluteValue_algEquiv
    [Algebra.IsAlgebraic K L]
    (hvK : vK.IsNontrivial)
    (tau : localization vK w ≃ₐ[vK.Completion] localization vK w)
    (z : localization vK w) :
    localizationAbsoluteValue vK w (tau z) =
      localizationAbsoluteValue vK w z := by
  let aK := AbsoluteValue.completionAbsoluteValue vK
  let aE := localizationAbsoluteValue vK w
  let : Algebra.IsAlgebraic vK.Completion (localization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  let R := AbsoluteValue.uniqueAlgebraicExtension
    (K := vK.Completion) (L := localization vK w)
    aK
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)
  have haE : aE = R.extension := by
    apply R.unique
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2
  have htau :
      aE.comp (f := tau.toRingEquiv.toRingHom) tau.injective = R.extension := by
    apply R.unique
    intro x
    change aE (tau (algebraMap vK.Completion (localization vK w) x)) = aK x
    rw [tau.commutes]
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 x
  calc
    aE (tau z) =
        (aE.comp (f := tau.toRingEquiv.toRingHom) tau.injective) z := rfl
    _ = R.extension z := DFunLike.congr_fun htau z
    _ = aE z := (DFunLike.congr_fun haE z).symm

theorem algebraicLocalizationDensity_localization_exists_residueRepresentative
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (z : localizationValuationSubring vK w hw) :
    ∃ x : extensionValuationSubring vK w hw,
      localizationAbsoluteValue vK w
          ((z : localization vK w) -
            toLocalization vK w (x : L)) < 1 := by
  obtain ⟨x, hx⟩ :=
    algebraicLocalizationDensity_localization_exists_close vK w
      (z : localization vK w) (show (0 : ℝ) < 1 by norm_num)
  let aE := localizationAbsoluteValue vK w
  let hE := algebraicLocalizationDensity_localization_nonarchimedean vK w hw
  have hstrong : LubinTate.Valuations.StrongTriangle aE :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aE hE
  have hz : aE (z : localization vK w) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      aE hE (z : localization vK w)).mp z.property
  have hxLocal : aE (toLocalization vK w x) ≤ 1 := by
    calc
      aE (toLocalization vK w x) =
          aE ((z : localization vK w) +
            -((z : localization vK w) - toLocalization vK w x)) := by
        congr 1
        ring
      _ ≤ max (aE (z : localization vK w))
          (aE (-((z : localization vK w) - toLocalization vK w x))) :=
        hstrong _ _
      _ = max (aE (z : localization vK w))
          (aE ((z : localization vK w) - toLocalization vK w x)) := by
        rw [AbsoluteValue.map_neg]
      _ ≤ 1 := max_le hz hx.le
  have hxGlobal : w.1 x ≤ 1 := by
    rw [← AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 x]
    exact hxLocal
  let xA : extensionValuationSubring vK w hw :=
    ⟨x,
      (mem_absoluteValueValuationSubring_iff
        w.1 hw x).mpr hxGlobal⟩
  exact ⟨xA, hx⟩

theorem algebraicLocalizationDensity_localization_mem_inertia_of_commutes
    [Algebra.IsAlgebraic K L]
    (hvK : vK.IsNontrivial)
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (tau : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
      (localizationValuationSubring vK w hw))
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
      (extensionValuationSubring vK w hw))
    (hcomm : ∀ x : L,
      ((tau : localization vK w ≃ₐ[vK.Completion] localization vK w)
          (toLocalization vK w x)) =
        toLocalization vK w
          ((sigma : L ≃ₐ[K] L) x))
    (hsigma : sigma ∈ RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
      (extensionValuationSubring vK w hw)) :
    tau ∈ RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
      (localizationValuationSubring vK w hw) := by
  rw [ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits]
  intro z
  rw [algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one]
  obtain ⟨x, hx⟩ :=
    algebraicLocalizationDensity_localization_exists_residueRepresentative vK w hw z
  let aE := localizationAbsoluteValue vK w
  let hE := algebraicLocalizationDensity_localization_nonarchimedean vK w hw
  let tauE : localization vK w ≃ₐ[vK.Completion] localization vK w := tau
  let sigmaL : L ≃ₐ[K] L := sigma
  let e : localization vK w :=
    (z : localization vK w) - toLocalization vK w (x : L)
  have hstrong : LubinTate.Valuations.StrongTriangle aE :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aE hE
  have htau (y : localization vK w) : aE (tauE y) = aE y :=
    algebraicLocalizationDensity_localizationAbsoluteValue_algEquiv vK w hvK tauE y
  have herror : aE (tauE e - e) < 1 := by
    calc
      aE (tauE e - e) = aE (tauE e + -e) := by rw [sub_eq_add_neg]
      _ ≤ max (aE (tauE e)) (aE (-e)) := hstrong _ _
      _ = aE e := by rw [htau e, AbsoluteValue.map_neg, max_self]
      _ < 1 := hx
  have hglobalNonunit :
      (sigmaL (x : L) - (x : L)) ∈
        (extensionValuationSubring vK w hw).nonunits :=
    (ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits
      (extensionValuationSubring vK w hw) sigma).mp hsigma x
  have hglobal : w.1 (sigmaL (x : L) - (x : L)) < 1 :=
    (algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one w.1 hw _).mp hglobalNonunit
  have hmain :
      aE (tauE (toLocalization vK w (x : L)) -
        toLocalization vK w (x : L)) < 1 := by
    calc
      aE (tauE (toLocalization vK w (x : L)) -
          toLocalization vK w (x : L)) =
          aE (toLocalization vK w (sigmaL (x : L)) -
            toLocalization vK w (x : L)) := by rw [hcomm]
      _ = aE (toLocalization vK w
          (sigmaL (x : L) - (x : L))) := by
        congr 1
        exact (map_sub (toLocalization vK w) (sigmaL (x : L)) (x : L)).symm
      _ = w.1 (sigmaL (x : L) - (x : L)) :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _
      _ < 1 := hglobal
  have hdecomp :
      tauE (z : localization vK w) - (z : localization vK w) =
        (tauE e - e) +
          (tauE (toLocalization vK w (x : L)) -
            toLocalization vK w (x : L)) := by
    dsimp [e]
    rw [map_sub]
    ring
  rw [hdecomp]
  exact (hstrong _ _).trans_lt (max_lt herror hmain)

theorem algebraicLocalizationDensity_localization_exists_principalUnitRepresentative_abs
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (z : (localization vK w)ˣ) :
    ∃ x : Lˣ,
      localizationAbsoluteValue vK w
          (toLocalization vK w (x : L)) =
        localizationAbsoluteValue vK w (z : localization vK w) ∧
      localizationAbsoluteValue vK w
          ((z : localization vK w) /
            toLocalization vK w (x : L) - 1) < 1 := by
  let aE := localizationAbsoluteValue vK w
  let hE := algebraicLocalizationDensity_localization_nonarchimedean vK w hw
  have hstrong : LubinTate.Valuations.StrongTriangle aE :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aE hE
  have hz0 : (z : localization vK w) ≠ 0 := Units.ne_zero z
  have hzpos : 0 < aE (z : localization vK w) := aE.pos hz0
  obtain ⟨y, hyClose⟩ :=
    algebraicLocalizationDensity_localization_exists_close vK w
      (z : localization vK w) hzpos
  change aE ((z : localization vK w) - toLocalization vK w y) <
    aE (z : localization vK w) at hyClose
  have hy0 : y ≠ 0 := by
    intro hy
    subst y
    rw [map_zero, sub_zero] at hyClose
    exact (lt_irrefl _ hyClose)
  have hyValue : aE (toLocalization vK w y) =
      aE (z : localization vK w) := by
    have hne : aE (z : localization vK w) ≠
        aE (-((z : localization vK w) - toLocalization vK w y)) := by
      rw [AbsoluteValue.map_neg]
      exact ne_of_gt hyClose
    have hsum := LubinTate.Valuations.strong_triangle_eq_max_of_ne hstrong hne
    calc
      aE (toLocalization vK w y) =
          aE ((z : localization vK w) +
            -((z : localization vK w) - toLocalization vK w y)) := by
        congr 1
        ring
      _ = max (aE (z : localization vK w))
          (aE (-((z : localization vK w) - toLocalization vK w y))) := hsum
      _ = max (aE (z : localization vK w))
          (aE ((z : localization vK w) - toLocalization vK w y)) := by
        rw [AbsoluteValue.map_neg]
      _ = aE (z : localization vK w) := max_eq_left hyClose.le
  let x : Lˣ := Units.mk0 y hy0
  refine ⟨x, hyValue, ?_⟩
  change aE ((z : localization vK w) / toLocalization vK w y - 1) < 1
  rw [div_sub_one ((map_ne_zero (toLocalization vK w)).mpr hy0),
    map_div₀, hyValue]
  exact (div_lt_one hzpos).mpr hyClose

theorem algebraicLocalizationDensity_localization_exists_principalUnitRepresentative
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (z : (localization vK w)ˣ) :
    ∃ x : Lˣ,
      z / Units.map (toLocalization vK w) x ∈
        (localizationValuationSubring vK w hw).principalUnitGroup := by
  obtain ⟨x, _, hx⟩ :=
    algebraicLocalizationDensity_localization_exists_principalUnitRepresentative_abs
      vK w hw z
  refine ⟨x, ?_⟩
  rw [algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one]
  simpa using hx

theorem algebraicLocalizationDensity_localization_principalUnit_map
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (x : Lˣ)
    (hx : x ∈ (extensionValuationSubring vK w hw).principalUnitGroup) :
    Units.map (toLocalization vK w) x ∈
      (localizationValuationSubring vK w hw).principalUnitGroup := by
  have hxAbs : w.1 ((x : L) - 1) < 1 :=
    (algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one w.1 hw x).mp hx
  rw [algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one]
  calc
    localizationAbsoluteValue vK w
        (((Units.map (toLocalization vK w) x :
          (localization vK w)ˣ) : localization vK w) - 1) =
      localizationAbsoluteValue vK w
        (toLocalization vK w ((x : L) - 1)) := by
          congr 1
          simp
    _ = w.1 ((x : L) - 1) :=
      AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _
    _ < 1 := hxAbs

theorem algebraicLocalizationDensity_localization_mem_ramification_of_commutes
    [Algebra.IsAlgebraic K L]
    (hvK : vK.IsNontrivial)
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)
    (tau : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
      (localizationValuationSubring vK w hw))
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
      (extensionValuationSubring vK w hw))
    (hcomm : ∀ x : L,
      (((tau : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
          (localizationValuationSubring vK w hw)) :
            localization vK w ≃ₐ[vK.Completion] localization vK w)
          (toLocalization vK w x)) =
        toLocalization vK w
          ((((sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
            (extensionValuationSubring vK w hw)) : L ≃ₐ[K] L) x)))
    (hsigma : sigma ∈ RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K
      (extensionValuationSubring vK w hw)) :
    tau ∈ RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup vK.Completion
      (localizationValuationSubring vK w hw) := by
  rw [RamificationTheory.HilbertRamification.ValuationSubring.mem_ramificationGroup_iff]
  intro z
  let AE := localizationValuationSubring vK w hw
  let AL := extensionValuationSubring vK w hw
  let j := toLocalization vK w
  let tauD : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion AE := tau
  let sigmaD : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K AL := sigma
  let tauE : localization vK w ≃ₐ[vK.Completion] localization vK w := tauD
  let sigmaL : L ≃ₐ[K] L := sigmaD
  obtain ⟨x, hu⟩ :=
    algebraicLocalizationDensity_localization_exists_principalUnitRepresentative vK w hw z
  let xE : (localization vK w)ˣ := Units.map j x
  let u : (localization vK w)ˣ := z / xE
  have hu' : u ∈ AE.principalUnitGroup := hu
  have htauU : Units.mapEquiv tauE.toMulEquiv u ∈
      AE.principalUnitGroup := by
    have huAbs : localizationAbsoluteValue vK w
        ((u : localization vK w) - 1) < 1 :=
      (algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one
        (localizationAbsoluteValue vK w)
        (algebraicLocalizationDensity_localization_nonarchimedean vK w hw) u).mp hu'
    rw [algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one]
    calc
      localizationAbsoluteValue vK w
          (((Units.mapEquiv tauE.toMulEquiv u :
            (localization vK w)ˣ) : localization vK w) - 1) =
        localizationAbsoluteValue vK w
          (tauE ((u : localization vK w) - 1)) := by
            congr 1
            simp
      _ = localizationAbsoluteValue vK w
          ((u : localization vK w) - 1) :=
        algebraicLocalizationDensity_localizationAbsoluteValue_algEquiv vK w hvK tauE _
      _ < 1 := huAbs
  have hquotU :
      RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD u ∈
        AE.principalUnitGroup := by
    change Units.mapEquiv tauE.toMulEquiv u / u ∈ AE.principalUnitGroup
    exact AE.principalUnitGroup.div_mem htauU hu'
  have hxGlobal :
      RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K AL sigmaD x ∈
        AL.principalUnitGroup :=
    (RamificationTheory.HilbertRamification.ValuationSubring.mem_ramificationGroup_iff K AL sigma).mp hsigma x
  have hxMapped : Units.map j
      (RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K AL sigmaD x) ∈
        AE.principalUnitGroup :=
    algebraicLocalizationDensity_localization_principalUnit_map vK w hw _ hxGlobal
  have hquotX :
      RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD xE ∈
        AE.principalUnitGroup := by
    have heq :
        RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD xE =
          Units.map j
            (RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K AL sigmaD x) := by
      ext
      simp [RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient, xE,
        tauD, sigmaD, j, hcomm]
    rw [heq]
    exact hxMapped
  have hzFactor : u * xE = z := by
    exact div_mul_cancel z xE
  rw [← hzFactor]
  have hquotMul :
      RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD (u * xE) =
        RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD u *
          RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion AE tauD xE := by
    ext
    simp [RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient, div_eq_mul_inv]
    ac_rfl
  rw [hquotMul]
  exact AE.principalUnitGroup.mul_mem hquotU hquotX

end Localization

end HilbertRamification

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldExtension
section
noncomputable section

universe u v

namespace AlgebraicNumberTheory
namespace Valuations

def absoluteValueRestrictIntermediateField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) : AbsoluteValue E ℝ :=
  w.comp (f := algebraMap E L) (algebraMap E L).injective

@[simp] theorem absoluteValueRestrictIntermediateField_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) (x : E) :
    absoluteValueRestrictIntermediateField w E x = w (x : L) :=
  rfl

theorem absoluteValueRestrictIntermediateField_isNontrivial
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) (E : IntermediateField K L) :
    (absoluteValueRestrictIntermediateField w.1 E).IsNontrivial := by
  rcases hvK with ⟨a, ha, hva⟩
  refine ⟨algebraMap K E a, ?_, ?_⟩
  · intro hzero
    apply ha
    apply (algebraMap K E).injective
    simpa using hzero
  change w.1 (algebraMap E L (algebraMap K E a)) ≠ 1
  rw [← IsScalarTower.algebraMap_apply K E L, w.2 a]
  exact hva

def absoluteValueExtensionOverRestriction
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) :
    AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w E) L :=
  ⟨w, fun _ => rfl⟩

theorem decompositionField_unique_extension_over_decompositionField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (w' : AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w.1
        (HilbertRamification.absoluteValueDecompositionField K w.1)) L) :
    w' = absoluteValueExtensionOverRestriction w.1
      (HilbertRamification.absoluteValueDecompositionField K w.1) := by
  let Z := HilbertRamification.absoluteValueDecompositionField K w.1
  let wZ := absoluteValueRestrictIntermediateField w.1 Z
  let wLZ : AbsoluteValueExtension wZ L :=
    absoluteValueExtensionOverRestriction w.1 Z
  have hwZ : wZ.IsNontrivial :=
    absoluteValueRestrictIntermediateField_isNontrivial vK hvK w Z
  rcases absoluteValueConjugacy wZ hwZ wLZ w' with ⟨σ, hσ⟩
  let σK : L ≃ₐ[K] L :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := Z) σ
  have hfix : σK ∈ Z.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let z : Z := ⟨x, hx⟩
    simpa [σK, z,
      RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars]
      using σ.commutes z
  have hD : σK ∈ HilbertRamification.absoluteValueDecompositionGroup K w.1 := by
    rw [← HilbertRamification.absoluteValueDecompositionField_fixingSubgroup_eq K w.1]
    exact hfix
  have hstab :
      absoluteValueExtensionConjugate vK w σK = w :=
    (HilbertRamification.mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w σK).mp hD
  apply Subtype.ext
  have hw' := congrArg Subtype.val hσ
  calc
    w'.1 = (absoluteValueExtensionConjugate wZ wLZ σ).1 := hw'
    _ = (absoluteValueExtensionConjugate vK w σK).1 := rfl
    _ = w.1 := congrArg Subtype.val hstab

end Valuations
end AlgebraicNumberTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.Induced
section
open scoped TensorProduct

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

universe u v

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [IsGalois K L]

noncomputable abbrev decompositionGroupLocalUnitsAction
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion vK w)ˣ :=
  MulDistribMulAction.compHom
    (LocalizedCompletion vK w)ˣ
    (decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w).toMonoidHom

omit [FiniteDimensional K L] in
@[simp]
theorem decompositionGroup_smul_localUnit_coe
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : absoluteValueDecompositionGroup K w.1)
    (x : (LocalizedCompletion vK w)ˣ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    ((σ • x : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w) =
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w σ (x : LocalizedCompletion vK w) :=
  rfl

abbrev LocalPlaceBlock
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :=
  @InducedModule
    (G := L ≃ₐ[K] L)
    (B := (LocalizedCompletion vK w)ˣ)
    inferInstance
    (absoluteValueDecompositionGroup K w.1)
    inferInstance
    (decompositionGroupLocalUnitsAction vK hvK w)

noncomputable def localPlaceBlockEquivProduct
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    LocalPlaceBlock vK hvK w ≃*
      (Fin (absoluteValueDecompositionGroup K w.1).index →
        (LocalizedCompletion vK w)ˣ) :=
  by
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    exact inducedCoordinatesOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.1) σ hgen

noncomputable def localPlaceBlockHerbrandH0Equiv
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    HerbrandH0 (L ≃ₐ[K] L)
        (LocalPlaceBlock vK hvK w) ≃*
      HerbrandH0 (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion vK w)ˣ :=
  by
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    exact inducedHerbrandH0EquivOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.1) σ hgen

noncomputable def localPlaceBlockHerbrandHMinusOneEquiv
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    HerbrandHMinusOne (L ≃ₐ[K] L)
        (LocalPlaceBlock vK hvK w) σ ≃*
      HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1) σ hgen) :=
  by
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    exact inducedHerbrandHMinusOneEquivOfFiniteCyclic
      (absoluteValueDecompositionGroup K w.1) σ hgen

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteGaloisRealization
section
namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology KummerTheory

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

def finiteGaloisFieldRangeOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) :
    IntermediateField K (SeparableClosure K) :=
  AlgHom.fieldRange i

def finiteGaloisFieldRangeEquivOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) :
    L ≃ₐ[K] finiteGaloisFieldRangeOfEmbedding K L i :=
  AlgEquiv.ofInjectiveField i

noncomputable instance finiteGaloisFieldRangeOfEmbedding_isGalois
    (i : L →ₐ[K] SeparableClosure K) :
    IsGalois K (finiteGaloisFieldRangeOfEmbedding K L i) :=
  IsGalois.of_algEquiv (finiteGaloisFieldRangeEquivOfEmbedding K L i)

noncomputable instance finiteGaloisFieldRangeOfEmbedding_finiteDimensional
    (i : L →ₐ[K] SeparableClosure K) :
    FiniteDimensional K (finiteGaloisFieldRangeOfEmbedding K L i) :=
  (finiteGaloisFieldRangeEquivOfEmbedding K L i).toLinearEquiv.finiteDimensional

def finiteGaloisClosedFixingSubgroupOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) :
    ClosedSubgroup (Gal(SeparableClosure K / K)) :=
  closedFixingSubgroup K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)

noncomputable instance finiteGaloisExtensionSubgroupOfEmbedding_normal
    (i : L →ₐ[K] SeparableClosure K) :
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i))).Normal := by
  change
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (closedFixingSubgroup K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i))
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i))).Normal
  infer_instance

def finiteGaloisUnitsEquivAbstractFixedOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) :
    Additive Lˣ ≃+
      ambientFixedAddSubgroup
        (galoisAmbientUnitsRep K (SeparableClosure K))
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) :=
  embeddedFieldUnitsEquivGaloisFixed K (SeparableClosure K) L i

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem finiteGaloisUnitsEquivAbstractFixedOfEmbedding_coe
    (i : L →ₐ[K] SeparableClosure K) (x : Lˣ) :
    (finiteGaloisUnitsEquivAbstractFixedOfEmbedding K L i
      (Additive.ofMul x)).1 =
      Additive.ofMul (Units.map i.toRingHom.toMonoidHom x) :=
  rfl

def finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) :
    ((closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K)))
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))) ≃*
      Gal(L / K) :=
  (baseFixingExtensionQuotientEquivGaloisGroup K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)).trans
      (AlgEquiv.autCongr
        (finiteGaloisFieldRangeEquivOfEmbedding K L i)).symm

theorem finiteGaloisExtensionSubgroupOfEmbedding_index_eq_finrank
    (i : L →ₐ[K] SeparableClosure K) :
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))).index =
      Module.finrank K L := by
  let : Finite
      ((closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K)))
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))) :=
    Finite.of_equiv (Gal(L / K))
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).symm.toEquiv
  calc
    _ = Nat.card
        ((closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
          extensionSubgroup
            (closedFixingSubgroup K (SeparableClosure K)
              (⊥ : IntermediateField K (SeparableClosure K)))
            (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
            (fixingSubgroupLeBase K (SeparableClosure K)
              (finiteGaloisFieldRangeOfEmbedding K L i))) :=
      Subgroup.index_eq_card _
    _ = Nat.card (Gal(L / K)) :=
      Nat.card_congr
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).toEquiv
    _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L

def finiteGaloisFieldRange : IntermediateField K (SeparableClosure K) :=
  finiteGaloisFieldRangeOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

def finiteGaloisFieldRangeEquiv :
    L ≃ₐ[K] finiteGaloisFieldRange K L :=
  finiteGaloisFieldRangeEquivOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

instance finiteGaloisFieldRange_isGalois :
    IsGalois K (finiteGaloisFieldRange K L) :=
  finiteGaloisFieldRangeOfEmbedding_isGalois K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

instance finiteGaloisFieldRange_finiteDimensional :
    FiniteDimensional K (finiteGaloisFieldRange K L) :=
  finiteGaloisFieldRangeOfEmbedding_finiteDimensional K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

def finiteGaloisClosedFixingSubgroup :
    ClosedSubgroup (Gal(SeparableClosure K / K)) :=
  finiteGaloisClosedFixingSubgroupOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

instance finiteGaloisExtensionSubgroup_normal :
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (finiteGaloisClosedFixingSubgroup K L)
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRange K L))).Normal := by
  change
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (closedFixingSubgroup K (SeparableClosure K)
        (finiteGaloisFieldRange K L))
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRange K L))).Normal
  infer_instance

def finiteGaloisUnitsEquivAbstractFixed :
    Additive Lˣ ≃+
      ambientFixedAddSubgroup
        (galoisAmbientUnitsRep K (SeparableClosure K))
        (finiteGaloisClosedFixingSubgroup K L) :=
  finiteGaloisUnitsEquivAbstractFixedOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

omit [FiniteDimensional K L] in

@[simp]
theorem finiteGaloisUnitsEquivAbstractFixed_coe (x : Lˣ) :
    (finiteGaloisUnitsEquivAbstractFixed K L (Additive.ofMul x)).1 =
      Additive.ofMul
        (Units.map
          (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L).toRingHom.toMonoidHom
            x) :=
  rfl

def finiteGaloisAbstractQuotientEquivGaloisGroup :
    ((closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K)))
        (finiteGaloisClosedFixingSubgroup K L)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRange K L))) ≃*
      Gal(L / K) :=
  finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

theorem finiteGaloisExtensionSubgroup_index_eq_finrank :
    (extensionSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K)))
      (finiteGaloisClosedFixingSubgroup K L)
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRange K L))).index =
      Module.finrank K L :=
  finiteGaloisExtensionSubgroupOfEmbedding_index_eq_finrank K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.Valuation.Topology.CompatibleInverseLimit
section
namespace LubinTate

def compatibleRingFamilies
    {ι : Type*} [Preorder ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (transition : ∀ {i j : ι}, i ≤ j → R j →+* R i) :
    Subring (∀ i, R i) := by
  refine
    { carrier :=
        {x | ∀ {i j : ι} (hij : i ≤ j), transition hij (x j) = x i}
      zero_mem' := ?proofZeromem, one_mem' := ?proofOnemem, add_mem' := ?proofAddmem, mul_mem' := ?proofMulmem, neg_mem' := ?proofNegmem }
  case proofZeromem =>
    intro i j hij
    exact map_zero (transition hij)
  case proofOnemem =>
    intro i j hij
    exact map_one (transition hij)
  case proofAddmem =>
    refine fun hx hy => ?_
    intro i j hij
    simpa using congrArg₂ (· + ·) (hx hij) (hy hij)
  case proofMulmem =>
    refine fun hx hy => ?_
    intro i j hij
    simpa using congrArg₂ (· * ·) (hx hij) (hy hij)
  case proofNegmem =>
    refine fun hx => ?_
    intro i j hij
    simpa using congrArg Neg.neg (hx hij)

def compatibleGroupFamilies
    {ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    Subgroup (∀ i, G i) where
  carrier :=
    {x | ∀ {i j : ι} (hij : i ≤ j), transition hij (x j) = x i}
  one_mem' := by
    intro i j hij
    exact map_one (transition hij)
  mul_mem' hx hy := by
    intro i j hij
    simpa using congrArg₂ (· * ·) (hx hij) (hy hij)
  inv_mem' hx := by
    intro i j hij
    simpa using congrArg Inv.inv (hx hij)

instance compatibleGroupFamiliesGroup
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    Group (compatibleGroupFamilies G transition) := by
  unfold compatibleGroupFamilies
  infer_instance

instance compatibleGroupFamiliesCommGroup
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, CommGroup (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    CommGroup (compatibleGroupFamilies G transition) :=
  { (compatibleGroupFamiliesGroup G transition) with
    mul_comm := fun x y => by
      apply Subtype.ext
      funext i
      exact mul_comm (x.1 i) (y.1 i) }

def compatibleGroupFamiliesEval
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) (i : ι) :
    compatibleGroupFamilies G transition →* G i :=
  (Pi.evalMonoidHom G i).comp (compatibleGroupFamilies G transition).subtype

@[simp]
theorem compatibleGroupFamiliesEval_apply
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (i : ι) (x : compatibleGroupFamilies G transition) :
    compatibleGroupFamiliesEval G transition i x = x.1 i :=
  rfl

theorem compatibleGroupFamilies_transition
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (x : compatibleGroupFamilies G transition) {i j : ι} (hij : i ≤ j) :
    transition hij (compatibleGroupFamiliesEval G transition j x) =
      compatibleGroupFamiliesEval G transition i x :=
  x.2 hij

theorem compatibleGroupFamilies_ext
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    {x y : compatibleGroupFamilies G transition}
    (h : ∀ i, compatibleGroupFamiliesEval G transition i x =
      compatibleGroupFamiliesEval G transition i y) : x = y := by
  apply Subtype.ext
  funext i
  exact h i

def compatibleGroupFamiliesMulEquiv
    {ι : Type*} [Preorder ι]
    (G H : ι → Type*) [∀ i, Group (G i)] [∀ i, Group (H i)]
    (transitionG : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (transitionH : ∀ {i j : ι}, i ≤ j → H j →* H i)
    (e : ∀ i, G i ≃* H i)
    (hcomm : ∀ {i j : ι} (hij : i ≤ j) (x : G j),
      transitionH hij (e j x) = e i (transitionG hij x)) :
    compatibleGroupFamilies G transitionG ≃*
      compatibleGroupFamilies H transitionH where
  toFun x :=
    ⟨fun i => e i (x.1 i), by
      intro i j hij
      rw [hcomm hij, x.2 hij]⟩
  invFun y :=
    ⟨fun i => (e i).symm (y.1 i), by
      intro i j hij
      apply (e i).injective
      calc
        e i (transitionG hij ((e j).symm (y.1 j))) =
            transitionH hij (e j ((e j).symm (y.1 j))) :=
          (hcomm hij ((e j).symm (y.1 j))).symm
        _ = transitionH hij (y.1 j) := by rw [(e j).apply_symm_apply]
        _ = y.1 i := y.2 hij
        _ = e i ((e i).symm (y.1 i)) := by rw [(e i).apply_symm_apply]
      ⟩
  left_inv x := by
    ext i
    exact (e i).symm_apply_apply (x.1 i)
  right_inv y := by
    ext i
    exact (e i).apply_symm_apply (y.1 i)
  map_mul' x y := by
    ext i
    exact (e i).map_mul (x.1 i) (y.1 i)

end LubinTate
end


-- ValuedFieldTheory.Valuation.Topology.AdicCompletionInverseLimitRing
section
noncomputable section

namespace LubinTate
namespace Valuations

open ValuationTheory.DiscreteValuationField
open ValuationTheory.Valuations
open Filter Set Topology
open scoped Valued

def adicCompletionAlgEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃ₐ[R] AdicCompletion I R :=
  AdicCompletion.ofAlgEquiv I

theorem adicCompletionAlgEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (x : R) :
    adicCompletionAlgEquiv I x = AdicCompletion.of I R x := by
  exact AdicCompletion.ofAlgEquiv_apply (S := R) I x

theorem adicCompletion_eval_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (n : ℕ) (x : R) :
    AdicCompletion.evalₐ I n (adicCompletionAlgEquiv I x) =
      Ideal.Quotient.mk (I ^ n) x := by
  rw [adicCompletionAlgEquiv_apply]
  exact AdicCompletion.evalₐ_of (R := R) I n x

theorem adicCompletion_coordinates_surjective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (z : AdicCompletion I R) :
    ∃ x : R,
      adicCompletionAlgEquiv I x = z ∧
        ∀ n : ℕ,
          Ideal.Quotient.mk (I ^ n) x = AdicCompletion.evalₐ I n z := by
  refine ⟨(adicCompletionAlgEquiv I).symm z, ?_, ?_⟩
  · simp
  · intro n
    simp [adicCompletionAlgEquiv,
      AdicCompletion.mk_ofAlgEquiv_symm]

theorem adicCompletion_coordinates_injective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    {x y : R}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) :
    x = y := by
  have hsub : ∀ n : ℕ, x - y ∈ I ^ n := by
    intro n
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := I ^ n) (x := x) (y := y)).1 (h n)
  have hz : x - y = 0 := by
    apply IsHausdorff.haus (show IsHausdorff I R from inferInstance)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hsub n
  exact sub_eq_zero.mp hz

structure DiscreteAdicQuotient
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) where

  val : R ⧸ I ^ n

namespace DiscreteAdicQuotient

def equiv {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    DiscreteAdicQuotient I n ≃ R ⧸ I ^ n where
  toFun := val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    CommRing (DiscreteAdicQuotient I n) :=
  (equiv I n).commRing

instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    TopologicalSpace (DiscreteAdicQuotient I n) := ⊥

instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    DiscreteTopology (DiscreteAdicQuotient I n) :=
  ⟨rfl⟩

def of {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : R ⧸ I ^ n) : DiscreteAdicQuotient I n :=
  ⟨x⟩

@[simp]
theorem val_of {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : R ⧸ I ^ n) : (of I n x).val = x :=
  rfl

def homeomorph {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    @Homeomorph (DiscreteAdicQuotient I n) (R ⧸ I ^ n)
      (inferInstance : TopologicalSpace (DiscreteAdicQuotient I n))
      (⊥ : TopologicalSpace (R ⧸ I ^ n)) := by
  letI : TopologicalSpace (R ⧸ I ^ n) := ⊥
  letI : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  exact
    { toEquiv := equiv I n
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem homeomorph_apply {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : DiscreteAdicQuotient I n) : homeomorph I n x = x.val :=
  rfl

@[simp]
theorem equiv_symm_apply {R : Type*} [CommRing R]
    (I : Ideal R) (n : ℕ) (x : R ⧸ I ^ n) :
    (equiv I n).symm x = of I n x :=
  rfl

end DiscreteAdicQuotient

def adicQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
    (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn)

def adicQuotientInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  unfold adicQuotientInverseLimit
  exact Equiv.refl _

instance adicQuotientInverseLimit.instCommRing
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommRing (adicQuotientInverseLimit I) :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).commRing

def adicQuotientInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃+*
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).ringEquiv

def adicQuotientInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ n)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (x n) = x m) :
    adicQuotientInverseLimit I :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).symm
    ⟨x, compatible⟩

def adicQuotientInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicQuotientInverseLimit I →+* R ⧸ I ^ n where
  toFun x := (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem adicQuotientInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ n)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (x n) = x m)
    (n : ℕ) :
    adicQuotientInverseLimit_eval I n
        (adicQuotientInverseLimit_mk I x compatible) = x n := by
  rfl

theorem adicQuotientInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicQuotientInverseLimit I}
    (h : ∀ n : ℕ, adicQuotientInverseLimit_eval I n x =
      adicQuotientInverseLimit_eval I n y) :
    x = y := by
  apply (adicQuotientInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

theorem adicQuotientInverseLimit_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (x : adicQuotientInverseLimit I) :
    Ideal.Quotient.factorPow I hmn
        (adicQuotientInverseLimit_eval I n x) =
      adicQuotientInverseLimit_eval I m x :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).2 hmn

noncomputable instance adicQuotientInverseLimit.instTopologicalSpace
    {R : Type*} [CommRing R] (I : Ideal R) :
    TopologicalSpace (adicQuotientInverseLimit I) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  exact (adicQuotientInverseLimitCompatibleFamiliesEquiv I).topologicalSpace

noncomputable def adicQuotientInverseLimitRepresentationHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) :
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
    adicQuotientInverseLimit I ≃ₜ
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  exact (adicQuotientInverseLimitCompatibleFamiliesEquiv I).homeomorph

def adicQuotientInverseLimit_discreteEval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicQuotientInverseLimit I → DiscreteAdicQuotient I n :=
  fun x => DiscreteAdicQuotient.of I n
    (adicQuotientInverseLimit_eval I n x)

theorem adicQuotientInverseLimit_discreteEval_continuous
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous (adicQuotientInverseLimit_discreteEval I n) := by
  let : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  let representation := adicQuotientInverseLimitRepresentationHomeomorph I
  have hraw : Continuous fun x : adicQuotientInverseLimit I =>
      (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n :=
    (continuous_apply n).comp
      (continuous_subtype_val.comp representation.continuous)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I n).symm.continuous.comp hraw
  change Continuous (fun x : adicQuotientInverseLimit I =>
    DiscreteAdicQuotient.of I n
      ((adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n))
  exact hmodel

theorem quotientEquivAlgOfEq_apply_symm
    {R : Type*} [CommRing R] {I J : Ideal R}
    (h₁ h₂ : I = J) (y : R ⧸ J) :
    (Ideal.quotientEquivAlgOfEq R h₁)
      ((Ideal.quotientEquivAlgOfEq R h₂).symm y) = y := by
  refine Quotient.inductionOn' y ?_
  intro r
  rw [Ideal.quotientEquivAlgOfEq_symm]
  change (Ideal.quotientEquivAlgOfEq R h₁)
      ((Ideal.quotientEquivAlgOfEq R h₂.symm) (Ideal.Quotient.mk J r)) =
    Ideal.Quotient.mk J r
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [Ideal.quotientEquivAlgOfEq_mk]

theorem transitionMap_quotientEquivAlgOfEq
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (hm : (I ^ m • ⊤ : Ideal R) = I ^ m)
    (hn : (I ^ n • ⊤ : Ideal R) = I ^ n)
    (y : R ⧸ I ^ n) :
    (Ideal.quotientEquivAlgOfEq R hm)
      (AdicCompletion.transitionMap I R hmn
        ((Ideal.quotientEquivAlgOfEq R hn).symm y)) =
      Ideal.Quotient.factorPow I hmn y := by
  refine Quotient.inductionOn' y ?_
  intro r
  rw [Ideal.quotientEquivAlgOfEq_symm]
  change (Ideal.quotientEquivAlgOfEq R hm)
      (AdicCompletion.transitionMap I R hmn
        ((Ideal.quotientEquivAlgOfEq R hn.symm)
          (Ideal.Quotient.mk (I ^ n) r))) =
    Ideal.Quotient.factorPow I hmn (Ideal.Quotient.mk (I ^ n) r)
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [AdicCompletion.transitionMap_ideal_mk]
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

theorem adicCompletion_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n z) =
      AdicCompletion.evalₐ I m z := by
  rcases AdicCompletion.mk_surjective I R z with ⟨seq, rfl⟩
  simpa [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow] using
    (AdicCompletion.Ideal.mk_eq_mk I hmn seq)

def adicCompletion_toQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) :
    AdicCompletion I R → adicQuotientInverseLimit I :=
  fun z =>
    adicQuotientInverseLimit_mk I
      (fun n => AdicCompletion.evalₐ I n z)
      (fun hmn => adicCompletion_eval_factorPow I hmn z)

def adicQuotientInverseLimit_toCompletion
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I → AdicCompletion I R :=
  fun x =>
    ⟨fun n =>
      let h : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext r; simp
      (Ideal.quotientEquivAlgOfEq R h).symm
        (adicQuotientInverseLimit_eval I n x),
    by
      intro m n hmn
      let hm : (I ^ m • ⊤ : Ideal R) = I ^ m := by ext r; simp
      let hn : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext r; simp
      apply (Ideal.quotientEquivAlgOfEq R hm).injective
      rw [transitionMap_quotientEquivAlgOfEq I hmn hm hn]
      rw [quotientEquivAlgOfEq_apply_symm]
      exact adicQuotientInverseLimit_eval_factorPow I hmn x⟩

theorem adicQuotientInverseLimit_toCompletion_eval
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) (n : ℕ) :
    AdicCompletion.evalₐ I n
        (adicQuotientInverseLimit_toCompletion I x) =
      adicQuotientInverseLimit_eval I n x := by
  change (Ideal.quotientEquivAlgOfEq R (by ext r; simp))
      ((adicQuotientInverseLimit_toCompletion I x).val n) =
    adicQuotientInverseLimit_eval I n x
  dsimp [adicQuotientInverseLimit_toCompletion]
  rw [quotientEquivAlgOfEq_apply_symm]

theorem adicQuotientInverseLimit_left_inverse
    {R : Type*} [CommRing R] (I : Ideal R) (z : AdicCompletion I R) :
    adicQuotientInverseLimit_toCompletion I
        (adicCompletion_toQuotientInverseLimit I z) = z := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicQuotientInverseLimit_toCompletion_eval]
  rfl

theorem adicQuotientInverseLimit_right_inverse
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) :
    adicCompletion_toQuotientInverseLimit I
        (adicQuotientInverseLimit_toCompletion I x) = x := by
  apply adicQuotientInverseLimit_ext I; intro n
  change AdicCompletion.evalₐ I n
      (adicQuotientInverseLimit_toCompletion I x) =
    adicQuotientInverseLimit_eval I n x
  rw [adicQuotientInverseLimit_toCompletion_eval]

def adicCompletion_equiv_quotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) :
    AdicCompletion I R ≃+* adicQuotientInverseLimit I where
  toFun := adicCompletion_toQuotientInverseLimit I
  invFun := adicQuotientInverseLimit_toCompletion I
  left_inv := adicQuotientInverseLimit_left_inverse I
  right_inv := adicQuotientInverseLimit_right_inverse I
  map_mul' x y := by
    apply adicQuotientInverseLimit_ext I; intro n
    change AdicCompletion.evalₐ I n (x * y) =
      AdicCompletion.evalₐ I n x * AdicCompletion.evalₐ I n y
    simp
  map_add' x y := by
    apply adicQuotientInverseLimit_ext I; intro n
    change AdicCompletion.evalₐ I n (x + y) =
      AdicCompletion.evalₐ I n x + AdicCompletion.evalₐ I n y
    simp

def adicQuotientInverseLimit_canonicalMap
    {R : Type*} [CommRing R] (I : Ideal R) :
    R →+* adicQuotientInverseLimit I where
  toFun x := adicQuotientInverseLimit_mk I
    (fun n => Ideal.Quotient.mk (I ^ n) x)
    (fun _ => rfl)
  map_one' := by apply adicQuotientInverseLimit_ext I; intro n; rfl
  map_mul' x y := by apply adicQuotientInverseLimit_ext I; intro n; rfl
  map_zero' := by apply adicQuotientInverseLimit_ext I; intro n; rfl
  map_add' x y := by apply adicQuotientInverseLimit_ext I; intro n; rfl

def adicQuotientInverseLimitEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃+* adicQuotientInverseLimit I :=
  (adicCompletionAlgEquiv I).toRingEquiv.trans
    (adicCompletion_equiv_quotientInverseLimit I)

theorem adicQuotientInverseLimitEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (x : R) (n : ℕ) :
    adicQuotientInverseLimit_eval I n
        (adicQuotientInverseLimitEquiv I x) =
      Ideal.Quotient.mk (I ^ n) x := by
  change AdicCompletion.evalₐ I n
      (adicCompletionAlgEquiv I x) =
    Ideal.Quotient.mk (I ^ n) x
  rw [adicCompletion_eval_apply]

private theorem quotient_mk_continuous_adic_raw
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    @Continuous R (R ⧸ I ^ n) I.adicTopology
      (⊥ : TopologicalSpace (R ⧸ I ^ n))
      (Ideal.Quotient.mk (I ^ n)) := by
  let : TopologicalSpace R := I.adicTopology
  let : TopologicalSpace (R ⧸ I ^ n) := ⊥
  let : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto (Ideal.Quotient.mk (I ^ n)) (𝓝 x)
    (𝓝 (Ideal.Quotient.mk (I ^ n) x))
  rw [@nhds_discrete (R ⧸ I ^ n) _ _]
  rw [Filter.tendsto_def]
  intro s hs
  rw [mem_pure] at hs
  exact (Ideal.hasBasis_nhds_adic I x).mem_iff.mpr ⟨n, trivial, by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hq : Ideal.Quotient.mk (I ^ n) (x + z) =
        Ideal.Quotient.mk (I ^ n) x := by
      apply Ideal.Quotient.eq.mpr
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hz
    simpa [hq] using hs⟩

theorem quotient_mk_continuous_adic
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous fun x :
        WithTopology R I.adicTopology =>
      DiscreteAdicQuotient.of I n
        (Ideal.Quotient.mk (I ^ n) x.ofTopology) := by
  let : TopologicalSpace R := I.adicTopology
  let : TopologicalSpace (R ⧸ I ^ n) := ⊥
  let : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  have hraw := quotient_mk_continuous_adic_raw I n
  have hunderlying :
      Continuous fun x :
          WithTopology R I.adicTopology =>
        Ideal.Quotient.mk (I ^ n) x.ofTopology :=
    hraw.comp (WithTopology.continuous_ofTopology I.adicTopology)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I n).symm.continuous.comp hunderlying
  convert hmodel using 1
  rfl

noncomputable def adicQuotientCompatibleFamiliesHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    letI : TopologicalSpace R := I.adicTopology
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
    R ≃ₜ compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
      (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (R ⧸ I ^ n) := fun _ => ⟨rfl⟩
  let e := (adicQuotientInverseLimitEquiv I).trans
    (adicQuotientInverseLimitRepresentation I)
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact Continuous.subtype_mk
      (continuous_pi fun n => by
        convert quotient_mk_continuous_adic_raw I n using 1
        funext x
        exact adicCompletion_eval_apply I n x)
      (fun x => by
        intro m n hmn
        exact adicCompletion_eval_factorPow I hmn
          ((adicCompletionAlgEquiv I) x))
  · rw [continuous_iff_continuousAt]
    intro q
    rw [ContinuousAt]
    rw [Filter.tendsto_def]
    intro s hs
    rcases (Ideal.hasBasis_nhds_adic I (e.symm q)).mem_iff.mp hs with
      ⟨n, _hn, hns⟩
    let cylinder : Set
        (compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
          (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn)) :=
      {q' | q'.1 n = q.1 n}
    have hcont_coord :
        Continuous fun q' :
            compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
              (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) =>
          q'.1 n := by
      exact (continuous_apply n).comp continuous_subtype_val
    have hcyl_open : IsOpen cylinder := by
      exact (isOpen_discrete ({q.1 n} : Set (R ⧸ I ^ n))).preimage hcont_coord
    have hqmem : q ∈ cylinder := rfl
    exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
      intro q' hq'
      apply hns
      have hred' : Ideal.Quotient.mk (I ^ n) (e.symm q') = q'.1 n := by
        calc
          Ideal.Quotient.mk (I ^ n) (e.symm q') = (e (e.symm q')).1 n :=
            (adicQuotientInverseLimitEquiv_apply I (e.symm q') n).symm
          _ = q'.1 n := by
            simp [e.apply_symm_apply q']
      have hred : Ideal.Quotient.mk (I ^ n) (e.symm q) = q.1 n := by
        calc
          Ideal.Quotient.mk (I ^ n) (e.symm q) = (e (e.symm q)).1 n :=
            (adicQuotientInverseLimitEquiv_apply I (e.symm q) n).symm
          _ = q.1 n := by
            simp [e.apply_symm_apply q]
      have hmk : Ideal.Quotient.mk (I ^ n) (e.symm q') =
          Ideal.Quotient.mk (I ^ n) (e.symm q) := by
        rw [hred', hred, hq']
      have hmem : e.symm q' - e.symm q ∈ I ^ n := by
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (I := I ^ n) (x := e.symm q') (y := e.symm q)).1 hmk
      refine ⟨e.symm q' - e.symm q, hmem, ?_⟩
      ring)

noncomputable def adicQuotientInverseLimitHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    WithTopology R I.adicTopology ≃ₜ
      adicQuotientInverseLimit I := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  let source := WithTopology.homeomorph
    (α := R) (topology := I.adicTopology)
  let algebraic := adicQuotientCompatibleFamiliesHomeomorph I
  let target := adicQuotientInverseLimitRepresentationHomeomorph I
  exact source.trans (algebraic.trans target.symm)

def adicPositiveQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
    (fun {_ _} hmn =>
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn))

def adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I ≃
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  unfold adicPositiveQuotientInverseLimit
  exact Equiv.refl _

instance adicPositiveQuotientInverseLimit.instCommRing
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommRing (adicPositiveQuotientInverseLimit I) :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).commRing

def adicPositiveQuotientInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I ≃+*
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).ringEquiv

def adicPositiveQuotientInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn) (x n) = x m) :
    adicPositiveQuotientInverseLimit I :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).symm
    ⟨x, compatible⟩

def adicPositiveQuotientInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicPositiveQuotientInverseLimit I →+* R ⧸ I ^ (n + 1) where
  toFun x :=
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem adicPositiveQuotientInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn) (x n) = x m)
    (n : ℕ) :
    adicPositiveQuotientInverseLimit_eval I n
        (adicPositiveQuotientInverseLimit_mk I x compatible) = x n := by
  rfl

theorem adicPositiveQuotientInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicPositiveQuotientInverseLimit I}
    (h : ∀ n : ℕ, adicPositiveQuotientInverseLimit_eval I n x =
      adicPositiveQuotientInverseLimit_eval I n y) :
    x = y := by
  apply (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

theorem adicPositiveQuotientInverseLimit_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (x : adicPositiveQuotientInverseLimit I) :
    Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)
        (adicPositiveQuotientInverseLimit_eval I n x) =
      adicPositiveQuotientInverseLimit_eval I m x :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).2 hmn

noncomputable instance adicPositiveQuotientInverseLimit.instTopologicalSpace
    {R : Type*} [CommRing R] (I : Ideal R) :
    TopologicalSpace (adicPositiveQuotientInverseLimit I) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  exact
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).topologicalSpace

noncomputable def
    adicPositiveQuotientInverseLimitRepresentationHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) :
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
    adicPositiveQuotientInverseLimit I ≃ₜ
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  exact
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).homeomorph

def adicPositiveQuotientInverseLimit_discreteEval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicPositiveQuotientInverseLimit I → DiscreteAdicQuotient I (n + 1) :=
  fun x => DiscreteAdicQuotient.of I (n + 1)
    (adicPositiveQuotientInverseLimit_eval I n x)

theorem adicPositiveQuotientInverseLimit_discreteEval_continuous
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous (adicPositiveQuotientInverseLimit_discreteEval I n) := by
  let : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  let representation :=
    adicPositiveQuotientInverseLimitRepresentationHomeomorph I
  have hraw : Continuous fun x : adicPositiveQuotientInverseLimit I =>
      (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n :=
    (continuous_apply n).comp
      (continuous_subtype_val.comp representation.continuous)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I (n + 1)).symm.continuous.comp hraw
  change Continuous (fun x : adicPositiveQuotientInverseLimit I =>
    DiscreteAdicQuotient.of I (n + 1)
      ((adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n))
  exact hmodel

def adicQuotientInverseLimit_toPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I →
      adicPositiveQuotientInverseLimit I :=
  fun x =>
    adicPositiveQuotientInverseLimit_mk I
      (fun n => adicQuotientInverseLimit_eval I (n + 1) x)
      (fun hmn =>
        adicQuotientInverseLimit_eval_factorPow I
          (Nat.succ_le_succ hmn) x)

def adicPositiveQuotientInverseLimit_toAll
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I →
      adicQuotientInverseLimit I :=
  fun x =>
    adicQuotientInverseLimit_mk I (fun n => match n with
      | 0 => 0
      | k + 1 => adicPositiveQuotientInverseLimit_eval I k x)
    (by
      intro m n hmn
      cases m with
      | zero =>
          have : Subsingleton (R ⧸ I ^ 0) := by
            simpa only [pow_zero, Ideal.one_eq_top] using
              (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
          exact Subsingleton.elim _ _
      | succ m =>
          cases n with
          | zero => cases hmn
          | succ n =>
              exact adicPositiveQuotientInverseLimit_eval_factorPow I
                (Nat.succ_le_succ_iff.mp hmn) x)

theorem adicPositiveQuotientInverseLimit_toPositive_toAll
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicPositiveQuotientInverseLimit I) :
    adicQuotientInverseLimit_toPositive I
        (adicPositiveQuotientInverseLimit_toAll I x) = x := by
  apply adicPositiveQuotientInverseLimit_ext I; intro n
  rfl

theorem adicQuotientInverseLimit_toAll_toPositive
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) :
    adicPositiveQuotientInverseLimit_toAll I
        (adicQuotientInverseLimit_toPositive I x) = x := by
  apply adicQuotientInverseLimit_ext I; intro n
  cases n with
  | zero =>
      have : Subsingleton (R ⧸ I ^ 0) := by
        simpa only [pow_zero, Ideal.one_eq_top] using
          (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
      exact Subsingleton.elim _ _
  | succ n =>
      rfl

def adicQuotientInverseLimitEquivPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃+*
      adicPositiveQuotientInverseLimit I where
  toFun := adicQuotientInverseLimit_toPositive I
  invFun := adicPositiveQuotientInverseLimit_toAll I
  left_inv := adicQuotientInverseLimit_toAll_toPositive I
  right_inv := adicPositiveQuotientInverseLimit_toPositive_toAll I
  map_mul' x y := by
    apply adicPositiveQuotientInverseLimit_ext I; intro n
    rfl
  map_add' x y := by
    apply adicPositiveQuotientInverseLimit_ext I; intro n
    rfl

def adicPositiveQuotientInverseLimit_canonicalMap
    {R : Type*} [CommRing R] (I : Ideal R) :
    R →+* adicPositiveQuotientInverseLimit I where
  toFun x := adicPositiveQuotientInverseLimit_mk I
    (fun n => Ideal.Quotient.mk (I ^ (n + 1)) x)
    (fun _ => rfl)
  map_one' := by apply adicPositiveQuotientInverseLimit_ext I; intro n; rfl
  map_mul' x y := by apply adicPositiveQuotientInverseLimit_ext I; intro n; rfl
  map_zero' := by apply adicPositiveQuotientInverseLimit_ext I; intro n; rfl
  map_add' x y := by apply adicPositiveQuotientInverseLimit_ext I; intro n; rfl

def adicPositiveQuotientInverseLimitEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃+* adicPositiveQuotientInverseLimit I :=
  (adicQuotientInverseLimitEquiv I).trans
    (adicQuotientInverseLimitEquivPositive I)

theorem adicPositiveQuotientInverseLimitEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (x : R) (n : ℕ) :
    adicPositiveQuotientInverseLimit_eval I n
        (adicPositiveQuotientInverseLimitEquiv I x) =
      Ideal.Quotient.mk (I ^ (n + 1)) x :=
  adicQuotientInverseLimitEquiv_apply I x (n + 1)

noncomputable def adicPositiveQuotientCompatibleFamiliesHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    letI : TopologicalSpace R := I.adicTopology
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
    R ≃ₜ compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
      (fun {_ _} hmn =>
        Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (R ⧸ I ^ (n + 1)) := fun _ => ⟨rfl⟩
  let e := (adicPositiveQuotientInverseLimitEquiv I).trans
    (adicPositiveQuotientInverseLimitRepresentation I)
  let c := (adicPositiveQuotientInverseLimitRepresentation I).toRingHom.comp
    (adicPositiveQuotientInverseLimit_canonicalMap I)
  refine
    { toFun := fun x => c x
      invFun := fun q => e.symm q
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    have hc : c x = e x := by
      ext n
      exact (adicPositiveQuotientInverseLimitEquiv_apply I x n).symm
    change e.symm (c x) = x
    rw [hc]
    exact e.left_inv x
  · intro q
    ext n
    change Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = q.1 n
    calc
      Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = (e (e.symm q)).1 n :=
        (adicPositiveQuotientInverseLimitEquiv_apply I (e.symm q) n).symm
      _ = q.1 n := by simp [e.apply_symm_apply q]
  · change Continuous fun x : R => c x
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        simpa [c, adicPositiveQuotientInverseLimit_canonicalMap] using
          (quotient_mk_continuous_adic_raw I (n + 1)))
      (by
        intro x m n hmn
        rfl)
  · rw [continuous_iff_continuousAt]
    intro q
    rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    rcases (Ideal.hasBasis_nhds_adic I (e.symm q)).mem_iff.mp hs with
      ⟨n, _hn, hns⟩
    let cylinder : Set
        (compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
          (fun {_ _} hmn =>
            Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn))) :=
      {q' | q'.1 n = q.1 n}
    have hcont_coord :
        Continuous fun q' : compatibleRingFamilies
            (fun n : ℕ => R ⧸ I ^ (n + 1))
            (fun {_ _} hmn =>
              Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) =>
          q'.1 n := by
      exact (continuous_apply n).comp continuous_subtype_val
    have hcyl_open : IsOpen cylinder := by
      exact
        (isOpen_discrete ({q.1 n} : Set (R ⧸ I ^ (n + 1)))).preimage
          hcont_coord
    have hqmem : q ∈ cylinder := rfl
    exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
      intro q' hq'
      apply hns
      have hred' : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') = q'.1 n := by
        calc
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') = (e (e.symm q')).1 n :=
            (adicPositiveQuotientInverseLimitEquiv_apply
              I (e.symm q') n).symm
          _ = q'.1 n := by simp [e.apply_symm_apply q']
      have hred : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = q.1 n := by
        calc
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = (e (e.symm q)).1 n :=
            (adicPositiveQuotientInverseLimitEquiv_apply
              I (e.symm q) n).symm
          _ = q.1 n := by simp [e.apply_symm_apply q]
      have hmk : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') =
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) := by
        rw [hred', hred, hq']
      have hmem_succ : e.symm q' - e.symm q ∈ I ^ (n + 1) := by
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (I := I ^ (n + 1)) (x := e.symm q') (y := e.symm q)).1 hmk
      have hmem : e.symm q' - e.symm q ∈ I ^ n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) hmem_succ
      refine ⟨e.symm q' - e.symm q, hmem, ?_⟩
      ring)

noncomputable def adicPositiveQuotientInverseLimitHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    WithTopology R I.adicTopology ≃ₜ
      adicPositiveQuotientInverseLimit I := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  let source := WithTopology.homeomorph
    (α := R) (topology := I.adicTopology)
  let algebraic := adicPositiveQuotientCompatibleFamiliesHomeomorph I
  let target := adicPositiveQuotientInverseLimitRepresentationHomeomorph I
  exact source.trans (algebraic.trans target.symm)

end Valuations
end LubinTate
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalNorm
section
open scoped BigOperators TensorProduct

noncomputable section

namespace RelativeIdeleGroup

open AlgebraicNumberTheory.Valuations
open ValuationTheory.Completion

universe u v

theorem localNorm_eq_prod
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (z : vK.Completion ⊗[K] L) :
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    Algebra.norm vK.Completion z =
      ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK z w) := by
  classical
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Free vK.Completion w.1.Completion :=
    fun w ↦ Module.Free.of_divisionRing
      vK.Completion w.1.Completion
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  let e :=
    completionTensorDecomposition_left
      (K := K) (L := L) vK hvK
  calc
    Algebra.norm vK.Completion z =
        Algebra.norm vK.Completion (e z) :=
      (Algebra.norm_eq_of_algEquiv e z).symm
    _ = ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion (e z w) :=
      algebra_norm_pi_apply
        (R := vK.Completion)
        (fun w : AbsoluteValueExtension vK L ↦
          w.1.Completion) (e z)

theorem localNorm_units_eq_prod
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (z : (vK.Completion ⊗[K] L)ˣ) :
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    ((Units.map (Algebra.norm vK.Completion) z :
        vK.Completionˣ) : vK.Completion) =
      ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK (z : _) w) := by
  exact localNorm_eq_prod vK hvK (z : vK.Completion ⊗[K] L)

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.LubinTate.FormalModule.StandardSeries
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

noncomputable def standardLubinTatePowerSeries
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  PowerSeries.C π * PowerSeries.X +
    PowerSeries.X ^ Nat.card F.residueField

noncomputable def standardLubinTateSeries
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    LubinTateSeries F π where
  toPowerSeries := standardLubinTatePowerSeries F π
  constantCoeff_eq_zero := by
    have hq0 : Nat.card F.residueField ≠ 0 :=
      Nat.ne_of_gt (lt_trans Nat.zero_lt_one
        (Finite.one_lt_card (α := F.residueField)))
    simp [standardLubinTatePowerSeries, hq0]
  coeff_one_eq_uniformizer := by
    have hq : 1 ≠ Nat.card F.residueField :=
      (Finite.one_lt_card (α := F.residueField)).ne
    simp [standardLubinTatePowerSeries, PowerSeries.coeff_X_pow, hq]
  map_residue_eq_frobenius := by
    simp [standardLubinTatePowerSeries,
      SameUniformizer.residueMap_uniformizer_eq_zero hπ]

namespace LubinTateSeries

@[simp]
theorem standardLubinTateSeries_toPowerSeries
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (standardLubinTateSeries hπ).toPowerSeries =
      standardLubinTatePowerSeries F π :=
  rfl

end LubinTateSeries
end LubinTate

end
end

