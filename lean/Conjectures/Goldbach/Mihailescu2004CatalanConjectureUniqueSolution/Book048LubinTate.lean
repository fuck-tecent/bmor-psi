import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book043Ramification
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book044LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book045LocalField

-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteResidueValuationComparison
section
namespace LocalClassFieldTheory

open ValuationTheory RamificationTheory

noncomputable section

universe u v w

open DiscreteValuationField

theorem ValuationSubring.restrictIntermediateField_eq_of_finite_separable
    {K : Type u} {Omega : Type v} [Field K] [Field Omega] [Algebra K Omega]
    (base : CompleteDVF K)
    (A : ValuationSubring Omega) [base.valuation.HasExtension A.valuation]
    (E : IntermediateField K Omega) [FiniteDimensional K E]
    [Algebra.IsSeparable K E]
    (C : ValuationSubring E) [base.valuation.HasExtension C.valuation] :
    A.restrictIntermediateField E = C := by
  let B := A.restrictIntermediateField E
  let : base.valuation.HasExtension B.valuation :=
    RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
      base.valuation A E
  obtain ⟨target, hExt, _hIntegralClosure, _hFundamental⟩ :=
    DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := K) (L := E) base
  let : base.valuation.HasExtension target.valuation := hExt
  have hB : target.valuation.valuationSubring = B :=
    DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      base target B
  have hC : target.valuation.valuationSubring = C :=
    DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      base target C
  exact hB.symm.trans hC

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitDecomposition
section
noncomputable section

open Filter
open scoped Topology
open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF
namespace higherPrincipalUnitGroup

variable {K : Type u} [Field K]

theorem exists_roots_principalUnit_uniformizer_zpow_of_completeDVF
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    ∃ ζ : residueRootsOfUnityGroup F,
    ∃ p : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1,
    ∃ n : ℤ,
      x =
        valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          (Units.mk0 (π : K) hπ.ne_zero) ^ n := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F)
        hπ
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  simpa [V] using
    exists_roots_principalUnit_uniformizer_zpow_of_zeroSubgroup_eq_unitGroup
      (F := F) V hzero hπV x

theorem roots_principalUnit_uniformizer_zpow_eq_iff_of_completeDVF
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (ζ η : residueRootsOfUnityGroup F)
    (p q : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) (m n : ℤ) :
    valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (p : F.valuationSubringˣ) *
        (Units.mk0 (π : K) hπ.ne_zero) ^ m =
      valuationSubringUnitFieldUnitHom F
          (η : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (q : F.valuationSubringˣ) *
        (Units.mk0 (π : K) hπ.ne_zero) ^ n ↔
      ζ = η ∧ p = q ∧ m = n := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F)
        hπ
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  simpa [V] using
    roots_principalUnit_uniformizer_zpow_eq_iff_of_zeroSubgroup_eq_unitGroup
      (F := F) V hzero hπV ζ η p q m n

noncomputable def fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    fieldUnitDecompositionFactors F ≃* Kˣ := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F)
        hπ
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  exact
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_zeroSubgroup_eq_unitGroup
      (F := F) V hzero hπV

@[simp]
theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (z : fieldUnitDecompositionFactors F) :
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ z =
      valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) *
        (Units.mk0 (π : K) hπ.ne_zero) ^ Multiplicative.toAdd z.2 := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F)
        hπ
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  have happ :=
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_apply
      F V
      (fun y =>
        mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
          (F := F) V hzero y)
      hπV z
  simp [fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF,
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_zeroSubgroup_eq_unitGroup]

@[simp]
theorem multiplicativeIntegerValuationOfUniformizer_fieldUnitsEquivRootsPrincipalUnitsUniformizer
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (z : fieldUnitDecompositionFactors F) :
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ).val
        (fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ z) =
      Multiplicative.toAdd z.2 := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          valuationSubringUnitFieldUnitHom F u = y := by
    intro y
    exact
      mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V
        (by
          simpa [V] using
            (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F) hπ)
        y
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  have hunit :
      valuationSubringUnitFieldUnitHom F
            (z.1.1 : F.valuationSubringˣ) *
          valuationSubringUnitFieldUnitHom F
            (z.1.2 : F.valuationSubringˣ) ∈
        V.zeroSubgroup :=
    (hzero _).2
      ⟨(z.1.1 : F.valuationSubringˣ) * (z.1.2 : F.valuationSubringˣ), by
        rw [map_mul]⟩
  rw [fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]
  exact V.valuation_uniformizer_normal_form hπV hunit (Multiplicative.toAdd z.2)

@[simp]
theorem uniformizerValueExponent_fieldUnitsEquivRootsPrincipalUnitsUniformizer
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (z : fieldUnitDecompositionFactors F) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ
        (fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ z) =
      Multiplicative.toAdd z.2 :=
  multiplicativeIntegerValuationOfUniformizer_fieldUnitsEquivRootsPrincipalUnitsUniformizer
    F hπ z

@[simp]
theorem uniformizerValueExponent_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    Multiplicative.toAdd
        ((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ).symm x).2 =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
  have h :=
    uniformizerValueExponent_fieldUnitsEquivRootsPrincipalUnitsUniformizer
      F hπ
      ((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ).symm x)
  simpa using h.symm

@[simp]
theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_snd
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    ((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ).symm x).2 =
      Multiplicative.ofAdd ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x) := by
  let E :=
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  have h :
      Multiplicative.toAdd ((E.symm x).2) =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
    simp [E]
  calc
    (E.symm x).2 = Multiplicative.ofAdd (Multiplicative.toAdd ((E.symm x).2)) := by
      simp
    _ = Multiplicative.ofAdd ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x) := by
      rw [h]

theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_factors_mul_uniformizer_zpow
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.1 : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.2 : F.valuationSubringˣ) *
        (Units.mk0 (π : K) hπ.ne_zero) ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x =
      x := by
  let E :=
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  have hexp :
      Multiplicative.toAdd ((E.symm x).2) =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
    simp [E]
  calc
    valuationSubringUnitFieldUnitHom F
          (((E.symm x).1.1 : F.valuationSubringˣ)) *
        valuationSubringUnitFieldUnitHom F
          (((E.symm x).1.2 : F.valuationSubringˣ)) *
        (Units.mk0 (π : K) hπ.ne_zero) ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x =
        valuationSubringUnitFieldUnitHom F
            (((E.symm x).1.1 : F.valuationSubringˣ)) *
          valuationSubringUnitFieldUnitHom F
            (((E.symm x).1.2 : F.valuationSubringˣ)) *
          (Units.mk0 (π : K) hπ.ne_zero) ^ Multiplicative.toAdd ((E.symm x).2) := by
          rw [hexp]
    _ = E (E.symm x) := by
          rw [fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]
    _ = x := E.apply_symm_apply x

theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_unitPart_eq_mul_uniformizer_zpow_neg
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.1 : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.2 : F.valuationSubringˣ) =
      x * (Units.mk0 (π : K) hπ.ne_zero) ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) := by
  let ϖ : Kˣ := Units.mk0 (π : K) hπ.ne_zero
  let u : Kˣ :=
    valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.1 : F.valuationSubringˣ) *
        valuationSubringUnitFieldUnitHom F
          (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
            F hπ).symm x).1.2 : F.valuationSubringˣ)
  have hux :
      u * ϖ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x = x := by
    simpa [u, ϖ] using
      fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_factors_mul_uniformizer_zpow
        F hπ x
  calc
    u = u * 1 := by simp
    _ = u * (ϖ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x *
        ϖ ^ (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x))) := by
          rw [← zpow_add, add_neg_cancel, zpow_zero]
    _ = x * ϖ ^ (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) := by
          rw [← mul_assoc, hux]

theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_unitPart_mem_unitGroup
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    x * (Units.mk0 (π : K) hπ.ne_zero) ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) ∈
      F.valuation.valuationSubring.unitGroup := by
  let V : MultiplicativeIntegerValuation Kˣ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ
  have hzero :
      V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F) hπ
  have hπV :
      V.IsUniformizer (Units.mk0 (π : K) hπ.ne_zero) := by
    simpa [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  have hmem :
      x * (Units.mk0 (π : K) hπ.ne_zero) ^
          (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) ∈
        V.zeroSubgroup := by
    rw [V.mem_zeroSubgroup_iff, V.val_mul, V.val_uniformizer_zpow hπV]
    simp [V]
  simpa [hzero] using hmem

noncomputable def fieldUnitUniformizerUnitPart
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) : F.valuationSubringˣ :=
  F.valuation.valuationSubring.unitGroupMulEquiv
    ⟨x * (Units.mk0 (π : K) hπ.ne_zero) ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)),
      fieldUnitsEquivRootsPrincipalUnitsUniformizer_unitPart_mem_unitGroup
        F hπ x⟩

@[simp]
theorem valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    valuationSubringUnitFieldUnitHom F
        (fieldUnitUniformizerUnitPart F hπ x) =
      x * (Units.mk0 (π : K) hπ.ne_zero) ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) := by
  apply Units.ext
  simp [valuationSubringUnitFieldUnitHom, fieldUnitUniformizerUnitPart]

theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_unitSubringUnit_eq
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ).symm x).1.1 : F.valuationSubringˣ) *
        (((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ).symm x).1.2 : F.valuationSubringˣ) =
      fieldUnitUniformizerUnitPart F hπ x := by
  apply valuationSubringUnitFieldUnitHom_injective
  rw [map_mul]
  rw [fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_unitPart_eq_mul_uniformizer_zpow_neg]
  rw [valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart]

theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_fst_eq_unitPart
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    ((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ).symm x).1 =
      (valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm
        (fieldUnitUniformizerUnitPart F hπ x) := by
  apply (valuationSubringUnitsEquivRootsTimesPrincipalUnits
    F).injective
  simpa [valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply]
    using
      fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_unitSubringUnit_eq
        F hπ x

theorem uniformizerValueExponent_eq_of_mrangeRestrict_eq
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {x y : Kˣ}
    (hxy :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (y : K) = (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (x : K)) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
  have hval : F.valuation (y : K) = F.valuation (x : K) :=
    congrArg Subtype.val hxy
  apply ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_inj F) hπ).1
  calc
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) y := by
      rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
    _ = (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x := by
      ext
      simpa [CompleteDVF.fieldUnitValueUnit] using hval
    _ = (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
      rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]

theorem eventually_uniformizerValueExponent_eq_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    ∀ᶠ y : Kˣ in 𝓝 x,
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have hxne : ((Valued.v : Valuation K Γ) (x : K) : Γ) ≠ 0 :=
    ((Valuation.ne_zero_iff
      (Valued.v : Valuation K Γ)).2 x.ne_zero)
  have hlocK :
      { y : K |
          (Valued.v : Valuation K Γ) y =
            (Valued.v : Valuation K Γ) (x : K) } ∈ 𝓝 (x : K) :=
    by
      have hxrestrictne :
          (Valued.v : Valuation K Γ).restrict (x : K) ≠ 0 :=
        ne_of_gt
          ((Valuation.restrict_pos_iff
            (Valued.v : Valuation K Γ) (x : K)).2
              (zero_lt_iff.mpr hxne))
      simpa only [Valuation.restrict_inj] using
        (Valued.isOpen_sphere K hxrestrictne).mem_nhds (by rfl)
  have hlocUnits :
      { y : Kˣ |
          (Valued.v : Valuation K Γ) (y : K) =
            (Valued.v : Valuation K Γ) (x : K) } ∈ 𝓝 x := by
    simpa [Set.preimage] using Units.continuous_val.continuousAt hlocK
  exact Filter.mem_of_superset hlocUnits fun y hy =>
    uniformizerValueExponent_eq_of_mrangeRestrict_eq
      F hπ (by
        apply Subtype.ext
        change F.valuation (y : K) = F.valuation (x : K)
        have hval := congrArg Subtype.val hy
        change F.valuation (y : K) = F.valuation (x : K) at hval
        exact hval)

theorem continuous_uniformizerValueExponent_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun x : Kˣ => (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x) := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_def]
  intro s hs
  have hxmem : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x ∈ s :=
    mem_of_mem_nhds hs
  exact
    Filter.mem_of_superset
      (eventually_uniformizerValueExponent_eq_mrangeRestrict
        F hπ x)
      (fun y hy => by
        change (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y ∈ s
        rw [hy]
        exact hxmem)

theorem continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_snd_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun x : Kˣ =>
      ((fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ).symm x).2) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have hval :
      Continuous (fun x : Kˣ => (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x) :=
    continuous_uniformizerValueExponent_mrangeRestrict
      F hπ
  have hofAdd :
      Continuous (fun n : ℤ => (Multiplicative.ofAdd n : Multiplicative ℤ)) :=
    continuous_of_discreteTopology
  exact (hofAdd.comp hval).congr fun x =>
    (fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_snd
      F hπ x).symm

theorem continuous_fieldUnitUniformizerUnitPart_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun x : Kˣ =>
      fieldUnitUniformizerUnitPart F hπ x) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let ϖ : Kˣ := Units.mk0 (π : K) hπ.ne_zero
  have hval :
      Continuous (fun x : Kˣ => (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x) :=
    continuous_uniformizerValueExponent_mrangeRestrict
      F hπ
  have hpow :
      Continuous (fun n : ℤ => ϖ ^ (-n)) :=
    continuous_of_discreteTopology
  have hfield :
      Continuous (fun x : Kˣ =>
        x * ϖ ^ (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x))) :=
    continuous_id.mul (hpow.comp hval)
  rw [Units.continuous_iff]
  constructor
  · have hfieldK :
        Continuous (fun x : Kˣ =>
          ((x * ϖ ^ (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) : Kˣ) : K)) :=
      Units.continuous_val.comp hfield
    have hcoerced :
        Continuous (fun x : Kˣ =>
          ((fieldUnitUniformizerUnitPart F hπ x :
              F.valuationSubring) : K)) := by
      convert hfieldK using 1
      funext x
      calc
        _ = ((valuationSubringUnitFieldUnitHom F
              (fieldUnitUniformizerUnitPart F hπ x) : Kˣ) : K) :=
          (coe_valuationSubringUnitFieldUnitHom_apply F
            (fieldUnitUniformizerUnitPart F hπ x)).symm
        _ = _ :=
          congrArg (fun y : Kˣ => (y : K))
            (valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
              F hπ x)
    exact Continuous.subtype_mk hcoerced fun x =>
      (fieldUnitUniformizerUnitPart F hπ x :
        F.valuationSubring).2
  · have hfieldInvK :
        Continuous (fun x : Kˣ =>
          (((x * ϖ ^ (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x)) : Kˣ)⁻¹ :
              Kˣ) : K)) :=
      Units.continuous_val.comp hfield.inv
    have hcoercedInv :
        Continuous (fun x : Kˣ =>
          ((((fieldUnitUniformizerUnitPart F hπ x)⁻¹ :
              F.valuationSubringˣ) : F.valuationSubring) : K)) := by
      convert hfieldInvK using 1
      funext x
      calc
        _ = ((valuationSubringUnitFieldUnitHom F
              ((fieldUnitUniformizerUnitPart F hπ x)⁻¹) : Kˣ) : K) :=
          (coe_valuationSubringUnitFieldUnitHom_apply F
            ((fieldUnitUniformizerUnitPart F hπ x)⁻¹)).symm
        _ = (((valuationSubringUnitFieldUnitHom F
              (fieldUnitUniformizerUnitPart F hπ x))⁻¹ : Kˣ) : K) := by
          rw [map_inv]
        _ = _ :=
          congrArg (fun y : Kˣ => ((y⁻¹ : Kˣ) : K))
            (valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
              F hπ x)
    exact Continuous.subtype_mk hcoercedInv fun x =>
      (((fieldUnitUniformizerUnitPart F hπ x)⁻¹ :
          F.valuationSubringˣ) : F.valuationSubring).2

theorem isOpen_higherPrincipalUnitGroup_one_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    IsOpen (((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 : Set F.valuationSubringˣ)) := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hu_lt :
      F.valuation (((u : F.valuationSubring) - 1 : F.valuationSubring) : K) < 1 := by
    have hu_mem :
        ((u : F.valuationSubring) - 1 : F.valuationSubring) ∈ F.maximalIdeal := by
      simpa [mem_iff] using hu
    simpa using
      (Valuation.mem_maximalIdeal_iff K F.valuation).1 hu_mem
  have htoK :
      Continuous (fun y : F.valuationSubringˣ =>
        ((y : F.valuationSubring) : K)) :=
    continuous_subtype_val.comp Units.continuous_val
  have hballK :
      { y : K |
          (Valued.v : Valuation K Γ)
            (y - ((u : F.valuationSubring) : K)) < (1 : Γ) } ∈
        𝓝 (((u : F.valuationSubring) : K)) := by
    rw [Valued.mem_nhds]
    refine ⟨1, ?_⟩
    intro y hy
    have hy' :
      (Valued.v : Valuation K Γ).restrict
          (y - ((u : F.valuationSubring) : K)) < 1 := by
      simpa only [Set.mem_ofPred_eq, Units.val_one] using hy
    have hval :
      (Valued.v : Valuation K Γ)
          (y - ((u : F.valuationSubring) : K)) < 1 :=
      (Valuation.restrict_lt_one_iff
        (Valued.v : Valuation K Γ)).1 hy'
    simpa only [Set.mem_ofPred_eq] using hval
  have hballUnits :
      { y : F.valuationSubringˣ |
          (Valued.v : Valuation K Γ)
            (((y : F.valuationSubring) : K) -
              ((u : F.valuationSubring) : K)) < (1 : Γ) } ∈
        𝓝 u := by
    simpa [Set.preimage] using htoK.continuousAt hballK
  exact Filter.mem_of_superset hballUnits fun y hy => by
    have hy_lt :
        F.valuation
            (((y : F.valuationSubring) : K) -
              ((u : F.valuationSubring) : K)) < 1 := by
      exact hy
    have hdecomp :
        (((y : F.valuationSubring) - 1 : F.valuationSubring) : K) =
          (((y : F.valuationSubring) : K) -
              ((u : F.valuationSubring) : K)) +
            (((u : F.valuationSubring) - 1 : F.valuationSubring) : K) := by
      change ((y : F.valuationSubring) : K) - 1 =
        (((y : F.valuationSubring) : K) - ((u : F.valuationSubring) : K)) +
          (((u : F.valuationSubring) : K) - 1)
      ring
    have hyu_lt :
        F.valuation (((y : F.valuationSubring) - 1 : F.valuationSubring) : K) < 1 := by
      rw [hdecomp]
      exact (F.valuation.map_add _ _).trans_lt (max_lt hy_lt hu_lt)
    have hy_mem :
        ((y : F.valuationSubring) - 1 : F.valuationSubring) ∈ F.maximalIdeal :=
      (Valuation.mem_maximalIdeal_iff K F.valuation).2 hyu_lt
    simpa [mem_iff] using hy_mem

theorem eventually_residueUnitHom_eq_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    (u : F.valuationSubringˣ) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    ∀ᶠ y : F.valuationSubringˣ in 𝓝 u,
      residueUnitHom F y =
        residueUnitHom F u := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  have htoK :
      Continuous (fun y : F.valuationSubringˣ =>
        ((y : F.valuationSubring) : K)) :=
    continuous_subtype_val.comp Units.continuous_val
  have hballK :
      { y : K |
          (Valued.v : Valuation K Γ)
            (y - ((u : F.valuationSubring) : K)) < (1 : Γ) } ∈
        𝓝 (((u : F.valuationSubring) : K)) := by
    rw [Valued.mem_nhds]
    refine ⟨1, ?_⟩
    intro y hy
    simpa using hy
  have hballUnits :
      { y : F.valuationSubringˣ |
          (Valued.v : Valuation K Γ)
            (((y : F.valuationSubring) : K) -
              ((u : F.valuationSubring) : K)) < (1 : Γ) } ∈
        𝓝 u := by
    simpa [Set.preimage] using htoK.continuousAt hballK
  exact Filter.mem_of_superset hballUnits fun y hy => by
    have hy_lt :
        F.valuation
            (((y : F.valuationSubring) : K) -
              ((u : F.valuationSubring) : K)) < 1 := by
      exact hy
    have hdiff_mem :
        ((y : F.valuationSubring) - (u : F.valuationSubring) :
          F.valuationSubring) ∈ F.maximalIdeal :=
      (Valuation.mem_maximalIdeal_iff K F.valuation).2 (by
        simpa using hy_lt)
    have hres :
        F.residueMap (y : F.valuationSubring) =
          F.residueMap (u : F.valuationSubring) :=
      (ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := F.valuationSubring) (y : F.valuationSubring)
        (u : F.valuationSubring)).2 hdiff_mem
    exact
      (residueUnitHom_eq_iff_residue_eq F y u).2 hres

theorem valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_eq_residue
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    (u : F.valuationSubringˣ) :
    ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm u).1 =
      (residueRootsOfUnityEquivResidueFieldUnits F).symm
        (residueUnitHom F u) := by
  let E :=
    valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let R :=
    residueRootsOfUnityEquivResidueFieldUnits F
  apply R.injective
  have hp :
      residueUnitHom F
          (((E.symm u).2 : F.valuationSubringˣ)) = 1 :=
    (residueUnitHom_eq_one_iff
      F ((E.symm u).2 : F.valuationSubringˣ)).2 (E.symm u).2.property
  have hprod :
      ((E.symm u).1 : F.valuationSubringˣ) *
          ((E.symm u).2 : F.valuationSubringˣ) =
        u := by
    change E (E.symm u) = u
    exact E.apply_symm_apply u
  have hres := congrArg (residueUnitHom F) hprod
  rw [R.apply_symm_apply]
  change
    residueUnitHom F
        (((E.symm u).1 : F.valuationSubringˣ)) =
      residueUnitHom F u
  simpa [
    valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply,
    map_mul, hp] using hres

theorem valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_eq
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    (u : F.valuationSubringˣ) :
    (((valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm u).2 : F.valuationSubringˣ) =
      (((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u).1 : F.valuationSubringˣ)⁻¹ * u := by
  let E :=
    valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  have hprod :
      ((E.symm u).1 : F.valuationSubringˣ) *
          ((E.symm u).2 : F.valuationSubringˣ) =
        u := by
    change E (E.symm u) = u
    exact E.apply_symm_apply u
  calc
    ((E.symm u).2 : F.valuationSubringˣ) =
        ((E.symm u).1 : F.valuationSubringˣ)⁻¹ *
          (((E.symm u).1 : F.valuationSubringˣ) *
            ((E.symm u).2 : F.valuationSubringˣ)) := by
      simp
    _ = ((E.symm u).1 : F.valuationSubringˣ)⁻¹ * u := by
      rw [hprod]

theorem eventually_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_eq_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    (u : F.valuationSubringˣ) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    ∀ᶠ y : F.valuationSubringˣ in 𝓝 u,
      ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm y).1 =
        ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
          F).symm u).1 := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  exact
    (eventually_residueUnitHom_eq_mrangeRestrict
      F u).mono fun y hy => by
      rw [
        valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_eq_residue
          F y,
        valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_eq_residue
          F u,
        hy]

theorem continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun u : F.valuationSubringˣ =>
      ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u).1) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  rw [continuous_iff_continuousAt]
  intro u
  rw [continuousAt_def]
  intro s hs
  have humem :
      ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u).1 ∈ s :=
    mem_of_mem_nhds hs
  exact
    Filter.mem_of_superset
      (eventually_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_eq_mrangeRestrict
        F u)
      (fun y hy => by
        change
          ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
            F).symm y).1 ∈ s
        rw [hy]
        exact humem)

theorem continuous_valuationSubringUnitFieldUnitHom_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun u : F.valuationSubringˣ =>
      valuationSubringUnitFieldUnitHom F u) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have hsub : Continuous (fun x : F.valuationSubring => (x : K)) :=
    continuous_subtype_val
  rw [Units.continuous_iff]
  constructor
  · convert hsub.comp Units.continuous_val using 1
    funext u
    exact
      (coe_valuationSubringUnitFieldUnitHom_apply F u).symm
  · convert hsub.comp Units.continuous_coe_inv using 1
    funext u
    change
      (((valuationSubringUnitFieldUnitHom F u)⁻¹ : Kˣ) : K) =
        (((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) : K)
    rw [← map_inv]
    exact coe_valuationSubringUnitFieldUnitHom_apply F (u⁻¹)

theorem continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_coe_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun u : F.valuationSubringˣ =>
      (((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u).2 : F.valuationSubringˣ)) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let E :=
    valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let rootToField : F.valuationSubringˣ → Kˣ := fun u =>
    valuationSubringUnitFieldUnitHom F
      (((E.symm u).1 : F.valuationSubringˣ))
  let unitToField : F.valuationSubringˣ → Kˣ := fun u =>
    valuationSubringUnitFieldUnitHom F u
  have hroot :
      Continuous (fun u : F.valuationSubringˣ => (E.symm u).1) :=
    continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_mrangeRestrict
      F
  have hrootUnit :
      Continuous (fun u : F.valuationSubringˣ =>
        (((E.symm u).1 : F.valuationSubringˣ))) :=
    continuous_subtype_val.comp hroot
  have hrootField : Continuous rootToField :=
    (continuous_valuationSubringUnitFieldUnitHom_mrangeRestrict
      F).comp hrootUnit
  have hunitField : Continuous unitToField :=
    continuous_valuationSubringUnitFieldUnitHom_mrangeRestrict
      F
  have hpartField :
      Continuous (fun u : F.valuationSubringˣ =>
        (rootToField u)⁻¹ * unitToField u) :=
    hrootField.inv.mul hunitField
  rw [Units.continuous_iff]
  constructor
  · have hpartK :
        Continuous (fun u : F.valuationSubringˣ =>
          (((rootToField u)⁻¹ * unitToField u : Kˣ) : K)) :=
      Units.continuous_val.comp hpartField
    have hcoerced :
        Continuous (fun u : F.valuationSubringˣ =>
          ((((E.symm u).2 : F.valuationSubringˣ) :
            F.valuationSubring) : K)) := by
      convert hpartK using 1
      ext u
      have hsnd :=
        valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_eq
          F u
      have hfield :=
        congrArg
          (fun a : F.valuationSubringˣ =>
            ((valuationSubringUnitFieldUnitHom F a : Kˣ) : K))
          hsnd
      simpa [rootToField, unitToField, map_mul] using hfield
    exact Continuous.subtype_mk hcoerced fun u =>
      (((E.symm u).2 : F.valuationSubringˣ) : F.valuationSubring).2
  · have hpartInvK :
        Continuous (fun u : F.valuationSubringˣ =>
          ((((rootToField u)⁻¹ * unitToField u : Kˣ)⁻¹ : Kˣ) : K)) :=
      Units.continuous_val.comp hpartField.inv
    have hcoercedInv :
        Continuous (fun u : F.valuationSubringˣ =>
          (((((E.symm u).2 : F.valuationSubringˣ)⁻¹ :
            F.valuationSubringˣ) : F.valuationSubring) : K)) := by
      convert hpartInvK using 1
      ext u
      have hsnd :=
        valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_eq
          F u
      have hsndInv :
          (((E.symm u).2 : F.valuationSubringˣ)⁻¹ : F.valuationSubringˣ) =
            ((((E.symm u).1 : F.valuationSubringˣ)⁻¹ * u)⁻¹ :
              F.valuationSubringˣ) := by
        rw [hsnd]
      have hfieldInv :=
        congrArg
          (fun a : F.valuationSubringˣ =>
            ((valuationSubringUnitFieldUnitHom F a : Kˣ) : K))
          hsndInv
      change
        (((valuationSubringUnitFieldUnitHom F
          (((E.symm u).2 : F.valuationSubringˣ)))⁻¹ : Kˣ) : K) =
          ((((rootToField u)⁻¹ * unitToField u : Kˣ)⁻¹ : Kˣ) : K)
      simpa [E, rootToField, unitToField, map_mul] using hfieldInv
    exact Continuous.subtype_mk hcoercedInv fun u =>
      ((((E.symm u).2 : F.valuationSubringˣ)⁻¹ :
        F.valuationSubringˣ) : F.valuationSubring).2

theorem continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun u : F.valuationSubringˣ =>
      ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u).2) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let E :=
    valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  exact
    Continuous.subtype_mk
      (continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_coe_mrangeRestrict
        F)
      (fun u => (E.symm u).2.property)

theorem continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun u : F.valuationSubringˣ =>
      (valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F).symm u) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have hfst :
      Continuous (fun u : F.valuationSubringˣ =>
        ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
          F).symm u).1) :=
    continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_fst_mrangeRestrict
      F
  have hsnd :
      Continuous (fun u : F.valuationSubringˣ =>
        ((valuationSubringUnitsEquivRootsTimesPrincipalUnits
          F).symm u).2) :=
    continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_snd_mrangeRestrict
      F
  exact hfst.prodMk hsnd

theorem continuous_rootsPrincipalUnitUniformizerMulHom_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun z : fieldUnitDecompositionFactors F =>
      rootsPrincipalUnitUniformizerMulHom F
        (Units.mk0 (π : K) hπ.ne_zero) z) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  dsimp [rootsPrincipalUnitUniformizerMulHom]
  have hζ :
      Continuous fun z : fieldUnitDecompositionFactors F =>
        valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) := by
    exact
      (continuous_valuationSubringUnitFieldUnitHom_mrangeRestrict
        F).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hp :
      Continuous fun z : fieldUnitDecompositionFactors F =>
        valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) := by
    exact
      (continuous_valuationSubringUnitFieldUnitHom_mrangeRestrict
        F).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hn :
      Continuous fun z : fieldUnitDecompositionFactors F =>
        (Units.mk0 (π : K) hπ.ne_zero : Kˣ) ^ Multiplicative.toAdd z.2 := by
    exact continuous_of_discreteTopology.comp continuous_snd
  exact (hζ.mul hp).mul hn

theorem continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun z : fieldUnitDecompositionFactors F =>
      fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ z) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  simpa only
      [fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply,
        rootsPrincipalUnitUniformizerMulHom_apply]
    using
      continuous_rootsPrincipalUnitUniformizerMulHom_mrangeRestrict
        F hπ

theorem continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    Continuous (fun x : Kˣ =>
      (fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ).symm x) := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let E :=
    fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  have hfstComp :
      Continuous (fun x : Kˣ =>
        (valuationSubringUnitsEquivRootsTimesPrincipalUnits
          F).symm
          (fieldUnitUniformizerUnitPart F hπ x)) :=
    (continuous_valuationSubringUnitsEquivRootsTimesPrincipalUnits_symm_mrangeRestrict
      F).comp
      (continuous_fieldUnitUniformizerUnitPart_mrangeRestrict
        F hπ)
  have hfst :
      Continuous (fun x : Kˣ => (E.symm x).1) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt]
    have hpoint (y : Kˣ) :
        (E.symm y).1 =
          (valuationSubringUnitsEquivRootsTimesPrincipalUnits F).symm
            (fieldUnitUniformizerUnitPart F hπ y) := by
      dsimp only [E]
      exact
        fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_fst_eq_unitPart
          F hπ y
    rw [hpoint x]
    exact Filter.Tendsto.congr'
      (Filter.Eventually.of_forall fun y => (hpoint y).symm)
      (hfstComp.tendsto x)
  have hsnd :
      Continuous (fun x : Kˣ => (E.symm x).2) := by
    simpa [E] using
      continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_snd_mrangeRestrict
        F hπ
  exact hfst.prodMk hsnd

noncomputable def fieldUnitsContinuousMulEquivRootsPrincipalUnitsUniformizer_of_completeDVF_mrangeRestrict
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    fieldUnitDecompositionFactors F ≃ₜ* Kˣ := by
  letI : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  exact
    { fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ with
      continuous_toFun :=
        continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_mrangeRestrict
          F hπ
      continuous_invFun :=
        continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_mrangeRestrict
          F hπ }

theorem exists_roots_principalUnit_uniformizer_zpow_of_withZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {ϖ : Kˣ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) (x : Kˣ) :
    let F : CompleteDVF K :=
      { ValueGroup := WithZero (Multiplicative ℤ)
        valuation := v
        instCompleteDiscrete := inferInstance }
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    ∃ ζ : residueRootsOfUnityGroup F,
    ∃ p : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1,
    ∃ n : ℤ,
      x =
        valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ n := by
  let F : CompleteDVF K :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := v
      instCompleteDiscrete := inferInstance }
  let V : MultiplicativeIntegerValuation Kˣ :=
    MultiplicativeIntegerValuation.ofWithZeroValuation v
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  have hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup := by
    simpa [F, V] using
      MultiplicativeIntegerValuation.ofWithZeroValuation_zeroSubgroup_eq_unitGroup
        (K := K) v
  have hϖV : V.IsUniformizer ϖ := by
    simpa [V] using
      MultiplicativeIntegerValuation.ofWithZeroValuation_isUniformizer_of_valuation_eq_exp_neg
        (K := K) v ϖ hϖ
  simpa [F, V] using
    exists_roots_principalUnit_uniformizer_zpow_of_zeroSubgroup_eq_unitGroup
      (F := F) V hzero hϖV x

theorem roots_principalUnit_uniformizer_zpow_eq_iff_of_withZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {ϖ : Kˣ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) :
    let F : CompleteDVF K :=
      { ValueGroup := WithZero (Multiplicative ℤ)
        valuation := v
        instCompleteDiscrete := inferInstance }
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    ∀ (ζ η : residueRootsOfUnityGroup F)
      (p q : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) (m n : ℤ),
        valuationSubringUnitFieldUnitHom F
              (ζ : F.valuationSubringˣ) *
            valuationSubringUnitFieldUnitHom F
              (p : F.valuationSubringˣ) *
            ϖ ^ m =
          valuationSubringUnitFieldUnitHom F
              (η : F.valuationSubringˣ) *
            valuationSubringUnitFieldUnitHom F
              (q : F.valuationSubringˣ) *
            ϖ ^ n ↔
          ζ = η ∧ p = q ∧ m = n := by
  let F : CompleteDVF K :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := v
      instCompleteDiscrete := inferInstance }
  let V : MultiplicativeIntegerValuation Kˣ :=
    MultiplicativeIntegerValuation.ofWithZeroValuation v
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  have hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          valuationSubringUnitFieldUnitHom F u = y := by
    intro y
    exact
      mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V
        (by
          simpa [F, V] using
            MultiplicativeIntegerValuation.ofWithZeroValuation_zeroSubgroup_eq_unitGroup
              (K := K) v)
        y
  have hϖV : V.IsUniformizer ϖ := by
    simpa [V] using
      MultiplicativeIntegerValuation.ofWithZeroValuation_isUniformizer_of_valuation_eq_exp_neg
        (K := K) v ϖ hϖ
  dsimp
  intro ζ η p q m n
  simpa [F, V] using
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.roots_principalUnit_uniformizer_zpow_eq_iff
      F V hzero hϖV ζ η p q m n

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteResidueFinrankTransfer
section
namespace LocalClassFieldTheory
open CyclicCohomology RamificationTheory ClassFormation

open LocalFieldTheory ValuationTheory

noncomputable section

open scoped ValuativeRel
open HilbertRamification.ValuationSubring

universe u v

noncomputable def valuationSubringEquivDecompositionFieldOfEqTop
    {F : Type u} {Omega : Type v} [Field F] [Field Omega] [Algebra F Omega]
    [IsGalois F Omega]
    (A : ValuationSubring Omega) (C : ValuationSubring F)
    (hC : A.comap (algebraMap F Omega) = C)
    (hA : decompositionGroup F A = ⊤) :
    C ≃+* decompositionFieldValuationSubring F A := by
  let Z := decompositionField F A
  have hZ : Z = ⊥ := by
    change IntermediateField.fixedField (decompositionGroup F A) = ⊥
    rw [hA]
    simpa using
      (InfiniteGalois.fixedField_fixingSubgroup
        (⊥ : IntermediateField F Omega))
  let eFZ : F ≃ₐ[F] Z :=
    (IntermediateField.botEquiv F Omega).symm.trans
      (IntermediateField.equivOfEq hZ.symm)
  have hto (x : C) : ((eFZ (x : F) : Z) : Omega) ∈ A := by
    have he : ((eFZ (x : F) : Z) : Omega) =
        algebraMap F Omega (x : F) := rfl
    rw [he]
    have hx : (x : F) ∈ A.comap (algebraMap F Omega) := by
      rw [hC]
      exact x.property
    exact hx
  let toFun : C → decompositionFieldValuationSubring F A :=
    fun x => ⟨eFZ (x : F), hto x⟩
  have hinv (z : decompositionFieldValuationSubring F A) :
      eFZ.symm (z : Z) ∈ C := by
    have hz : eFZ.symm (z : Z) ∈ A.comap (algebraMap F Omega) := by
      change algebraMap F Omega (eFZ.symm (z : Z)) ∈ A
      have he : algebraMap F Omega (eFZ.symm (z : Z)) =
          ((z : Z) : Omega) := by
        exact congrArg Subtype.val (eFZ.apply_symm_apply (z : Z))
      rw [he]
      exact z.property
    rw [hC] at hz
    exact hz
  let invFun : decompositionFieldValuationSubring F A → C :=
    fun z => ⟨eFZ.symm (z : Z), hinv z⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        dsimp [toFun, invFun]
        apply Subtype.ext
        change eFZ.symm (eFZ (x : F)) = (x : F)
        exact eFZ.symm_apply_apply (x : F)
      right_inv := fun z => by
        dsimp [toFun, invFun]
        apply Subtype.ext
        change eFZ (eFZ.symm (z : Z)) = (z : Z)
        exact eFZ.apply_symm_apply (z : Z)
      map_add' := fun x y => by
        dsimp [toFun]
        apply Subtype.ext
        change eFZ ((x : F) + (y : F)) = eFZ (x : F) + eFZ (y : F)
        exact map_add eFZ (x : F) (y : F)
      map_mul' := fun x y => by
        dsimp [toFun]
        apply Subtype.ext
        change eFZ ((x : F) * (y : F)) = eFZ (x : F) * eFZ (y : F)
        exact map_mul eFZ (x : F) (y : F) }

noncomputable def residueFieldEquivDecompositionResidueOfEqTop
    {F : Type u} {Omega : Type v} [Field F] [Field Omega] [Algebra F Omega]
    [IsGalois F Omega]
    (A : ValuationSubring Omega) (C : ValuationSubring F)
    (hC : A.comap (algebraMap F Omega) = C)
    (hA : decompositionGroup F A = ⊤) :
    IsLocalRing.ResidueField C ≃+* decompositionResidueField F A :=
  (IsLocalRing.ResidueField.mapEquiv
      (valuationSubringEquivDecompositionFieldOfEqTop A C hC hA)).trans
    (decompositionFieldResidueEquiv (K := F) A)

theorem residueFieldEquivDecompositionResidueOfEqTop_algebraMap
    {F : Type u} {Omega : Type v} [Field F] [Field Omega] [Algebra F Omega]
    [IsGalois F Omega]
    (A : ValuationSubring Omega) (C : ValuationSubring F)
    (hC : A.comap (algebraMap F Omega) = C)
    (hA : decompositionGroup F A = ⊤) (x : C) :
    algebraMap (decompositionResidueField F A) (selectedResidueField A)
        (residueFieldEquivDecompositionResidueOfEqTop A C hC hA
          (IsLocalRing.residue C x)) =
      IsLocalRing.residue A
        (⟨algebraMap F Omega (x : F), by
          have hx : (x : F) ∈ A.comap (algebraMap F Omega) := by
            rw [hC]
            exact x.property
          exact hx⟩ : A) := by
  rfl

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem localResidueDatum_residueDegree_eq_residueFinrank
    (H : FiniteAbstractField (Gal(SeparableClosure K / K)))
    [FiniteDimensional K
      (abstractFixedField K (SeparableClosure K) H.field)]
    [ValuativeRel (abstractFixedField K (SeparableClosure K) H.field)]
    [TopologicalSpace (abstractFixedField K (SeparableClosure K) H.field)]
    [IsNonarchimedeanLocalField
      (abstractFixedField K (SeparableClosure K) H.field)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation
        (abstractFixedField K (SeparableClosure K) H.field))] :
    (H.residueDegree (localResidueDatum K) : ℕ) =
      @Module.finrank 𝓀[K]
        𝓀[abstractFixedField K (SeparableClosure K) H.field] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[abstractFixedField K (SeparableClosure K) H.field])) := by
  let E := abstractFixedField K (SeparableClosure K) H.field
  let A := localSeparableValuationSubring K
  let C := (ValuativeRel.valuation E).valuationSubring
  let V := (localCompleteDVF K).valuation.valuationSubring
  let kK := IsLocalRing.ResidueField
    V
  let kE := IsLocalRing.ResidueField C
  let k₀ := decompositionResidueField K A
  let kE' := decompositionResidueField E A
  let Omega := selectedResidueField A
  let F := localAbstractFixedResidueIntermediateField K H.field
  let : Algebra kK kE := by
    change Algebra 𝓀[K] 𝓀[E]
    exact IsLocalRing.ResidueField.instAlgebra
  let : Module kK kE := by
    change Module 𝓀[K] 𝓀[E]
    exact IsLocalRing.ResidueField.instModule
  change (H.residueDegree (localResidueDatum K) : ℕ) =
    Module.finrank kK kE

  have hExtC : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change ValuativeRel.valuation E (algebraMap K E x) ≤ 1 ↔
      (localCompleteDVF K).valuation x ≤ 1
    rw [Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation E)]
    rfl
  let : (localCompleteDVF K).valuation.HasExtension C.valuation := hExtC
  have hVC : V.valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    simpa only [V, ValuationSubring.valuationSubring_valuation] using
      (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
        (localCompleteDVF K).valuation C x)
  have hC : A.comap (algebraMap E (SeparableClosure K)) = C := by
    simpa only [RamificationTheory.ValuationSubring.restrictIntermediateField_eq_comap] using
      (ValuationSubring.restrictIntermediateField_eq_of_finite_separable
        (localCompleteDVF K) A
        (abstractFixedField K (SeparableClosure K) H.field) C)
  have htop : decompositionGroup E A = ⊤ :=
    localAbstractFixedDecompositionGroup_eq_top K H.field

  let eK : kK ≃+* k₀ :=
    localBaseResidueEquivDecompositionResidue K
  let eE : kE ≃+* kE' :=
    residueFieldEquivDecompositionResidueOfEqTop A C hC htop
  let i : V →+* C :=
    ValuationTheory.Valuations.valuationSubringMapOfHasExtension V C hVC
  let bar : kE →+* Omega :=
    (algebraMap kE' Omega).comp eE.toRingHom

  have hbar_base (x : kK) :
      bar (algebraMap kK kE x) =
        algebraMap k₀ Omega (eK x) := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    have hres :
        algebraMap kK kE
            (IsLocalRing.residue V a) =
          IsLocalRing.residue C
            (i a) := by
      change algebraMap 𝓀[K] 𝓀[E]
          (IsLocalRing.residue 𝒪[K] a) =
        IsLocalRing.residue 𝒪[E] (algebraMap 𝒪[K] 𝒪[E] a)
      exact residueField_algebraMap_residue K E a
    rw [hres]
    change algebraMap kE' Omega
        (eE (IsLocalRing.residue C
          (i a))) =
      algebraMap k₀ Omega
        (eK (IsLocalRing.residue V a))
    rw [residueFieldEquivDecompositionResidueOfEqTop_algebraMap]
    have hbase :=
      localBaseResidueEquivDecompositionResidue_algebraMap K a
    change algebraMap k₀ Omega
      (eK (IsLocalRing.residue V a)) = _ at hbase
    rw [hbase]
    congr 1

  let : Algebra k₀ kE :=
    ((algebraMap kK kE).comp eK.symm.toRingHom).toAlgebra
  let barAlg : kE →ₐ[k₀] Omega :=
    { bar with
      commutes' := fun z => by
        change bar (algebraMap kK kE (eK.symm z)) =
          algebraMap k₀ Omega z
        simpa using hbar_base (eK.symm z) }

  have hF : F = barAlg.fieldRange := by
    change IntermediateField.adjoin k₀
        (Set.range (algebraMap kE' Omega)) = barAlg.fieldRange
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro y ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := eE.surjective z
      exact ⟨x, rfl⟩
    · rintro y ⟨x, rfl⟩
      apply IntermediateField.subset_adjoin
      exact ⟨eE x, rfl⟩

  let eRange : kE ≃+* barAlg.fieldRange :=
    (AlgEquiv.ofInjectiveField barAlg).toRingEquiv
  let : Algebra k₀ barAlg.fieldRange := barAlg.fieldRange.algebra
  let : Algebra k₀ F :=
    localAbstractFixedResidueIntermediateFieldAlgebra K H.field
  let eTop : kE ≃+* F :=
    eRange.trans
      (IntermediateField.equivOfEq hF.symm).toRingEquiv
  have hcomm :
      (algebraMap k₀ F).comp eK.toRingHom =
        eTop.toRingHom.comp (algebraMap kK kE) := by
    ext x
    change algebraMap k₀ Omega (eK x) =
      bar (algebraMap kK kE x)
    exact (hbar_base x).symm
  have hfinrankRaw :
      Module.finrank kK kE = Module.finrank k₀ F :=
    Algebra.finrank_eq_of_equiv_equiv eK eTop hcomm
  exact
    (localResidueDatum_residueDegree_eq_selectedResidueFinrank K H).trans
      hfinrankRaw.symm

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial
section
noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable def standardLubinTatePolynomial
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    Polynomial F.valuationSubring :=
  Polynomial.X ^ Nat.card F.residueField +
    Polynomial.C π * Polynomial.X

theorem standardLubinTatePolynomial_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    standardLubinTatePolynomial F π =
      Polynomial.X ^ Nat.card F.residueField +
        Polynomial.C π * Polynomial.X :=
  rfl

@[simp]
theorem standardLubinTatePolynomial_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (x : F.valuationSubring) :
    (standardLubinTatePolynomial F π).eval x =
      x ^ Nat.card F.residueField + π * x := by
  simp [standardLubinTatePolynomial]

@[simp]
theorem standardLubinTatePolynomial_toPowerSeries
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    ((standardLubinTatePolynomial F π :
        Polynomial F.valuationSubring) :
      PowerSeries F.valuationSubring) =
        standardLubinTatePowerSeries F π := by
  simp [standardLubinTatePolynomial, standardLubinTatePowerSeries, add_comm]

@[simp]
theorem standardLubinTatePolynomial_toPowerSeries_eq_series
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    ((standardLubinTatePolynomial F π :
        Polynomial F.valuationSubring) :
      PowerSeries F.valuationSubring) =
        (standardLubinTateSeries hπ).toPowerSeries := by
  rw [standardLubinTatePolynomial_toPowerSeries,
    LubinTateSeries.standardLubinTateSeries_toPowerSeries]

theorem standardLubinTatePolynomial_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).natDegree =
      Nat.card F.residueField := by
  rw [standardLubinTatePolynomial]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow _
  · rw [Polynomial.natDegree_X_pow]
    calc
      (Polynomial.C π * Polynomial.X).natDegree ≤ 1 := by
        simpa only [pow_one] using
          Polynomial.natDegree_C_mul_X_pow_le π 1
      _ < Nat.card F.residueField :=
        (Finite.one_lt_card : 1 < Nat.card F.residueField)

theorem standardLubinTatePolynomial_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).Monic := by
  rw [standardLubinTatePolynomial]
  refine (Polynomial.monic_X_pow _).add_of_left ?_
  calc
    (Polynomial.C π * Polynomial.X).degree ≤ 1 :=
      Polynomial.degree_C_mul_X_le π
    _ < (Polynomial.X ^ Nat.card F.residueField :
        Polynomial F.valuationSubring).degree := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

noncomputable def standardLubinTatePolynomialIterate
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial F.valuationSubring :=
  (standardLubinTatePolynomial F π).comp^[n] Polynomial.X

@[simp]
theorem standardLubinTatePolynomialIterate_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    standardLubinTatePolynomialIterate F π 0 = Polynomial.X := by
  simp [standardLubinTatePolynomialIterate]

theorem standardLubinTatePolynomialIterate_succ
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePolynomialIterate F π (n + 1) =
      (standardLubinTatePolynomial F π).comp
        (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterate,
    Function.iterate_succ_apply']
  rfl

theorem standardLubinTatePolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [standardLubinTatePolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    standardLubinTatePolynomial_natDegree,
    Polynomial.natDegree_X, mul_one]

theorem standardLubinTatePolynomialIterate_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).Monic := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ]
      exact (standardLubinTatePolynomial_monic F π).comp ih
        (by
          rw [standardLubinTatePolynomialIterate_natDegree]
          exact pow_ne_zero n
            (ne_of_gt
              (Nat.zero_lt_one.trans
                (Finite.one_lt_card : 1 < Nat.card F.residueField))))

@[simp]
theorem standardLubinTatePolynomialIterate_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).eval 0 = 0 := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.eval_comp, ih]
      simp [standardLubinTatePolynomial,
        ne_of_gt
          (Nat.zero_lt_one.trans
            (Finite.one_lt_card : 1 < Nat.card F.residueField))]

noncomputable def standardLubinTatePrimitivePolynomial
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial F.valuationSubring :=
  standardLubinTatePolynomialIterate F π n ^
      (Nat.card F.residueField - 1) +
    Polynomial.C π

theorem standardLubinTatePrimitivePolynomial_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePrimitivePolynomial F π n =
      standardLubinTatePolynomialIterate F π n ^
          (Nat.card F.residueField - 1) +
        Polynomial.C π :=
  rfl

theorem standardLubinTatePrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).natDegree =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [standardLubinTatePrimitivePolynomial]
  have hpos :
      0 < (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
    Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow,
      standardLubinTatePolynomialIterate_natDegree]
  · rw [Polynomial.natDegree_pow,
      standardLubinTatePolynomialIterate_natDegree,
      Polynomial.natDegree_C]
    exact hpos

theorem standardLubinTatePrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).Monic := by
  rw [standardLubinTatePrimitivePolynomial]
  let A := standardLubinTatePolynomialIterate F π n
  have hA : A.Monic :=
    standardLubinTatePolynomialIterate_monic F π n
  have hmain :
      (A ^ (Nat.card F.residueField - 1)).Monic :=
    hA.pow _
  refine hmain.add_of_left ?_
  calc
    (Polynomial.C π).degree ≤ 0 :=
      Polynomial.degree_C_le
    _ < (A ^ (Nat.card F.residueField - 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hmain.ne_zero,
        Polynomial.natDegree_pow,
        standardLubinTatePolynomialIterate_natDegree]
      exact_mod_cast Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos)

@[simp]
theorem standardLubinTatePrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).coeff 0 = π := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [standardLubinTatePrimitivePolynomial,
    standardLubinTatePolynomialIterate_eval_zero,
    ne_of_gt
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))]

theorem standardLubinTatePolynomialIterate_succ_factor
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePolynomialIterate F π (n + 1) =
      standardLubinTatePolynomialIterate F π n *
        standardLubinTatePrimitivePolynomial F π n := by
  have hq : Nat.card F.residueField ≠ 0 :=
    ne_of_gt
      (Nat.zero_lt_one.trans
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
  rw [standardLubinTatePolynomialIterate_succ,
    standardLubinTatePolynomial,
    standardLubinTatePrimitivePolynomial]
  simp only [Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [← pow_sub_one_mul hq]
  ring

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.Support
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

abbrev RelativeAdeleBasisIndex :=
  Module.Free.ChooseBasisIndex K L

noncomputable def relativeExtensionBasis :
    Module.Basis (RelativeAdeleBasisIndex (K := K) (L := L)) K L :=
  Module.Free.chooseBasis K L

noncomputable def relativeAdeleBasis :
    Module.Basis (RelativeAdeleBasisIndex (K := K) (L := L))
      (NumberField.AdeleRing (𝓞 K) K)
      (RelativeAdeleRing K L) :=
  Algebra.TensorProduct.basis
    (NumberField.AdeleRing (𝓞 K) K)
    (relativeExtensionBasis (K := K) (L := L))

noncomputable def relativeAdeleCoefficient
    (z : RelativeAdeleRing K L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    NumberField.AdeleRing (𝓞 K) K :=
  (relativeAdeleBasis (K := K) (L := L)).repr z i

omit [NumberField L] in

theorem relativeAdele_eq_sum_tmul_coefficients
    (z : RelativeAdeleRing K L) :
    z =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        relativeAdeleCoefficient
            (K := K) (L := L) z i ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i := by
  symm
  simpa [relativeAdeleCoefficient, relativeAdeleBasis,
    relativeExtensionBasis, Algebra.TensorProduct.basis_apply,
    Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def] using
      (relativeAdeleBasis (K := K) (L := L)).sum_repr z

omit [NumberField L] in

theorem relativeAdeleFiniteComponent_eq_sum_tmul_coefficients
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w z =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L) z i).2 w ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i := by
  have h :=
    congrArg
      (relativeAdeleFiniteComponent
        (K := K) (L := L) w)
      (relativeAdele_eq_sum_tmul_coefficients
        (K := K) (L := L) z)
  simpa only [map_sum,
    relativeAdeleFiniteComponent_tmul] using h

omit [NumberField L] in

theorem relativeAdeleInfiniteComponent_eq_sum_tmul_coefficients
    (z : RelativeAdeleRing K L)
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w z =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L) z i).1 w ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i := by
  have h :=
    congrArg
      (relativeAdeleInfiniteComponent
        (K := K) (L := L) w)
      (relativeAdele_eq_sum_tmul_coefficients
        (K := K) (L := L) z)
  simpa only [map_sum,
    relativeAdeleInfiniteComponent_tmul] using h

theorem finite_adeleNonIntegralPlaces
    (a : NumberField.AdeleRing (𝓞 K) K) :
    {w : HeightOneSpectrum (𝓞 K) |
      a.2 w ∉ w.adicCompletionIntegers K}.Finite :=
  Filter.eventually_cofinite.mp a.2.2

noncomputable def adeleNonIntegralPlaces
    (a : NumberField.AdeleRing (𝓞 K) K) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_adeleNonIntegralPlaces (K := K) a).toFinset

@[simp]
theorem mem_adeleNonIntegralPlaces_iff
    (a : NumberField.AdeleRing (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ adeleNonIntegralPlaces (K := K) a ↔
      a.2 w ∉ w.adicCompletionIntegers K := by
  exact
    Set.Finite.mem_toFinset
      (finite_adeleNonIntegralPlaces (K := K) a)

theorem adele_component_mem_integers_of_notMem
    (a : NumberField.AdeleRing (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ adeleNonIntegralPlaces (K := K) a) :
    a.2 w ∈ w.adicCompletionIntegers K := by
  contrapose! hw
  exact
    (mem_adeleNonIntegralPlaces_iff
      (K := K) a w).2 hw

noncomputable def relativeAdeleCoefficientSupport
    (z : RelativeAdeleRing K L) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact Finset.univ.biUnion fun i =>
    adeleNonIntegralPlaces
      (K := K)
      (relativeAdeleCoefficient
        (K := K) (L := L) z i)

omit [NumberField L] in
@[simp]
theorem mem_relativeAdeleCoefficientSupport_iff
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ relativeAdeleCoefficientSupport
        (K := K) (L := L) z ↔
      ∃ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L) z i).2 w ∉
          w.adicCompletionIntegers K := by
  classical
  simp [relativeAdeleCoefficientSupport]

noncomputable def relativeIdeleCoefficientSupport
    (z : RelativeIdeleGroup K L) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact
    relativeAdeleCoefficientSupport
        (K := K) (L := L)
        (z : RelativeAdeleRing K L) ∪
      relativeAdeleCoefficientSupport
        (K := K) (L := L)
        ((z⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L)

omit [NumberField L] in
@[simp]
theorem mem_relativeIdeleCoefficientSupport_iff
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ relativeIdeleCoefficientSupport
        (K := K) (L := L) z ↔
      (∃ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L)
            (z : RelativeAdeleRing K L) i).2 w ∉
          w.adicCompletionIntegers K) ∨
      (∃ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L)
            ((z⁻¹ : RelativeIdeleGroup K L) :
              RelativeAdeleRing K L) i).2 w ∉
          w.adicCompletionIntegers K) := by
  classical
  simp [relativeIdeleCoefficientSupport]

omit [NumberField L] in

theorem relativeIdele_coefficients_integral_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleCoefficientSupport
      (K := K) (L := L) z) :
    (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      (relativeAdeleCoefficient
          (K := K) (L := L)
          (z : RelativeAdeleRing K L) i).2 w ∈
        w.adicCompletionIntegers K) ∧
    (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      (relativeAdeleCoefficient
          (K := K) (L := L)
          ((z⁻¹ : RelativeIdeleGroup K L) :
            RelativeAdeleRing K L) i).2 w ∈
        w.adicCompletionIntegers K) := by
  constructor
  · intro i
    by_contra hi
    apply hw
    exact
      (mem_relativeIdeleCoefficientSupport_iff
        (K := K) (L := L) z w).2
        (Or.inl ⟨i, hi⟩)
  · intro i
    by_contra hi
    apply hw
    exact
      (mem_relativeIdeleCoefficientSupport_iff
        (K := K) (L := L) z w).2
        (Or.inr ⟨i, hi⟩)

omit [NumberField L] in

theorem relativeIdeleCoefficientSupport_minimal
    (z : RelativeIdeleGroup K L)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ w, w ∉ S →
        (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
          (relativeAdeleCoefficient
              (K := K) (L := L)
              (z : RelativeAdeleRing K L) i).2 w ∈
            w.adicCompletionIntegers K) ∧
        (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
          (relativeAdeleCoefficient
              (K := K) (L := L)
              ((z⁻¹ : RelativeIdeleGroup K L) :
                RelativeAdeleRing K L) i).2 w ∈
            w.adicCompletionIntegers K)) :
    relativeIdeleCoefficientSupport
        (K := K) (L := L) z ⊆ S := by
  intro w hw
  by_contra hwS
  obtain hbad | hbad :=
    (mem_relativeIdeleCoefficientSupport_iff
      (K := K) (L := L) z w).1 hw
  · obtain ⟨i, hi⟩ := hbad
    exact hi ((hS w hwS).1 i)
  · obtain ⟨i, hi⟩ := hbad
    exact hi ((hS w hwS).2 i)

omit [NumberField L] in

def RelativeBasisIntegralAt
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L) : Prop :=
  ∃ c :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        w.adicCompletionIntegers K,
    x =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        ((c i : w.adicCompletionIntegers K) :
            w.adicCompletion K) ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i

omit [NumberField L] in

def RelativeBasisIntegralUnitAt
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ) : Prop :=
  RelativeBasisIntegralAt
      (K := K) (L := L) w
      (x : w.adicCompletion K ⊗[K] L) ∧
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      ((x⁻¹ : (w.adicCompletion K ⊗[K] L)ˣ) :
        w.adicCompletion K ⊗[K] L)

omit [NumberField L] in

theorem relativeIdele_finiteComponent_eq_sum_tmul_coefficients
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    ((RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z :
        (w.adicCompletion K ⊗[K] L)ˣ) :
        w.adicCompletion K ⊗[K] L) =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (relativeAdeleCoefficient
            (K := K) (L := L)
            (z : RelativeAdeleRing K L) i).2 w ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i := by
  rw [RelativeIdeleGroup.finiteComponent_coe]
  exact
    relativeAdeleFiniteComponent_eq_sum_tmul_coefficients
      (K := K) (L := L)
      (z : RelativeAdeleRing K L) w

omit [NumberField L] in

theorem relativeIdele_finiteComponent_basisIntegral_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      ((RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z :
          (w.adicCompletion K ⊗[K] L)ˣ) :
          w.adicCompletion K ⊗[K] L) := by
  let c :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        w.adicCompletionIntegers K :=
    fun i =>
      ⟨(relativeAdeleCoefficient
          (K := K) (L := L)
          (z : RelativeAdeleRing K L) i).2 w,
        (relativeIdele_coefficients_integral_of_notMem
          (K := K) (L := L) z w hw).1 i⟩
  refine ⟨c, ?_⟩
  simpa only [c, Subtype.coe_mk] using
    relativeIdele_finiteComponent_eq_sum_tmul_coefficients
      (K := K) (L := L) z w

omit [NumberField L] in

theorem relativeIdele_inverse_finiteComponent_basisIntegral_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      ((RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w
          (z⁻¹ : RelativeIdeleGroup K L) :
          (w.adicCompletion K ⊗[K] L)ˣ) :
          w.adicCompletion K ⊗[K] L) := by
  let c :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        w.adicCompletionIntegers K :=
    fun i =>
      ⟨(relativeAdeleCoefficient
          (K := K) (L := L)
          ((z⁻¹ : RelativeIdeleGroup K L) :
            RelativeAdeleRing K L) i).2 w,
        (relativeIdele_coefficients_integral_of_notMem
          (K := K) (L := L) z w hw).2 i⟩
  refine ⟨c, ?_⟩
  simpa only [c, Subtype.coe_mk] using
    relativeIdele_finiteComponent_eq_sum_tmul_coefficients
      (K := K) (L := L)
      (z⁻¹ : RelativeIdeleGroup K L) w

omit [NumberField L] in

theorem relativeIdele_finiteComponent_inv_basisIntegral_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralAt
      (K := K) (L := L) w
      ((((RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z)⁻¹ :
          (w.adicCompletion K ⊗[K] L)ˣ) :
          w.adicCompletion K ⊗[K] L)) := by
  simpa using
    relativeIdele_inverse_finiteComponent_basisIntegral_of_notMem
      (K := K) (L := L) z w hw

omit [NumberField L] in

theorem relativeIdele_finiteComponent_basisIntegralUnit_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleCoefficientSupport
      (K := K) (L := L) z) :
    RelativeBasisIntegralUnitAt
      (K := K) (L := L) w
      (RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z) :=
  ⟨relativeIdele_finiteComponent_basisIntegral_of_notMem
      (K := K) (L := L) z w hw,
    relativeIdele_finiteComponent_inv_basisIntegral_of_notMem
      (K := K) (L := L) z w hw⟩

omit [NumberField L] in

theorem exists_relativeIdele_coefficientSupport
    (z : RelativeIdeleGroup K L) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w, w ∉ S →
        (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
          (relativeAdeleCoefficient
              (K := K) (L := L)
              (z : RelativeAdeleRing K L) i).2 w ∈
            w.adicCompletionIntegers K) ∧
        (∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
          (relativeAdeleCoefficient
              (K := K) (L := L)
              ((z⁻¹ : RelativeIdeleGroup K L) :
                RelativeAdeleRing K L) i).2 w ∈
            w.adicCompletionIntegers K)) ∧
      (∀ w, w ∉ S →
        RelativeBasisIntegralAt
          (K := K) (L := L) w
          ((RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w z :
              (w.adicCompletion K ⊗[K] L)ˣ) :
              w.adicCompletion K ⊗[K] L) ∧
        RelativeBasisIntegralAt
          (K := K) (L := L) w
          ((((RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w z)⁻¹ :
              (w.adicCompletion K ⊗[K] L)ˣ) :
              w.adicCompletion K ⊗[K] L))) := by
  refine
    ⟨relativeIdeleCoefficientSupport
        (K := K) (L := L) z, ?_, ?_⟩
  · intro w hw
    exact
      relativeIdele_coefficients_integral_of_notMem
        (K := K) (L := L) z w hw
  · intro w hw
    exact
      ⟨relativeIdele_finiteComponent_basisIntegral_of_notMem
          (K := K) (L := L) z w hw,
        relativeIdele_finiteComponent_inv_basisIntegral_of_notMem
          (K := K) (L := L) z w hw⟩
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveEisenstein
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

theorem standardLubinTatePolynomial_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (standardLubinTatePolynomial F π).map F.residueMap =
      Polynomial.X ^ Nat.card F.residueField := by
  simp [standardLubinTatePolynomial,
    SameUniformizer.residueMap_uniformizer_eq_zero hπ]

theorem standardLubinTatePolynomialIterate_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).map F.residueMap =
      Polynomial.X ^ (Nat.card F.residueField ^ n) := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.map_comp,
        standardLubinTatePolynomial_map_residue hπ,
        ih]
      simp [← pow_mul, pow_succ]

theorem standardLubinTatePrimitivePolynomial_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).map F.residueMap =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) := by
  simp [standardLubinTatePrimitivePolynomial,
    standardLubinTatePolynomialIterate_map_residue hπ,
    SameUniformizer.residueMap_uniformizer_eq_zero hπ,
    ← pow_mul, Nat.mul_comm]

theorem standardLubinTatePrimitivePolynomial_isEisensteinAt
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).IsEisensteinAt
      F.maximalIdeal := by
  let Q := standardLubinTatePrimitivePolynomial F π n
  let d :=
    (Nat.card F.residueField - 1) *
      Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    standardLubinTatePrimitivePolynomial_monic F π n
  have hprime : F.maximalIdeal.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime
  refine hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top ?_ ?_
  · intro i hi
    have hcoeff :
        F.residueMap (Q.coeff i) =
          (Polynomial.X ^ d : Polynomial F.residueField).coeff i := by
      simpa only [Q, d, Polynomial.coeff_map] using
        congrArg (fun p : Polynomial F.residueField ↦ p.coeff i)
          (standardLubinTatePrimitivePolynomial_map_residue hπ n)
    have hid : i < d := by
      simpa [Q, d,
        standardLubinTatePrimitivePolynomial_natDegree] using hi
    have hzero : F.residueMap (Q.coeff i) = 0 := by
      rw [hcoeff]
      simp [Polynomial.coeff_X_pow, ne_of_lt hid]
    exact (F.toCompleteDVF.residue_eq_zero_iff (Q.coeff i)).1 hzero
  · simpa [Q] using
      F.toCompleteDVF.uniformizer_not_mem_maximalIdeal_sq hπ

theorem standardLubinTatePrimitivePolynomial_isPrimitive
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).IsPrimitive :=
  (standardLubinTatePrimitivePolynomial_monic F π n).isPrimitive

theorem standardLubinTatePrimitivePolynomial_irreducible
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Irreducible (standardLubinTatePrimitivePolynomial F π n) := by
  apply (standardLubinTatePrimitivePolynomial_isEisensteinAt hπ n).irreducible
    (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime
    (standardLubinTatePrimitivePolynomial_isPrimitive F π n)
  rw [standardLubinTatePrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveRoot
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

@[simp]
theorem standardLubinTatePolynomial_derivative_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).derivative.eval 0 = π := by
  simp [standardLubinTatePolynomial, Polynomial.derivative_pow,
    Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)]

@[simp]
theorem standardLubinTatePolynomialIterate_derivative_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).derivative.eval 0 =
      π ^ n := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.derivative_comp, Polynomial.eval_mul, ih,
        Polynomial.eval_comp,
        standardLubinTatePolynomialIterate_eval_zero,
        standardLubinTatePolynomial_derivative_eval_zero]
      simp [pow_succ]

noncomputable def standardLubinTatePrimitivePolynomialOverField
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial K :=
  (standardLubinTatePrimitivePolynomial F π n).map
    (algebraMap F.valuationSubring K)

theorem standardLubinTatePrimitivePolynomialOverField_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePrimitivePolynomialOverField F π n =
      (standardLubinTatePolynomialIterate F π n).map
          (algebraMap F.valuationSubring K) ^
        (Nat.card F.residueField - 1) +
      Polynomial.C (π : K) := by
  simp [standardLubinTatePrimitivePolynomialOverField,
    standardLubinTatePrimitivePolynomial]

theorem standardLubinTatePrimitivePolynomialOverField_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).Monic :=
  (standardLubinTatePrimitivePolynomial_monic F π n).map _

theorem standardLubinTatePrimitivePolynomialOverField_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).natDegree =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [standardLubinTatePrimitivePolynomialOverField,
    (standardLubinTatePrimitivePolynomial_monic F π n).natDegree_map,
    standardLubinTatePrimitivePolynomial_natDegree]

theorem standardLubinTatePrimitivePolynomialOverField_irreducible
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Irreducible (standardLubinTatePrimitivePolynomialOverField F π n) := by
  let : IsFractionRing F.valuationSubring K :=
    F.toCompleteDVF.toDVF.valuationSubring_isFractionRing
  let : IsIntegrallyClosed F.valuationSubring :=
    F.toCompleteDVF.toDVF.valuationSubring_isIntegrallyClosed
  exact
    (standardLubinTatePrimitivePolynomial_monic F π n).irreducible_iff_irreducible_map_fraction_map.mp
      (standardLubinTatePrimitivePolynomial_irreducible hπ n)

theorem residueFieldNatCard_sub_one_cast_ne_zero
    (F : LocalField.{u, v} K) :
    ((Nat.card F.residueField - 1 : ℕ) : K) ≠ 0 := by
  have hcard :
      (Nat.card F.residueField : F.residueField) = 0 := by
    let := Fintype.ofFinite F.residueField
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have hres :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) ≠ 0 := by
    rw [Nat.cast_sub
      (Nat.le_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField)), hcard]
    simp
  intro hfield
  have hvaluation :
      ((Nat.card F.residueField - 1 : ℕ) : F.valuationSubring) = 0 := by
    apply Subtype.ext
    simpa using hfield
  have hreszero :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) = 0 := by
    simpa using congrArg F.residueMap hvaluation
  exact hres hreszero

theorem standardLubinTatePrimitivePolynomialOverField_derivative_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).derivative ≠ 0 := by
  let A :=
    (standardLubinTatePolynomialIterate F π n).map
      (algebraMap F.valuationSubring K)
  have hAmonic : A.Monic :=
    (standardLubinTatePolynomialIterate_monic F π n).map _
  have hAderivativeAtZero :
      A.derivative.eval 0 = (π : K) ^ n := by
    calc
      A.derivative.eval 0 =
          algebraMap F.valuationSubring K
            ((standardLubinTatePolynomialIterate F π n).derivative.eval 0) := by
        dsimp [A]
        rw [Polynomial.derivative_map, Polynomial.eval_zero_map,
          Algebra.algebraMap_ofSubsemiring_apply]
      _ = (π : K) ^ n := by
        rw [standardLubinTatePolynomialIterate_derivative_eval_zero,
          map_pow]
        rfl
  have hAderivative : A.derivative ≠ 0 := by
    intro hzero
    apply pow_ne_zero n hπ.ne_zero
    calc
      (π : K) ^ n = A.derivative.eval 0 :=
        hAderivativeAtZero.symm
      _ = 0 := by rw [hzero, Polynomial.eval_zero]
  rw [standardLubinTatePrimitivePolynomialOverField_formula]
  change
    (A ^ (Nat.card F.residueField - 1) +
      Polynomial.C (π : K)).derivative ≠ 0
  rw [Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_C, add_zero]
  exact mul_ne_zero
    (mul_ne_zero
      (Polynomial.C_ne_zero.mpr
        (residueFieldNatCard_sub_one_cast_ne_zero F))
      (pow_ne_zero _ hAmonic.ne_zero))
    hAderivative

theorem standardLubinTatePrimitivePolynomialOverField_separable
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).Separable :=
  (Polynomial.separable_iff_derivative_ne_zero
    (standardLubinTatePrimitivePolynomialOverField_irreducible hπ n)).2
      (standardLubinTatePrimitivePolynomialOverField_derivative_ne_zero hπ n)

theorem exists_standardLubinTatePrimitivePolynomialOverField_root
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ∃ x : SeparableClosure K,
      ((standardLubinTatePrimitivePolynomialOverField F π n).map
        (algebraMap K (SeparableClosure K))).IsRoot x := by
  let ι := algebraMap K (SeparableClosure K)
  let Q := standardLubinTatePrimitivePolynomialOverField F π n
  have hnat : 0 < (Q.map ι).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
      standardLubinTatePrimitivePolynomialOverField_natDegree]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  have hdegree : (Q.map ι).degree ≠ 0 :=
    ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hnat)
  have hseparable : (Q.map ι).Separable :=
    (standardLubinTatePrimitivePolynomialOverField_separable hπ n).map
  exact IsSepClosed.exists_root (Q.map ι) hdegree hseparable

noncomputable def chosenStandardLubinTatePrimitiveRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    SeparableClosure K :=
  Classical.choose
    (exists_standardLubinTatePrimitivePolynomialOverField_root hπ n)

theorem chosenStandardLubinTatePrimitiveRoot_isRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (chosenStandardLubinTatePrimitiveRoot hπ n) :=
  Classical.choose_spec
    (exists_standardLubinTatePrimitivePolynomialOverField_root hπ n)

theorem chosenStandardLubinTatePrimitiveRoot_isIntegral
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsIntegral K (chosenStandardLubinTatePrimitiveRoot hπ n) := by
  refine
    ⟨standardLubinTatePrimitivePolynomialOverField F π n,
      standardLubinTatePrimitivePolynomialOverField_monic F π n, ?_⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenStandardLubinTatePrimitiveRoot_isRoot hπ n)

theorem standardLubinTatePrimitivePolynomialOverField_eq_minpoly
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitivePolynomialOverField F π n =
      minpoly K (chosenStandardLubinTatePrimitiveRoot hπ n) := by
  apply minpoly.eq_of_irreducible_of_monic
    (standardLubinTatePrimitivePolynomialOverField_irreducible hπ n)
    _
    (standardLubinTatePrimitivePolynomialOverField_monic F π n)
  rw [Polynomial.aeval_def]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenStandardLubinTatePrimitiveRoot_isRoot hπ n)

noncomputable abbrev standardLubinTateLevelField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K
    {chosenStandardLubinTatePrimitiveRoot hπ n}

theorem standardLubinTateLevelField_finiteDimensional
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  IntermediateField.adjoin.finiteDimensional
    (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n)

theorem standardLubinTateLevelField_finrank
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Module.finrank K (standardLubinTateLevelField hπ n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  change Module.finrank K
      (IntermediateField.adjoin K
        {chosenStandardLubinTatePrimitiveRoot hπ n}) = _
  rw [IntermediateField.adjoin.finrank
      (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n),
    ← standardLubinTatePrimitivePolynomialOverField_eq_minpoly hπ n,
    standardLubinTatePrimitivePolynomialOverField_natDegree]

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveTorsion
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable def standardLubinTatePolynomialIterateOverField
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial K :=
  (standardLubinTatePolynomialIterate F π n).map
    (algebraMap F.valuationSubring K)

noncomputable def standardLubinTatePolynomialIterateOverSeparableClosure
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial (SeparableClosure K) :=
  (standardLubinTatePolynomialIterate F π n).map
    ((algebraMap K (SeparableClosure K)).comp
      (algebraMap F.valuationSubring K))

@[simp]
theorem standardLubinTatePolynomialIterateOverField_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (n : ℕ) (x : K) :
    (standardLubinTatePolynomialIterateOverField F π n).eval x =
      Polynomial.eval₂ (algebraMap F.valuationSubring K) x
        (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterateOverField,
    Polynomial.eval_map]

@[simp]
theorem standardLubinTatePolynomialIterateOverSeparableClosure_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (n : ℕ) (x : SeparableClosure K) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval x =
      Polynomial.eval₂
        ((algebraMap K (SeparableClosure K)).comp
          (algebraMap F.valuationSubring K))
        x (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterateOverSeparableClosure,
    Polynomial.eval_map]

theorem standardLubinTatePolynomialIterate_eval₂_eq_iterate
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommSemiring A]
    (φ : F.valuationSubring →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π n) =
      (fun y : A =>
        Polynomial.eval₂ φ y (standardLubinTatePolynomial F π))^[n] x := by
  simp [standardLubinTatePolynomialIterate]

theorem standardLubinTatePolynomialIterate_eval₂_add
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommSemiring A]
    (φ : F.valuationSubring →+* A) (m n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π (m + n)) =
      Polynomial.eval₂ φ
        (Polynomial.eval₂ φ x
          (standardLubinTatePolynomialIterate F π n))
        (standardLubinTatePolynomialIterate F π m) := by
  let g : A → A := fun y =>
    Polynomial.eval₂ φ y (standardLubinTatePolynomial F π)
  calc
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π (m + n)) =
        g^[m + n] x := by
      exact
        standardLubinTatePolynomialIterate_eval₂_eq_iterate
          F π φ (m + n) x
    _ = g^[m] (g^[n] x) := by
      rw [Function.iterate_add_apply]
    _ = Polynomial.eval₂ φ
        (Polynomial.eval₂ φ x
          (standardLubinTatePolynomialIterate F π n))
        (standardLubinTatePolynomialIterate F π m) := by
      simp only [g,
        standardLubinTatePolynomialIterate_eval₂_eq_iterate]

theorem standardLubinTatePolynomialIterateOverSeparableClosure_eval_add
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (m n : ℕ) (x : SeparableClosure K) :
    (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (m + n)).eval x =
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
        ((standardLubinTatePolynomialIterateOverSeparableClosure
          F π n).eval x) := by
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      standardLubinTatePolynomialIterate_eval₂_add F π
        ((algebraMap K (SeparableClosure K)).comp
          (algebraMap F.valuationSubring K))
        m n x

theorem standardLubinTatePrimitivePolynomialOverField_eval₂
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommRing A] (φ : K →+* A)
    (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePrimitivePolynomialOverField F π n) =
      Polynomial.eval₂
          (φ.comp (algebraMap F.valuationSubring K)) x
          (standardLubinTatePolynomialIterate F π n) ^
          (Nat.card F.residueField - 1) +
        φ (π : K) := by
  rw [standardLubinTatePrimitivePolynomialOverField_formula,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_map, Polynomial.eval₂_C]

theorem chosenStandardLubinTatePrimitiveRoot_equation
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) ^
        (Nat.card F.residueField - 1) +
      algebraMap K (SeparableClosure K) (π : K) = 0 := by
  have hroot :=
    chosenStandardLubinTatePrimitiveRoot_isRoot hπ n
  change Polynomial.eval
      (chosenStandardLubinTatePrimitiveRoot hπ n)
      ((standardLubinTatePrimitivePolynomialOverField F π n).map
        (algebraMap K (SeparableClosure K))) = 0 at hroot
  rw [Polynomial.eval_map,
    standardLubinTatePrimitivePolynomialOverField_eval₂] at hroot
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      hroot

theorem chosenStandardLubinTatePrimitiveRoot_iterate_succ_eq_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n + 1)).eval
      (chosenStandardLubinTatePrimitiveRoot hπ n) = 0 := by
  let φ : F.valuationSubring →+* SeparableClosure K :=
    (algebraMap K (SeparableClosure K)).comp
      (algebraMap F.valuationSubring K)
  let x := chosenStandardLubinTatePrimitiveRoot hπ n
  have hfactor := congrArg
    (Polynomial.eval₂ φ x)
    (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [Polynomial.eval₂_mul] at hfactor
  have hQ :
      Polynomial.eval₂ φ x
          (standardLubinTatePrimitivePolynomial F π n) = 0 := by
    have hroot :=
      chosenStandardLubinTatePrimitiveRoot_isRoot hπ n
    simpa [Polynomial.IsRoot,
      standardLubinTatePrimitivePolynomialOverField,
      Polynomial.eval_map, Polynomial.eval₂_map, φ, x] using hroot
  rw [hQ, mul_zero] at hfactor
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval,
    φ, x] using hfactor

theorem chosenStandardLubinTatePrimitiveRoot_iterate_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
        (chosenStandardLubinTatePrimitiveRoot hπ n) ≠ 0 := by
  intro hzero
  have hequation :=
    chosenStandardLubinTatePrimitiveRoot_equation hπ n
  rw [hzero, zero_pow, zero_add] at hequation
  · apply hπ.ne_zero
    apply (algebraMap K (SeparableClosure K)).injective
    simpa using hequation
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

theorem chosenStandardLubinTatePrimitiveRoot_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    chosenStandardLubinTatePrimitiveRoot hπ n ≠ 0 := by
  intro hzero
  apply chosenStandardLubinTatePrimitiveRoot_iterate_ne_zero hπ n
  rw [hzero,
    standardLubinTatePolynomialIterateOverSeparableClosure,
    Polynomial.eval_zero_map,
    standardLubinTatePolynomialIterate_eval_zero,
    map_zero]

theorem chosenStandardLubinTatePrimitivePredecessor_isRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {m n : ℕ} (hmn : m ≤ n) :
    let y :=
      (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n - m)).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n)
    ((standardLubinTatePrimitivePolynomialOverField F π m).map
      (algebraMap K (SeparableClosure K))).IsRoot y := by
  let y :=
    (standardLubinTatePolynomialIterateOverSeparableClosure
      F π (n - m)).eval
        (chosenStandardLubinTatePrimitiveRoot hπ n)
  have hyIterate :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
          y =
        (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) := by
    calc
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
          y =
          (standardLubinTatePolynomialIterateOverSeparableClosure
            F π (m + (n - m))).eval
              (chosenStandardLubinTatePrimitiveRoot hπ n) :=
        (standardLubinTatePolynomialIterateOverSeparableClosure_eval_add
          F π m (n - m)
          (chosenStandardLubinTatePrimitiveRoot hπ n)).symm
      _ =
          (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
            (chosenStandardLubinTatePrimitiveRoot hπ n) := by
        rw [Nat.add_sub_of_le hmn]
  have hyEquation :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
            y ^ (Nat.card F.residueField - 1) +
        algebraMap K (SeparableClosure K) (π : K) = 0 := by
    rw [hyIterate]
    exact chosenStandardLubinTatePrimitiveRoot_equation hπ n
  change Polynomial.eval y
      ((standardLubinTatePrimitivePolynomialOverField F π m).map
        (algebraMap K (SeparableClosure K))) = 0
  rw [Polynomial.eval_map,
    standardLubinTatePrimitivePolynomialOverField_eval₂]
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      hyEquation

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Adele.Coordinates
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

noncomputable def relativeAdeleCoefficientLinearEquiv :
    RelativeAdeleRing K L ≃ₗ[
      NumberField.AdeleRing (𝓞 K) K]
      (RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K) :=
  (relativeAdeleBasis (K := K) (L := L)).equivFun

omit [NumberField L] in
@[simp]
theorem relativeAdeleCoefficientLinearEquiv_apply
    (z : RelativeAdeleRing K L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    relativeAdeleCoefficientLinearEquiv
        (K := K) (L := L) z i =
      relativeAdeleCoefficient
        (K := K) (L := L) z i :=
  rfl

noncomputable def relativeAdeleOfCoefficients
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K) :
    RelativeAdeleRing K L :=
  (relativeAdeleCoefficientLinearEquiv
    (K := K) (L := L)).symm a

omit [NumberField L] in
@[simp]
theorem relativeAdeleCoefficient_ofCoefficients
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    relativeAdeleCoefficient
        (K := K) (L := L)
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) i =
      a i := by
  change
    relativeAdeleCoefficientLinearEquiv
        (K := K) (L := L)
        ((relativeAdeleCoefficientLinearEquiv
          (K := K) (L := L)).symm a) i =
      a i
  rw [LinearEquiv.apply_symm_apply]

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfCoefficients_coefficients
    (z : RelativeAdeleRing K L) :
    relativeAdeleOfCoefficients
        (K := K) (L := L)
        (relativeAdeleCoefficient
          (K := K) (L := L) z) =
      z := by
  change
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).symm
        (relativeAdeleCoefficientLinearEquiv
          (K := K) (L := L) z) = z
  exact
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).symm_apply_apply z

omit [NumberField L] in

theorem relativeAdeleOfCoefficients_finiteComponent
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (a i).2 w ⊗ₜ[K]
          relativeExtensionBasis
            (K := K) (L := L) i := by
  rw [relativeAdeleFiniteComponent_eq_sum_tmul_coefficients]
  apply Finset.sum_congr rfl
  intro i _
  rw [relativeAdeleCoefficient_ofCoefficients]

omit [NumberField L] in

theorem relativeAdeleOfCoefficients_infiniteComponent
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (a i).1 w ⊗ₜ[K]
          relativeExtensionBasis
            (K := K) (L := L) i := by
  rw [relativeAdeleInfiniteComponent_eq_sum_tmul_coefficients]
  apply Finset.sum_congr rfl
  intro i _
  rw [relativeAdeleCoefficient_ofCoefficients]

noncomputable def relativeIdeleOfCoefficientFamilies
    (a b :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (hab :
      relativeAdeleOfCoefficients
          (K := K) (L := L) a *
        relativeAdeleOfCoefficients
          (K := K) (L := L) b = 1) :
    RelativeIdeleGroup K L :=
  Units.mkOfMulEqOne
    (relativeAdeleOfCoefficients
      (K := K) (L := L) a)
    (relativeAdeleOfCoefficients
      (K := K) (L := L) b)
    hab

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfCoefficientFamilies_coe
    (a b :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (hab :
      relativeAdeleOfCoefficients
          (K := K) (L := L) a *
        relativeAdeleOfCoefficients
          (K := K) (L := L) b = 1) :
    ((relativeIdeleOfCoefficientFamilies
        (K := K) (L := L) a b hab :
      RelativeIdeleGroup K L) :
        RelativeAdeleRing K L) =
      relativeAdeleOfCoefficients
        (K := K) (L := L) a :=
  Units.val_mkOfMulEqOne hab
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Adele.LocalComponents
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

omit [NumberField L] in

@[simp]
theorem relativeAdeleFiniteComponent_basis_repr
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K))
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (Algebra.TensorProduct.basis
        (w.adicCompletion K)
        (relativeExtensionBasis
          (K := K) (L := L))).repr
        (relativeAdeleFiniteComponent
          (K := K) (L := L) w z) i =
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2 w := by
  classical
  rw [relativeAdeleFiniteComponent_eq_sum_tmul_coefficients]
  simp [relativeExtensionBasis, Finsupp.single_apply]

omit [NumberField L] in

@[simp]
theorem relativeAdeleInfiniteComponent_basis_repr
    (z : RelativeAdeleRing K L)
    (w : InfinitePlace K)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (Algebra.TensorProduct.basis
        w.Completion
        (relativeExtensionBasis
          (K := K) (L := L))).repr
        (relativeAdeleInfiniteComponent
          (K := K) (L := L) w z) i =
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).1 w := by
  classical
  rw [relativeAdeleInfiniteComponent_eq_sum_tmul_coefficients]
  simp [relativeExtensionBasis, Finsupp.single_apply]

omit [NumberField L] in

theorem relativeAdele_ext_of_components
    {x y : RelativeAdeleRing K L}
    (hinfinite :
      ∀ w : InfinitePlace K,
        relativeAdeleInfiniteComponent
            (K := K) (L := L) w x =
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w y)
    (hfinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        relativeAdeleFiniteComponent
            (K := K) (L := L) w x =
          relativeAdeleFiniteComponent
            (K := K) (L := L) w y) :
    x = y := by
  apply
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).injective
  funext i
  apply Prod.ext
  · funext w
    have h :=
      congrArg
        (fun z =>
          (Algebra.TensorProduct.basis
            w.Completion
            (relativeExtensionBasis
              (K := K) (L := L))).repr z i)
        (hinfinite w)
    change (relativeAdeleCoefficient (K := K) (L := L) x i).1 w =
      (relativeAdeleCoefficient (K := K) (L := L) y i).1 w
    simpa using h
  · apply DFunLike.coe_injective
    funext w
    have h :=
      congrArg
        (fun z =>
          (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr z i)
        (hfinite w)
    change (relativeAdeleCoefficient (K := K) (L := L) x i).2 w =
      (relativeAdeleCoefficient (K := K) (L := L) y i).2 w
    simpa using h

abbrev RelativeLocalTensorFamily :=
  (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ×
    (∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ)

def relativeIdeleLocalComponents :
    RelativeIdeleGroup K L →*
      RelativeLocalTensorFamily (K := K) (L := L) where
  toFun z :=
    ⟨fun w =>
        RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w z,
      fun w =>
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z⟩
  map_one' := by
    apply Prod.ext
    · funext w
      exact map_one
        (RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w)
    · funext w
      exact map_one
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w)
  map_mul' x y := by
    apply Prod.ext
    · funext w
      exact map_mul
        (RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w) x y
    · funext w
      exact map_mul
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w) x y

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeIdeleLocalComponents_infinite
    (z : RelativeIdeleGroup K L)
    (w : InfinitePlace K) :
    (relativeIdeleLocalComponents
      (K := K) (L := L) z).1 w =
      RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z :=
  rfl

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeIdeleLocalComponents_finite
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeIdeleLocalComponents
      (K := K) (L := L) z).2 w =
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z :=
  rfl

omit [NumberField L] in

theorem relativeIdeleLocalComponents_injective :
    Function.Injective
      (relativeIdeleLocalComponents
        (K := K) (L := L)) := by
  intro x y hxy
  apply Units.ext
  apply relativeAdele_ext_of_components
  · intro w
    have h := congrArg (fun z => z.1 w) hxy
    exact congrArg Units.val h
  · intro w
    have h := congrArg (fun z => z.2 w) hxy
    exact congrArg Units.val h
end
end


-- ValuedFieldTheory.LocalField.Analytic.FieldUnitLogUniqueness
section
noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem residueField_card_sub_one_ne_zero
    (F : CompleteDVF K) [Finite F.residueField] :
    Nat.card F.residueField - 1 ≠ 0 := by
  classical
  let := Fintype.ofFinite F.residueField
  have hunitpos : 0 < Fintype.card F.residueFieldˣ :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hpos : 0 < Nat.card F.residueField - 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using hunitpos
  exact ne_of_gt hpos

theorem residueRootsOfUnity_fieldUnitHom_pow_card_sub_one_eq_one
    (F : CompleteDVF K) [Finite F.residueField]
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1) = 1 := by
  have hζ :
      (ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1) = 1 :=
    ζ.property
  let ι :=
    CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
  calc
    ι (ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1) =
        ι ((ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1)) :=
      (ι.map_pow (ζ : F.valuationSubringˣ)
        (Nat.card F.residueField - 1)).symm
    _ = ι 1 := by rw [hζ]
    _ = 1 := ι.map_one

theorem monoidHom_toMultiplicative_residueRoot_eq_one
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (F : CompleteDVF K) [Finite F.residueField]
    (φ : Kˣ →* Multiplicative A)
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)) = 1 := by
  apply (pow_eq_one_iff_left
    (M := Multiplicative A)
    (a := φ
      (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)))
    (residueField_card_sub_one_ne_zero (K := K) F)).1
  calc
    φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1) =
        φ ((CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1)) :=
      (φ.map_pow _ _).symm
    _ = φ 1 := by
      rw [residueRootsOfUnity_fieldUnitHom_pow_card_sub_one_eq_one (K := K) F ζ]
    _ = 1 := φ.map_one

theorem monoidHom_toMultiplicative_ext_of_agree_principalUnits_and_uniformizer
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (F : CompleteDVF K) [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (φ ψ : Kˣ →* Multiplicative A)
    (hprincipal :
      ∀ u : (CompleteDVF.higherPrincipalUnitGroup F) 1,
        φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (u : F.valuationSubringˣ)) =
          ψ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (u : F.valuationSubringˣ)))
    (huniformizer : φ ϖ = ψ ϖ) :
    φ = ψ := by
  ext x
  rcases
      CompleteDVF.higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
        (F := F) V hzero hϖ x with
    ⟨ζ, p, m, hx⟩
  rw [hx]
  have hζφ :
      φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 :=
    monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F φ ζ
  have hζψ :
      ψ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 :=
    monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F ψ ζ
  have hϖm : φ (ϖ ^ m) = ψ (ϖ ^ m) := by
    rw [map_zpow, map_zpow, huniformizer]
  simp [hζφ, hζψ, hprincipal p, hϖm]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end

