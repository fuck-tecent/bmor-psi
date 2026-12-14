import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book070LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book071LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book072LocalClassFieldTheory

-- ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitStructure
section
noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

noncomputable def chosenFieldUnitsStructure_mixedCharacteristic
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative ℤ ×
          (Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
            Multiplicative
      (ZMod (F.residueCharacteristic ^ a) ×
                (Fin d → ℤ_[F.residueCharacteristic]))) ≃ₜ* Kˣ := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact ⟨a,
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsContinuousMulEquivUniformizerRootsPrincipalUnitsOfWithZeroValuation
      v hπ
      (Multiplicative
        (ZMod (F.residueCharacteristic ^ a) ×
          (Fin d → ℤ_[F.residueCharacteristic]))) e⟩

noncomputable def chosenFirstPrincipalUnitStructure_equalCharacteristic
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative (ℕ → ℤ_[F.residueCharacteristic]) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (Valued.v : Valuation K
        (WithZero (Multiplicative ℤ))) := by
    change ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v
    infer_instance
  let E :=
    (CompleteDVF.higherPrincipalUnitGroup.iwasawaGlobalAdicPrincipalUnitsContinuousAddEquiv
      F hπ).trans
      (CompleteDVF.higherPrincipalUnitGroup.adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation
        v)
  let I := iwasawaPadicIntProductContinuousAddEquivNat
    F.residueCharacteristic
    (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F)
    F.residueCharacteristic_prime.pos
    Module.finrank_pos
  let eAdd : (ℕ → ℤ_[F.residueCharacteristic]) ≃ₜ+
      Additive
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) :=
    I.symm.trans E
  exact LocalFieldTheory.DiscreteValuationField.continuousMulEquivOfAdditiveTarget eAdd

noncomputable def chosenFieldUnitsStructure_equalCharacteristic
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative ℤ ×
        (Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
          Multiplicative (ℕ → ℤ_[F.residueCharacteristic])) ≃ₜ* Kˣ := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let ePrincipal :=
    chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsContinuousMulEquivUniformizerRootsPrincipalUnitsOfWithZeroValuation
      v hπ (Multiplicative (ℕ → ℤ_[F.residueCharacteristic])) ePrincipal

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.Padic.UnitDecomposition
section
open scoped Topology

noncomputable section

namespace LocalFieldTheory
namespace Padic

open scoped WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

theorem padicDVRValuation_surjective
    (p : ℕ) [Fact p.Prime] :
    Function.Surjective (padicDVRValuation p) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  let π :=
    valuation_exists_uniformizer ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) |>.choose
  have hπ :
      padicDVRValuation p π =
        WithZero.exp (-1 : ℤ) :=
    valuation_exists_uniformizer ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) |>.choose_spec
  refine ⟨π ^ (- WithZero.log y), ?_⟩
  rw [map_zpow₀ (padicDVRValuation p) π (- WithZero.log y)]
  rw [hπ]
  rw [← WithZero.exp_zsmul]
  simpa using WithZero.exp_log hy

local instance padicDVRResidueFinite
    (p : ℕ) [Fact p.Prime] :
    Finite
      (IsLocalRing.ResidueField
        (padicDVRValuation p).valuationSubring) := by
  simpa [padicCompleteDVF] using
    padicCompleteDVF_residueField_finite p

noncomputable def padicResidueEquivZMod
    (p : ℕ) [Fact p.Prime] :
    (LocalField.ofWithZeroValuation
      (padicDVRValuation p)).residueField ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv
      (padicIntEquivValuationSubring p)).symm.trans
    (padicIntResidueFieldEquivZMod p)

theorem padic_residueCharacteristic_eq
    (p : ℕ) [Fact p.Prime] :
    (LocalField.ofWithZeroValuation
      (padicDVRValuation p)).residueCharacteristic = p := by
  let F :=
    LocalField.ofWithZeroValuation
      (padicDVRValuation p)
  let e : F.residueField ≃+* ZMod p :=
    padicResidueEquivZMod p
  have : CharP F.residueField p := by
    constructor
    intro n
    rw [← e.injective.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff (ZMod p) p n
  exact ringChar.eq F.residueField p

theorem padicDVRValued_uniformSpace_eq_standard
    (p : ℕ) [Fact p.Prime] :
    (Valued.mk' (padicDVRValuation p)).toUniformSpace =
      (inferInstance : UniformSpace ℚ_[p]) := by
  let v := padicDVRValuation p
  let standard : Valued ℚ_[p] NNReal :=
    NormedField.toValued
  let w : Valuation ℚ_[p] NNReal := standard.v
  have hvw : v.IsEquiv w := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    change v x ≤ 1 ↔ ‖x‖₊ ≤ 1
    rw [LocalField.padicDVRValuation_le_one_iff_norm_le_one]
    change
      (↑‖x‖₊ : ℝ) ≤ (↑(1 : NNReal) : ℝ) ↔ ‖x‖₊ ≤ 1
    exact NNReal.coe_le_coe
  have hmk :
      (Valued.mk' v).toUniformSpace =
        (Valued.mk' w).toUniformSpace := by
    apply le_antisymm
    · rw [le_iff_uniformContinuous_id]
      simpa using hvw.symm.uniformContinuous
    · rw [le_iff_uniformContinuous_id]
      simpa using hvw.uniformContinuous
  have hstandard :
      standard.toUniformSpace =
        (Valued.mk' w).toUniformSpace :=
    (@Valued.toUniformSpace_eq ℚ_[p] _ NNReal _ standard).trans
      (@Valued.toUniformSpace_eq ℚ_[p] _ NNReal _
        (Valued.mk' w)).symm
  exact hmk.trans hstandard.symm

theorem padic_finrank_eq_one
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p] = 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  dsimp only
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨RingHom.injective _, ?_⟩
  let direct : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  let restricted : Valued ℚ_[p] F.mrangeValueGroup :=
    CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  have hrestricted :
      @IsUniformInducing
        ℚ_[F.residueCharacteristic] ℚ_[p]
        inferInstance restricted.toUniformSpace
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) := by
    let : Valued ℚ_[p] F.mrangeValueGroup := restricted
    change IsUniformInducing
      (fun x : ℚ_[F.residueCharacteristic] =>
        ((F.qpadicNumbersEquivQpadicClosureSubfield x :
          F.qpadicClosureSubfield) : ℚ_[p]))
    exact isUniformEmbedding_subtype_val.isUniformInducing.comp
      F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing
  have huniform :
      direct.toUniformSpace = restricted.toUniformSpace := by
    change
      (Valued.mk' v).toUniformSpace =
        (CompleteDVF.mrangeRestrictValued
          (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  have hUR :
      (PseudoMetricSpace.toUniformSpace : UniformSpace ℚ_[p]) =
        restricted.toUniformSpace :=
    (padicDVRValued_uniformSpace_eq_standard p).symm.trans huniform
  have hclosed :
      @IsClosed ℚ_[p] restricted.toTopologicalSpace
        (Set.range
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p])) := by
    have hembedding :
        @IsUniformEmbedding
          ℚ_[F.residueCharacteristic] ℚ_[p]
          inferInstance restricted.toUniformSpace
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) :=
      ⟨hrestricted, RingHom.injective _⟩
    exact hembedding.isClosedEmbedding.isClosed_range
  have hratDense :
      @DenseRange ℚ_[p] restricted.toTopologicalSpace
        ℚ ((↑) : ℚ → ℚ_[p]) := by
    have htop :
        (PseudoMetricSpace.toUniformSpace :
          UniformSpace ℚ_[p]).toTopologicalSpace =
            restricted.toTopologicalSpace :=
      congrArg (fun U : UniformSpace ℚ_[p] => U.toTopologicalSpace) hUR
    let P := fun T : TopologicalSpace ℚ_[p] =>
      @DenseRange ℚ_[p] T ℚ ((↑) : ℚ → ℚ_[p])
    exact (congrArg P htop).mp (Padic.denseRange_ratCast p)
  have hdense :
      @DenseRange ℚ_[p] restricted.toTopologicalSpace
        ℚ_[F.residueCharacteristic]
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) := by
    apply DenseRange.of_comp
      (g := ((↑) : ℚ → ℚ_[F.residueCharacteristic]))
    have hcomp :
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) ∘
            ((↑) : ℚ → ℚ_[F.residueCharacteristic]) =
          ((↑) : ℚ → ℚ_[p]) := by
      funext q
      simpa only [Function.comp_apply] using
        (map_ratCast
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) q)
    rw [hcomp]
    exact hratDense
  rw [← Set.range_eq_univ]
  exact hclosed.closure_eq.symm.trans hdense.closure_range

noncomputable def padicFreeContinuousAddEquivOfEq
    (p q d : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q = p) (hd : d = 1) :
    (Fin d → ℤ_[q]) ≃ₜ+ ℤ_[p] := by
  subst q
  subst d
  exact
    { AddEquiv.funUnique (Fin 1) ℤ_[p] with
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun _ => continuous_id }

noncomputable def padicFreeContinuousAddEquiv
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    (Fin d → ℤ_[F.residueCharacteristic]) ≃ₜ+ ℤ_[p] := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let q := F.residueCharacteristic
  let d := Module.finrank ℚ_[q] ℚ_[p]
  change (Fin d → ℤ_[q]) ≃ₜ+ ℤ_[p]
  have hq : q = p := by
    simpa [q, F, v] using padic_residueCharacteristic_eq p
  have hd : d = 1 := by
    simpa [d, F, v] using padic_finrank_eq_one p
  exact padicFreeContinuousAddEquivOfEq p q d hq hd

theorem padicIntEquivValuationSubring_coe
    (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    ((padicIntEquivValuationSubring p z :
      (padicDVRValuation p).valuationSubring) : ℚ_[p]) =
        (z : ℚ_[p]) := by
  rfl

theorem padicIntEquivValuationSubring_symm_coe
    (p : ℕ) [Fact p.Prime]
    (z : (padicDVRValuation p).valuationSubring) :
    (((padicIntEquivValuationSubring p).symm z : ℤ_[p]) : ℚ_[p]) =
      (z : ℚ_[p]) := by
  calc
    (((padicIntEquivValuationSubring p).symm z : ℤ_[p]) : ℚ_[p]) =
        ((padicIntEquivValuationSubring p
          ((padicIntEquivValuationSubring p).symm z) :
            (padicDVRValuation p).valuationSubring) : ℚ_[p]) := by
      symm
      exact padicIntEquivValuationSubring_coe p _
    _ = (z : ℚ_[p]) := by
      rw [RingEquiv.apply_symm_apply]

noncomputable def padicIntValuationSubringContinuousMulEquiv
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    ℤ_[p] ≃ₜ* v.valuationSubring := by
  let v := padicDVRValuation p
  let e := padicIntEquivValuationSubring p
  exact
    { e.toMulEquiv with
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact isometry_subtype_coe.continuous.congr fun z =>
          padicIntEquivValuationSubring_coe p z
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact isometry_subtype_coe.continuous.congr fun z =>
          (padicIntEquivValuationSubring_symm_coe p z).symm }

noncomputable def continuousMultiplicativeEquivOfAddEquiv
    {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ+ B) :
    Multiplicative A ≃ₜ* Multiplicative B :=
  { e.toAddEquiv.toMultiplicative with
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

noncomputable def prodMultiplicativeContinuousMulEquiv
    (A B : Type*) [AddZeroClass A] [AddZeroClass B]
    [TopologicalSpace A] [TopologicalSpace B] :
    Multiplicative (A × B) ≃ₜ*
      Multiplicative A × Multiplicative B :=
  { MulEquiv.prodMultiplicative A B with
    continuous_toFun := continuous_fst.prodMk continuous_snd
    continuous_invFun := continuous_fst.prodMk continuous_snd }

noncomputable def continuousMulEquivProdCongr
    {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [MulOneClass A] [MulOneClass B] [MulOneClass C] [MulOneClass D]
    (e : A ≃ₜ* B) (f : C ≃ₜ* D) :
    A × C ≃ₜ* B × D :=
  { MulEquiv.prodCongr e.toMulEquiv f.toMulEquiv with
    continuous_toFun :=
      (e.continuous_toFun.comp continuous_fst).prodMk
        (f.continuous_toFun.comp continuous_snd)
    continuous_invFun :=
      (e.continuous_invFun.comp continuous_fst).prodMk
        (f.continuous_invFun.comp continuous_snd) }

noncomputable def continuousMulEquivProdAssoc
    (A B C : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [MulOneClass A] [MulOneClass B] [MulOneClass C] :
    (A × B) × C ≃ₜ* A × (B × C) :=
  { MulEquiv.prodAssoc with
    continuous_toFun :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    continuous_invFun :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd) }

noncomputable abbrev padicPrincipalUnitDirectTopology
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    TopologicalSpace
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1) := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact inferInstance

noncomputable abbrev padicPrincipalUnitStandardTopology
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    TopologicalSpace
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1) := by
  exact inferInstance

theorem padicPrincipalUnitDirectTopology_eq_standard
    (p : ℕ) [Fact p.Prime] :
    padicPrincipalUnitDirectTopology p =
      padicPrincipalUnitStandardTopology p := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let liftTopology := fun T : TopologicalSpace ℚ_[p] => by
    letI : TopologicalSpace ℚ_[p] := T
    exact (inferInstance : TopologicalSpace U)
  unfold padicPrincipalUnitDirectTopology
    padicPrincipalUnitStandardTopology
  change
    liftTopology (Valued.mk' v).toTopologicalSpace =
      liftTopology PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact congrArg liftTopology
    (congrArg (fun U : UniformSpace ℚ_[p] => U.toTopologicalSpace)
      (padicDVRValued_uniformSpace_eq_standard p))

noncomputable def padicPrincipalDataDirect
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
      Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    v (padicDVRValuation_surjective p)

noncomputable def padicPrincipalMulData
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact ⟨(padicPrincipalDataDirect p).1,
    (padicPrincipalDataDirect p).2.toMulEquiv⟩

noncomputable def padicPrincipalData
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let direct : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) := direct
  let raw :=
    LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v (padicDVRValuation_surjective p)
  let directTopology : TopologicalSpace U := inferInstance
  let standardTopology : TopologicalSpace U :=
    padicPrincipalUnitStandardTopology p
  have hdirect :
      directTopology = padicPrincipalUnitDirectTopology p := by
    unfold directTopology padicPrincipalUnitDirectTopology
    rfl
  have htop : directTopology = standardTopology :=
    hdirect.trans (padicPrincipalUnitDirectTopology_eq_standard p)
  let P : TopologicalSpace U → Type := fun T => by
    letI : TopologicalSpace U := T
    exact Σ a : ℕ,
      @ContinuousMulEquiv
        (Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])))
        (inferInstance : TopologicalSpace (Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic]))))
        U
        T
        (inferInstance : Mul (Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic]))))
        (inferInstance : Mul U)
  have hraw : P directTopology := raw
  have hstandard : P standardTopology :=
    (congrArg P htop).mp hraw
  exact hstandard

noncomputable abbrev padicUnitFiniteFactor
    (p : ℕ) [Fact p.Prime] : Type :=
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  Multiplicative
      (ZMod (Nat.card F.residueField - 1)) ×
    Multiplicative
      (ZMod
        (F.residueCharacteristic ^ (padicPrincipalData p).1))

noncomputable def padicUnitDecomposition
    (p : ℕ) [Fact p.Prime] :
    padicUnitFiniteFactor p × Multiplicative ℤ_[p] ≃ₜ*
      ℤ_[p]ˣ := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
  let a := (padicPrincipalData p).1
  let RootCyc :=
    Multiplicative
      (ZMod (Nat.card F.residueField - 1))
  let FinCyc :=
    Multiplicative (ZMod (F.residueCharacteristic ^ a))
  let Free :=
    Fin d → ℤ_[F.residueCharacteristic]
  let RootGroup :=
    CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
      F.toCompleteDVF
  let U :=
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  change (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
    ℤ_[p]ˣ
  let rootsAlg : RootCyc ≃* RootGroup := by
    letI : Valued ℚ_[p]
        (MonoidHom.mrange
          F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        F.toCompleteDVF
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityContinuousMulEquivZMod
        F.toCompleteDVF).toMulEquiv
  letI : Finite RootGroup :=
    Finite.of_equiv F.residueFieldˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
        F.toCompleteDVF).symm.toEquiv
  letI : Finite RootCyc :=
    Finite.of_equiv RootGroup rootsAlg.symm.toEquiv
  letI : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _
      F.residueCharacteristic_prime.ne_zero⟩
  let roots : RootCyc ≃ₜ* RootGroup :=
    { rootsAlg with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let principalRaw : Multiplicative (ZMod
      (F.residueCharacteristic ^ a) × Free) ≃ₜ* U := by
    exact (padicPrincipalData p).2
  let principalSplit : FinCyc × Multiplicative Free ≃ₜ* U :=
    (prodMultiplicativeContinuousMulEquiv
      (ZMod (F.residueCharacteristic ^ a)) Free).symm.trans
        principalRaw
  let free :
      Multiplicative Free ≃ₜ* Multiplicative ℤ_[p] :=
    continuousMultiplicativeEquivOfAddEquiv
      (padicFreeContinuousAddEquiv p)
  let principal :
      FinCyc × Multiplicative ℤ_[p] ≃ₜ* U :=
    (continuousMulEquivProdCongr
      (ContinuousMulEquiv.refl FinCyc) free.symm).trans
        principalSplit
  let factors : (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
      RootGroup × U :=
    (continuousMulEquivProdAssoc
      RootCyc FinCyc (Multiplicative ℤ_[p])).trans
        (continuousMulEquivProdCongr roots principal)
  let unitsAlg : RootGroup × U ≃*
      F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F.toCompleteDVF
  let totalAlg :
      (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃*
        F.valuationSubringˣ :=
    factors.toMulEquiv.trans unitsAlg
  have hUnitsAlg : Continuous unitsAlg := by
    have hmul : Continuous (fun z : RootGroup × U =>
        (z.1 : F.valuationSubringˣ) *
          (z.2 : F.valuationSubringˣ)) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    refine hmul.congr ?_
    intro z
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply
        F.toCompleteDVF z).symm
  have hTotal : Continuous totalAlg :=
    hUnitsAlg.comp factors.continuous_toFun
  let total :
      (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
      totalAlg hTotal
  let integral :
      ℤ_[p]ˣ ≃ₜ* F.valuationSubringˣ := by
    exact Units.mapContinuousMulEquiv
      (padicIntValuationSubringContinuousMulEquiv p)
  exact total.trans integral.symm

noncomputable instance padicUnitFiniteFactor_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (padicUnitFiniteFactor p) := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let a := (padicPrincipalData p).1
  change Finite
    (Multiplicative
        (ZMod (Nat.card F.residueField - 1)) ×
      Multiplicative
        (ZMod (F.residueCharacteristic ^ a)))
  let : NeZero (Nat.card F.residueField - 1) :=
    ⟨by
      have hcard : 1 < Nat.card F.residueField :=
        Finite.one_lt_card
      omega⟩
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  infer_instance

end Padic
end LocalFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Basic
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.Padic

namespace ProfiniteUnitDecomposition.Internal

instance primeFact (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

end ProfiniteUnitDecomposition.Internal

noncomputable def continuousMulEquivPiCongr
    {ι : Type*} {A B : ι → Type*}
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → TopologicalSpace (B i)]
    [(i : ι) → Mul (A i)] [(i : ι) → Mul (B i)]
    (e : (i : ι) → A i ≃ₜ* B i) :
    ((i : ι) → A i) ≃ₜ* ((i : ι) → B i) :=
  { MulEquiv.piCongrRight fun i => (e i).toMulEquiv with
    continuous_toFun :=
      continuous_pi fun i =>
        (e i).continuous_toFun.comp (continuous_apply i)
    continuous_invFun :=
      continuous_pi fun i =>
        (e i).continuous_invFun.comp (continuous_apply i) }

noncomputable def continuousMulEquivPiProd
    {ι : Type*} (A B : ι → Type*)
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → TopologicalSpace (B i)]
    [(i : ι) → Mul (A i)] [(i : ι) → Mul (B i)] :
    ((i : ι) → A i × B i) ≃ₜ*
      ((i : ι) → A i) × ((i : ι) → B i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun i =>
      continuous_fst.comp (continuous_apply i)).prodMk
        (continuous_pi fun i =>
          continuous_snd.comp (continuous_apply i))
  continuous_invFun :=
    continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)

noncomputable def continuousPiMultiplicative
    {ι : Type*} (A : ι → Type*)
    [(i : ι) → TopologicalSpace (A i)]
    [(i : ι) → Add (A i)] :
    Multiplicative ((i : ι) → A i) ≃ₜ*
      ((i : ι) → Multiplicative (A i)) :=
  { MulEquiv.piMultiplicative A with
    continuous_toFun :=
      continuous_pi fun i => continuous_apply i
    continuous_invFun :=
      continuous_pi fun i => continuous_apply i }

noncomputable abbrev CyclotomicFinitePart :=
  (p : Nat.Primes) → padicUnitFiniteFactor p.1

end KummerTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Local
section
open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open LocalFieldTheory.Padic

noncomputable def localDecomposition :
    ((p : Nat.Primes) →
      padicUnitFiniteFactor p.1 × Multiplicative ℤ_[p.1]) ≃ₜ*
    ((p : Nat.Primes) → ℤ_[p.1]ˣ) :=
  continuousMulEquivPiCongr fun p =>
    padicUnitDecomposition p.1

end KummerTheory.ProfiniteUnitDecomposition.Internal
end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.FamilyClassAxiom
section
open scoped BigOperators

noncomputable section

namespace LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open LocalClassFieldTheory
open LocalFieldTheory

universe uι

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
variable {ι : Type uι} [Fintype ι]

noncomputable def localBlockFamilyHerbrandH0EquivNormQuotients
    (d : ι → LocalPlaceDatum K L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI _extensionAlgebra : ∀ i,
        Algebra K (d i).extension.1.Completion :=
      fun i ↦ AbsoluteValue.extensionCompletionAlgebra
        (K := K) (d i).extension.1
    letI _extensionSmul : ∀ i,
        SMul K (d i).extension.1.Completion :=
      fun i ↦ (inferInstance :
        Algebra K (d i).extension.1.Completion).toSMul
    letI _completionAlgebra : ∀ i,
        Algebra (d i).base.Completion
          (d i).extension.1.Completion :=
      fun i ↦ AbsoluteValue.completionAlgebra
        (d i).base (d i).extension.1
        (d i).extension.2
    letI _globalAlgebra : ∀ i,
        Algebra K
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionGlobalAlgebra
        (d i).base (d i).extension
    letI _scalarTower : ∀ i,
        IsScalarTower K (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionIsScalarTower
        (d i).base (d i).extension
    letI _localizedFinite : ∀ i,
        FiniteDimensional (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionModuleFinite
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _localizedGalois : ∀ i,
        IsGalois (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ HilbertRamification.algebraicLocalization_isGalois
        (d i).base (d i).extension
    letI _localAction : ∀ i,
        MulDistribMulAction
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ :=
      fun i ↦ decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _blockAction : ∀ i,
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) :=
      fun i ↦ inducedMulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
    letI _familyAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalBlockFamily d) :=
      piMulDistribMulAction (L ≃ₐ[K] L)
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension)
    letI _decompositionFintype : ∀ i,
        Fintype
          (absoluteValueDecompositionGroup K
            (d i).extension.1) :=
      fun _ ↦ Fintype.ofFinite _
    HerbrandH0 (L ≃ₐ[K] L)
        (LocalBlockFamily d) ≃*
      ∀ i, NormQuotient
        (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) := by
  letI extensionAlgebra : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  letI extensionSmul : ∀ i,
      SMul K (d i).extension.1.Completion :=
    fun i ↦ (extensionAlgebra i).toSMul
  letI completionAlgebra : ∀ i,
      Algebra (d i).base.Completion
        (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  letI globalAlgebra : ∀ i,
      Algebra K
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionGlobalAlgebra
      (d i).base (d i).extension
  letI scalarTower : ∀ i,
      IsScalarTower K (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionIsScalarTower
      (d i).base (d i).extension
  letI localizedFinite : ∀ i,
      FiniteDimensional (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionModuleFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension
  letI localizedGalois : ∀ i,
      IsGalois (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ HilbertRamification.algebraicLocalization_isGalois
      (d i).base (d i).extension
  letI localAction : ∀ i,
      MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  letI blockAction : ∀ i,
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K
        (d i).extension.1)
  letI familyAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalBlockFamily d) :=
    piMulDistribMulAction (L ≃ₐ[K] L)
      (fun i ↦ LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension)
  letI decompositionFintype : ∀ i,
      Fintype
        (absoluteValueDecompositionGroup K
          (d i).extension.1) :=
    fun _ ↦ Fintype.ofFinite _
  exact
    (localBlockFamilyHerbrandH0Equiv
      d σ hgen).trans
      (MulEquiv.piCongrRight fun i ↦
        localHerbrandH0EquivNormQuotient
          (d i).base (d i).base_isNontrivial
          (d i).extension)

theorem localBlockFamilyHerbrandH0Finite
    (d : ι → LocalPlaceDatum K L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [∀ i, ValuativeRel (d i).base.Completion]
    [∀ i,
      IsNonarchimedeanLocalField
        (d i).base.Completion] :
    letI _localAction : ∀ i,
        MulDistribMulAction
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ :=
      fun i ↦ decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _blockAction : ∀ i,
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) :=
      fun i ↦ inducedMulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
    letI _familyAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalBlockFamily d) :=
      piMulDistribMulAction (L ≃ₐ[K] L)
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension)
    letI _decompositionFintype : ∀ i,
        Fintype
          (absoluteValueDecompositionGroup K
            (d i).extension.1) :=
      fun _ ↦ Fintype.ofFinite _
    Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (LocalBlockFamily d)) := by
  let extensionAlgebra : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  let extensionSmul : ∀ i,
      SMul K (d i).extension.1.Completion :=
    fun i ↦ (extensionAlgebra i).toSMul
  let completionAlgebra : ∀ i,
      Algebra (d i).base.Completion
        (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  let globalAlgebra : ∀ i,
      Algebra K
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionGlobalAlgebra
      (d i).base (d i).extension
  let scalarTower : ∀ i,
      IsScalarTower K (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionIsScalarTower
      (d i).base (d i).extension
  let localizedFinite : ∀ i,
      FiniteDimensional (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionModuleFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let localizedGalois : ∀ i,
      IsGalois (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ HilbertRamification.algebraicLocalization_isGalois
      (d i).base (d i).extension
  let localAction : ∀ i,
      MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let blockAction : ∀ i,
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K
        (d i).extension.1)
  let familyAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalBlockFamily d) :=
    piMulDistribMulAction (L ≃ₐ[K] L)
      (fun i ↦ LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension)
  let decompositionFintype : ∀ i,
      Fintype
        (absoluteValueDecompositionGroup K
          (d i).extension.1) :=
    fun _ ↦ Fintype.ofFinite _
  let localFinite : ∀ i,
      Finite
        (HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ) :=
    fun i ↦ localHerbrandH0Finite
      (d i).base (d i).base_isNontrivial
      (d i).extension σ hgen
  exact Finite.of_equiv
    (∀ i,
      HerbrandH0
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ)
    (localBlockFamilyHerbrandH0Equiv
      d σ hgen).symm.toEquiv

theorem localBlockFamilyHerbrandHMinusOneFinite
    (d : ι → LocalPlaceDatum K L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [∀ i, ValuativeRel (d i).base.Completion]
    [∀ i,
      IsNonarchimedeanLocalField
        (d i).base.Completion] :
    letI _localAction : ∀ i,
        MulDistribMulAction
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ :=
      fun i ↦ decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _blockAction : ∀ i,
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) :=
      fun i ↦ inducedMulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
    letI _familyAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalBlockFamily d) :=
      piMulDistribMulAction (L ≃ₐ[K] L)
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension)
    letI _decompositionFintype : ∀ i,
        Fintype
          (absoluteValueDecompositionGroup K
            (d i).extension.1) :=
      fun _ ↦ Fintype.ofFinite _
    Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (LocalBlockFamily d) σ) := by
  let extensionAlgebra : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  let extensionSmul : ∀ i,
      SMul K (d i).extension.1.Completion :=
    fun i ↦ (extensionAlgebra i).toSMul
  let completionAlgebra : ∀ i,
      Algebra (d i).base.Completion
        (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  let globalAlgebra : ∀ i,
      Algebra K
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionGlobalAlgebra
      (d i).base (d i).extension
  let scalarTower : ∀ i,
      IsScalarTower K (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionIsScalarTower
      (d i).base (d i).extension
  let localizedFinite : ∀ i,
      FiniteDimensional (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionModuleFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let localizedGalois : ∀ i,
      IsGalois (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ HilbertRamification.algebraicLocalization_isGalois
      (d i).base (d i).extension
  let localAction : ∀ i,
      MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let blockAction : ∀ i,
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K
        (d i).extension.1)
  let familyAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalBlockFamily d) :=
    piMulDistribMulAction (L ≃ₐ[K] L)
      (fun i ↦ LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension)
  let decompositionFintype : ∀ i,
      Fintype
        (absoluteValueDecompositionGroup K
          (d i).extension.1) :=
    fun _ ↦ Fintype.ofFinite _
  let localFinite : ∀ i,
      Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
    fun i ↦ localHerbrandHMinusOneFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension σ hgen
  exact Finite.of_equiv
    (∀ i,
      HerbrandHMinusOne
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          σ hgen))
    (localBlockFamilyHerbrandHMinusOneEquiv
      d σ hgen).symm.toEquiv

theorem localBlockFamilyHerbrandHMinusOne_card_eq_one
    (d : ι → LocalPlaceDatum K L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [∀ i, ValuativeRel (d i).base.Completion]
    [∀ i,
      IsNonarchimedeanLocalField
        (d i).base.Completion] :
    letI _localAction : ∀ i,
        MulDistribMulAction
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ :=
      fun i ↦ decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _blockAction : ∀ i,
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) :=
      fun i ↦ inducedMulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
    letI _familyAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalBlockFamily d) :=
      piMulDistribMulAction (L ≃ₐ[K] L)
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension)
    letI _decompositionFintype : ∀ i,
        Fintype
          (absoluteValueDecompositionGroup K
            (d i).extension.1) :=
      fun _ ↦ Fintype.ofFinite _
    letI _familyFinite :
        Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (LocalBlockFamily d) σ) :=
      localBlockFamilyHerbrandHMinusOneFinite
        d σ hgen
    Nat.card
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) = 1 := by
  let extensionAlgebra : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  let extensionSmul : ∀ i,
      SMul K (d i).extension.1.Completion :=
    fun i ↦ (extensionAlgebra i).toSMul
  let completionAlgebra : ∀ i,
      Algebra (d i).base.Completion
        (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  let globalAlgebra : ∀ i,
      Algebra K
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionGlobalAlgebra
      (d i).base (d i).extension
  let scalarTower : ∀ i,
      IsScalarTower K (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionIsScalarTower
      (d i).base (d i).extension
  let localizedFinite : ∀ i,
      FiniteDimensional (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionModuleFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let localizedGalois : ∀ i,
      IsGalois (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ HilbertRamification.algebraicLocalization_isGalois
      (d i).base (d i).extension
  let localAction : ∀ i,
      MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let blockAction : ∀ i,
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K
        (d i).extension.1)
  let familyAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalBlockFamily d) :=
    piMulDistribMulAction (L ≃ₐ[K] L)
      (fun i ↦ LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension)
  let decompositionFintype : ∀ i,
      Fintype
        (absoluteValueDecompositionGroup K
          (d i).extension.1) :=
    fun _ ↦ Fintype.ofFinite _
  let localFinite : ∀ i,
      Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
    fun i ↦ localHerbrandHMinusOneFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension σ hgen
  let familyFinite :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) :=
    localBlockFamilyHerbrandHMinusOneFinite
      d σ hgen
  calc
    Nat.card
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) =
      Nat.card
        (∀ i,
          HerbrandHMinusOne
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            (LocalizedCompletion
              (d i).base (d i).extension)ˣ
            (subgroupGeneratorOfGenerator
              (absoluteValueDecompositionGroup K
                (d i).extension.1)
              σ hgen)) :=
      Nat.card_congr
        (localBlockFamilyHerbrandHMinusOneEquiv
          d σ hgen).toEquiv
    _ = ∏ i, Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
      Nat.card_pi
    _ = ∏ _i : ι, 1 := by
      apply Finset.prod_congr rfl
      intro i _
      exact localHerbrandHMinusOne_card_eq_one
        (d i).base (d i).base_isNontrivial
        (d i).extension σ hgen
    _ = 1 := by simp

theorem localBlockFamily_herbrandQuotient_eq_product_localDegrees
    (d : ι → LocalPlaceDatum K L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [∀ i, ValuativeRel (d i).base.Completion]
    [∀ i,
      IsNonarchimedeanLocalField
        (d i).base.Completion] :
    letI _extensionAlgebra : ∀ i,
        Algebra K (d i).extension.1.Completion :=
      fun i ↦ AbsoluteValue.extensionCompletionAlgebra
        (K := K) (d i).extension.1
    letI _extensionSmul : ∀ i,
        SMul K (d i).extension.1.Completion :=
      fun i ↦ (inferInstance :
        Algebra K (d i).extension.1.Completion).toSMul
    letI _completionAlgebra : ∀ i,
        Algebra (d i).base.Completion
          (d i).extension.1.Completion :=
      fun i ↦ AbsoluteValue.completionAlgebra
        (d i).base (d i).extension.1
        (d i).extension.2
    letI _globalAlgebra : ∀ i,
        Algebra K
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionGlobalAlgebra
        (d i).base (d i).extension
    letI _scalarTower : ∀ i,
        IsScalarTower K (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionIsScalarTower
        (d i).base (d i).extension
    letI _localizedFinite : ∀ i,
        FiniteDimensional (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ localizedCompletionModuleFinite
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _localizedGalois : ∀ i,
        IsGalois (d i).base.Completion
          (LocalizedCompletion
            (d i).base (d i).extension) :=
      fun i ↦ HilbertRamification.algebraicLocalization_isGalois
        (d i).base (d i).extension
    letI _localAction : ∀ i,
        MulDistribMulAction
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ :=
      fun i ↦ decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI _blockAction : ∀ i,
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) :=
      fun i ↦ inducedMulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
    letI _familyAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (LocalBlockFamily d) :=
      piMulDistribMulAction (L ≃ₐ[K] L)
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension)
    letI _decompositionFintype : ∀ i,
        Fintype
          (absoluteValueDecompositionGroup K
            (d i).extension.1) :=
      fun _ ↦ Fintype.ofFinite _
    letI _familyH0Finite :
        Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (LocalBlockFamily d)) :=
      localBlockFamilyHerbrandH0Finite
        d σ hgen
    letI _familyHMinusOneFinite :
        Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (LocalBlockFamily d) σ) :=
      localBlockFamilyHerbrandHMinusOneFinite
        d σ hgen
    herbrandQuotient
        (G := L ≃ₐ[K] L)
        (A := LocalBlockFamily d) σ =
      ∏ i, (Module.finrank
        (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) : ℚ) := by
  let extensionAlgebra : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  let extensionSmul : ∀ i,
      SMul K (d i).extension.1.Completion :=
    fun i ↦ (extensionAlgebra i).toSMul
  let completionAlgebra : ∀ i,
      Algebra (d i).base.Completion
        (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  let globalAlgebra : ∀ i,
      Algebra K
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionGlobalAlgebra
      (d i).base (d i).extension
  let scalarTower : ∀ i,
      IsScalarTower K (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionIsScalarTower
      (d i).base (d i).extension
  let localizedFinite : ∀ i,
      FiniteDimensional (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ localizedCompletionModuleFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let localizedGalois : ∀ i,
      IsGalois (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) :=
    fun i ↦ HilbertRamification.algebraicLocalization_isGalois
      (d i).base (d i).extension
  let localAction : ∀ i,
      MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let blockAction : ∀ i,
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K
        (d i).extension.1)
  let familyAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (LocalBlockFamily d) :=
    piMulDistribMulAction (L ≃ₐ[K] L)
      (fun i ↦ LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension)
  let decompositionFintype : ∀ i,
      Fintype
        (absoluteValueDecompositionGroup K
          (d i).extension.1) :=
    fun _ ↦ Fintype.ofFinite _
  let localH0Finite : ∀ i,
      Finite
        (HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ) :=
    fun i ↦ localHerbrandH0Finite
      (d i).base (d i).base_isNontrivial
      (d i).extension σ hgen
  let localHMinusOneFinite : ∀ i,
      Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
    fun i ↦ localHerbrandHMinusOneFinite
      (d i).base (d i).base_isNontrivial
      (d i).extension σ hgen
  let blockH0Finite : ∀ i,
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension)) :=
    fun i ↦ Finite.of_equiv
      (HerbrandH0
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ)
      (localPlaceBlockHerbrandH0Equiv
        (d i).base (d i).base_isNontrivial
        (d i).extension σ hgen).symm.toEquiv
  let blockHMinusOneFinite : ∀ i,
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) σ) :=
    fun i ↦ Finite.of_equiv
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K
          (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          σ hgen))
      (localPlaceBlockHerbrandHMinusOneEquiv
        (d i).base (d i).base_isNontrivial
        (d i).extension σ hgen).symm.toEquiv
  let familyH0Finite :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (LocalBlockFamily d)) :=
    localBlockFamilyHerbrandH0Finite
      d σ hgen
  let familyHMinusOneFinite :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) :=
    localBlockFamilyHerbrandHMinusOneFinite
      d σ hgen
  calc
    herbrandQuotient
        (G := L ≃ₐ[K] L)
        (A := LocalBlockFamily d) σ =
        ∏ i, herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := LocalPlaceBlock
            (d i).base (d i).base_isNontrivial
            (d i).extension) σ :=
      herbrandQuotient_pi
        (fun i ↦ LocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension) σ
    _ = ∏ i, (Module.finrank
        (d i).base.Completion
        (LocalizedCompletion
          (d i).base (d i).extension) : ℚ) := by
      apply Finset.prod_congr rfl
      intro i _
      have hH0 :
          Nat.card
              (HerbrandH0 (L ≃ₐ[K] L)
                (LocalPlaceBlock
                  (d i).base
                  (d i).base_isNontrivial
                  (d i).extension)) =
            Module.finrank
              (d i).base.Completion
              (LocalizedCompletion
                (d i).base (d i).extension) := by
        calc
          Nat.card
              (HerbrandH0 (L ≃ₐ[K] L)
                (LocalPlaceBlock
                  (d i).base
                  (d i).base_isNontrivial
                  (d i).extension)) =
            Nat.card
              (HerbrandH0
                (absoluteValueDecompositionGroup K
                  (d i).extension.1)
                (LocalizedCompletion
                  (d i).base (d i).extension)ˣ) :=
            Nat.card_congr
              (localPlaceBlockHerbrandH0Equiv
                (d i).base
                (d i).base_isNontrivial
                (d i).extension σ hgen).toEquiv
          _ = Module.finrank
              (d i).base.Completion
              (LocalizedCompletion
                (d i).base (d i).extension) :=
            localHerbrandH0_card_eq_localDegree
              (d i).base
              (d i).base_isNontrivial
              (d i).extension σ hgen
      have hHMinusOne :
          Nat.card
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (LocalPlaceBlock
                  (d i).base
                  (d i).base_isNontrivial
                  (d i).extension) σ) = 1 := by
        calc
          Nat.card
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (LocalPlaceBlock
                  (d i).base
                  (d i).base_isNontrivial
                  (d i).extension) σ) =
            Nat.card
              (HerbrandHMinusOne
                (absoluteValueDecompositionGroup K
                  (d i).extension.1)
                (LocalizedCompletion
                  (d i).base (d i).extension)ˣ
                (subgroupGeneratorOfGenerator
                  (absoluteValueDecompositionGroup K
                    (d i).extension.1)
                  σ hgen)) :=
            Nat.card_congr
              (localPlaceBlockHerbrandHMinusOneEquiv
                (d i).base
                (d i).base_isNontrivial
                (d i).extension σ hgen).toEquiv
          _ = 1 :=
            localHerbrandHMinusOne_card_eq_one
              (d i).base
              (d i).base_isNontrivial
              (d i).extension σ hgen
      rw [herbrandQuotient_eq_card_ratio,
        hH0, hHMinusOne]
      simp

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.FiniteFree
section
open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open LocalFieldTheory.Padic

noncomputable def finiteFreeSplit :
    ((p : Nat.Primes) →
      padicUnitFiniteFactor p.1 × Multiplicative ℤ_[p.1]) ≃ₜ*
    ((p : Nat.Primes) → Multiplicative ℤ_[p.1]) ×
      CyclotomicFinitePart where
  toFun x := (fun p => (x p).2, fun p => (x p).1)
  invFun x p := (x.2 p, x.1 p)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun p =>
      continuous_snd.comp (continuous_apply p)).prodMk
        (continuous_pi fun p =>
          continuous_fst.comp (continuous_apply p))
  continuous_invFun :=
    continuous_pi fun p =>
      ((continuous_apply p).comp continuous_snd).prodMk
        ((continuous_apply p).comp continuous_fst)

end KummerTheory.ProfiniteUnitDecomposition.Internal
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.IntermediateFieldNormResidueNaturality
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
open scoped IsMulCommutative

universe u v

variable {K : Type u} {Omega : Type v}
  [Field K] [Field Omega] [Algebra K Omega]

abbrev fixedFieldNormResidueAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

abbrev fixedFieldNormResidueAbsoluteUnits (K : Type) [Field K] :
    Rep ℤ (fixedFieldNormResidueAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

abbrev fixedFieldNormResidueAbstractBase (K : Type) [Field K] :
    ClosedSubgroup (fixedFieldNormResidueAbsoluteGalois K) :=
  intrinsicAbstractBase K

local instance embeddedNaturalityNormal
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (i : L →ₐ[K] SeparableClosure K) :
    (extensionSubgroup (fixedFieldNormResidueAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below).Normal :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).normal

section AbstractToConcrete

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

def embeddedBaseNormClass
    (i : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    FiniteNormQuotient (fixedFieldNormResidueAbsoluteUnits K) (fixedFieldNormResidueAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below :=
  finiteNormClass (fixedFieldNormResidueAbsoluteUnits K) (fixedFieldNormResidueAbstractBase K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a))

theorem concreteNormResidueSymbolOfEmbedding_eq_abstract
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (fixedFieldNormResidueAbsoluteGalois K))
    (v : ValuationData D (fixedFieldNormResidueAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (fixedFieldNormResidueAbsoluteUnits K)) (a : Kˣ) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf a =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K L i).abelianizationCongr
        (Additive.toMul
          (D.normResidueSymbol (fixedFieldNormResidueAbsoluteUnits K) v hcf (intrinsicFiniteAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding K L i)
            (embeddedBaseNormClass K L i a))) := by
  let Eabs := finiteGaloisAbstractExtensionOfEmbedding K L i
  let q := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
  let xabs := embeddedBaseNormClass K L i a
  let z := D.normResidueSymbol (fixedFieldNormResidueAbsoluteUnits K) v hcf
    (intrinsicFiniteAbstractBase K) Eabs xabs
  have hnorm :
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i xabs =
        Additive.ofMul
          (normClass K L a) := by
    convert
      finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
        K L i a using 1 <;> rfl
  have hsource :
      MulEquiv.toAdditive q.abelianizationCongr.symm
          (Additive.ofMul (q.abelianizationCongr (Additive.toMul z))) = z := by
    apply Additive.toMul.injective
    exact q.abelianizationCongr.symm_apply_apply (Additive.toMul z)
  have hforward :
      concreteReciprocityAddEquivOfEmbedding K L i D v hcf
          (Additive.ofMul (q.abelianizationCongr (Additive.toMul z))) =
        Additive.ofMul
          (normClass K L a) := by
    change finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (D.abstractReciprocityEquiv (fixedFieldNormResidueAbsoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs
          (MulEquiv.toAdditive q.abelianizationCongr.symm
            (Additive.ofMul
              (q.abelianizationCongr (Additive.toMul z))))) = _
    rw [hsource]
    change finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (D.abstractReciprocityEquiv (fixedFieldNormResidueAbsoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs
          ((D.abstractReciprocityEquiv
            (fixedFieldNormResidueAbsoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs).symm xabs)) = _
    rw [(D.abstractReciprocityEquiv
      (fixedFieldNormResidueAbsoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs).apply_symm_apply,
      hnorm]
  change (concreteReciprocityEquivOfEmbedding K L i D v hcf).symm
      (normClass K L a) =
    q.abelianizationCongr (Additive.toMul z)
  apply (concreteReciprocityEquivOfEmbedding K L i D v hcf).injective
  rw [(concreteReciprocityEquivOfEmbedding
    K L i D v hcf).apply_symm_apply]
  exact (congrArg Additive.toMul hforward).symm

end AbstractToConcrete

section IntermediateRestriction

variable (K : Type) [Field K]
  [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem commGroup_abelianizationCongr_of
    {G H : Type*} [Group G] [CommGroup H]
    (q : G ≃* H) (x : G) :
    (Group.Abelianization.equivOfComm (H := H)).symm
        (q.abelianizationCongr (Group.Abelianization.of x)) =
      q x := by
  exact
    (congrArg (Group.Abelianization.equivOfComm (H := H)).symm
      (abelianizationCongr_of q x)).trans
      ((Group.Abelianization.equivOfComm (H := H)).symm_apply_apply (q x))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem intermediateFieldRestrict_abstractQuotient_mk
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F]
    (sigma : (fixedFieldNormResidueAbstractBase K).toSubgroup) :
    intermediateFieldRestrictNormalHom E F hEF
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
          (QuotientGroup.mk sigma)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) := by
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val ((intermediateFieldRestrictNormalHom E F hEF)
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
          (QuotientGroup.mk sigma)) x) =
      F.val
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
            (QuotientGroup.mk sigma))
          (IntermediateField.inclusion hEF x)) :=
            intermediateFieldRestrictNormalHom_apply_val E F hEF _ x
    _ = sigma.1 (F.val (IntermediateField.inclusion hEF x)) := by
      exact finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
        K F F.val sigma (IntermediateField.inclusion hEF x)
    _ = (Subgroup.inclusion le_rfl sigma).1 (E.val x) := rfl
    _ = E.val
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))) x) := by
      exact (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
        K E E.val (Subgroup.inclusion le_rfl sigma) x).symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem embeddedAbstractExtension_field_le
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field.toSubgroup ≤
      (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field.toSubgroup := by
  change
    (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange F.val)).toSubgroup ≤
      (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange E.val)).toSubgroup
  simp only [IntermediateField.fieldRange_val]
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem intermediateFieldRestrict_abstractAbelianization_of_mk
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (sigma : (fixedFieldNormResidueAbstractBase K).toSubgroup) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K F F.val).abelianizationCongr
              (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E E.val).abelianizationCongr
            (normResidueNaturalityAbelianizedRestriction
              (fixedFieldNormResidueAbstractBase K) (fixedFieldNormResidueAbstractBase K)
              (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field
              (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field
              (finiteGaloisAbstractExtensionOfEmbedding K E E.val).below
              (finiteGaloisAbstractExtensionOfEmbedding K F F.val).below
              le_rfl (embeddedAbstractExtension_field_le K E F hEF)
              (Group.Abelianization.of (QuotientGroup.mk sigma)))) := by
  let B := fixedFieldNormResidueAbstractBase K
  let EE := finiteGaloisAbstractExtensionOfEmbedding K E E.val
  let EF := finiteGaloisAbstractExtensionOfEmbedding K F F.val
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EF.field EF.below).Normal := EF.normal
  let qE := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
  let qF := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
  have hrestriction :
      normResidueNaturalityAbelianizedRestriction
          B B EE.field EF.field EE.below EF.below le_rfl
          (embeddedAbstractExtension_field_le K E F hEF)
          (Group.Abelianization.of (QuotientGroup.mk sigma)) =
        Group.Abelianization.of
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      B B EE.field EF.field EE.below EF.below le_rfl
      (embeddedAbstractExtension_field_le K E F hEF) sigma
  calc
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (qF.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      intermediateFieldRestrictNormalHom E F hEF
        (qF (QuotientGroup.mk sigma)) :=
      congrArg (intermediateFieldRestrictNormalHom E F hEF)
        (commGroup_abelianizationCongr_of
          qF (QuotientGroup.mk sigma))
    _ = qE (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) :=
      intermediateFieldRestrict_abstractQuotient_mk K E F hEF sigma
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)))) :=
      (commGroup_abelianizationCongr_of qE
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))).symm
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl
            (embeddedAbstractExtension_field_le K E F hEF)
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm
          (H := Gal(E / K))).symm (qE.abelianizationCongr w))
        hrestriction.symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem intermediateFieldRestrict_abstractAbelianization
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K F F.val).extensionQuotient) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val).abelianizationCongr
            z)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (fixedFieldNormResidueAbstractBase K) (fixedFieldNormResidueAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field
            (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field
            (finiteGaloisAbstractExtensionOfEmbedding K E E.val).below
            (finiteGaloisAbstractExtensionOfEmbedding K F F.val).below
            le_rfl (embeddedAbstractExtension_field_le K E F hEF) z)) := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  exact
    intermediateFieldRestrict_abstractAbelianization_of_mk
      K E F hEF sigma

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem concreteNormResidueAutomorphism_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (D : DegreeData (fixedFieldNormResidueAbsoluteGalois K))
    (v : ValuationData D (fixedFieldNormResidueAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (fixedFieldNormResidueAbsoluteUnits K)) (a : Kˣ) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (concreteNormResidueSymbolOfEmbedding
            K F F.val D v hcf a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (concreteNormResidueSymbolOfEmbedding
          K E E.val D v hcf a) := by
  let B := fixedFieldNormResidueAbstractBase K
  let BF := intrinsicFiniteAbstractBase K
  let EE := finiteGaloisAbstractExtensionOfEmbedding K E E.val
  let EF := finiteGaloisAbstractExtensionOfEmbedding K F F.val
  letI : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  letI : (extensionSubgroup B EF.field EF.below).Normal := EF.normal
  let qE := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
  let qF := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
  let xE := embeddedBaseNormClass K E E.val a
  let xF := embeddedBaseNormClass K F F.val a
  have hFE : EF.field.toSubgroup ≤ EE.field.toSubgroup :=
    embeddedAbstractExtension_field_le K E F hEF
  let hEENormal : (extensionSubgroup B EE.field EE.below).Normal :=
    EE.normal
  let hEFNormal : (extensionSubgroup B EF.field EF.below).Normal :=
    EF.normal
  let hEEFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) :=
    EE.finite
  let hEFFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below) :=
    EF.finite
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (fixedFieldNormResidueAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  let : (extensionSubgroup T.base.field EE.field EE.below).Normal := by
    change (extensionSubgroup B EE.field EE.below).Normal
    exact hEENormal
  let : (extensionSubgroup T.field.field EF.field EF.below).Normal := by
    change (extensionSubgroup B EF.field EF.below).Normal
    exact hEFNormal
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below)
    exact hEEFinite
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EF.field EF.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below)
    exact hEFFinite
  have hnorm : finiteReciprocityNaturalityNormMap (fixedFieldNormResidueAbsoluteUnits K)
        B B EE.field EF.field EE.below EF.below le_rfl hFE xF = xE := by
    let aB := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a)
    have hmap := finiteReciprocityNaturalityNormMap_finiteNormClass
      (fixedFieldNormResidueAbsoluteUnits K) B B EE.field EF.field EE.below EF.below le_rfl hFE aB
    exact hmap.trans (congrArg
      (finiteNormClass (fixedFieldNormResidueAbsoluteUnits K) B EE.field EE.below)
      (relativeNorm_self (fixedFieldNormResidueAbsoluteUnits K) B aB))
  have hraw := D.normResidueNaturality_norm_restriction
    (fixedFieldNormResidueAbsoluteUnits K) v hcf
    T EE.field EF.field EE.below EF.below hFE
  have hrawa := DFunLike.congr_fun hraw xF
  change _ =
    D.normResidueSymbol (fixedFieldNormResidueAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (fixedFieldNormResidueAbsoluteUnits K) B B EE.field EF.field EE.below EF.below le_rfl hFE xF) at hrawa
  rw [hnorm] at hrawa
  let zF := D.normResidueSymbol (fixedFieldNormResidueAbsoluteUnits K) v hcf BF EF xF
  let zE := D.normResidueSymbol (fixedFieldNormResidueAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EF.field EE.below EF.below le_rfl hFE
        (Additive.toMul zF) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  rw [concreteNormResidueSymbolOfEmbedding_eq_abstract
      K F F.val D v hcf a,
    concreteNormResidueSymbolOfEmbedding_eq_abstract
      K E E.val D v hcf a]
  change intermediateFieldRestrictNormalHom E F hEF
      ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
        (qF.abelianizationCongr (Additive.toMul zF))) =
    (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
      (qE.abelianizationCongr (Additive.toMul zE))
  calc
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (qF.abelianizationCongr (Additive.toMul zF))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl hFE
            (Additive.toMul zF))) :=
      intermediateFieldRestrict_abstractAbelianization
        K E F hEF (Additive.toMul zF)
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm
          (H := Gal(E / K))).symm (qE.abelianizationCongr w)) hz

theorem localArtinAutomorphism_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] (a : Kˣ) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (localArtinMonoidHom K F a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (localArtinMonoidHom K E a) := by
  rw [localArtinMonoidHom_eq_of_embedding K F F.val,
    localArtinMonoidHom_eq_of_embedding K E E.val]
  exact concreteNormResidueAutomorphism_restrict
    K E F hEF
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K) a

end IntermediateRestriction

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Gather
section
open scoped Topology

noncomputable section

namespace KummerTheory.ProfiniteUnitDecomposition.Internal

open ClassFormation
open LocalFieldTheory.Padic

noncomputable def gatherFree :
    ((p : Nat.Primes) → Multiplicative ℤ_[p.1]) ≃ₜ*
      Multiplicative ZHat :=
  (continuousPiMultiplicative
      (fun p : Nat.Primes => ℤ_[p.1])).symm.trans
    (continuousMultiplicativeEquivOfAddEquiv
      zHatContinuousAddEquivPrimeProduct).symm

end KummerTheory.ProfiniteUnitDecomposition.Internal
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
section
open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable def finitePlaceIntegerToCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K) →+* 𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] :=
  RingHom.codRestrict
    ((algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v)).comp
      (algebraMap (𝓞 K) K))
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] (by
      intro x
      rw [finitePlaceCompletion_mem_integers_iff_norm_le_one]
      change ‖algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (x : K)‖ ≤ 1
      rw [AbsoluteValue.Completion.algebraMap_def]
      change ‖((WithAbs.toAbs (HeightOneSpectrum.adicAbv K v) (x : K) :
        WithAbs (HeightOneSpectrum.adicAbv K v)) :
          ChosenFinitePlaceBaseCompletion (K := K) v)‖ ≤ 1
      rw [AbsoluteValue.Completion.norm_coe]
      change HeightOneSpectrum.adicAbv K v (x : K) ≤ 1
      rw [HeightOneSpectrum.adicAbv_def]
      apply (WithZeroMulInt.toNNReal_le_one_iff
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).2
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one x)

@[simp]
theorem finitePlaceIntegerToCompletion_coe
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    ((finitePlaceIntegerToCompletion v x :
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]) :
        ChosenFinitePlaceBaseCompletion (K := K) v) =
      algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) (x : K) :=
  rfl

@[simp]
theorem finitePlaceCompletionRingEquiv_toCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    finitePlaceCompletionRingEquiv v
        (algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) x) =
      FinitePlace.embedding v x := by
  change finitePlaceCompletionRingHom v (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) = _
  rw [AbsoluteValue.Completion.algebraMap_def]
  change finitePlaceCompletionRingHom v
    ((WithAbs.toAbs (HeightOneSpectrum.adicAbv K v) x :
      WithAbs (HeightOneSpectrum.adicAbv K v)) :
        ChosenFinitePlaceBaseCompletion (K := K) v) = _
  rw [finitePlaceCompletionRingHom_coe,
    finitePlaceCompletionBaseMap_apply]
  rfl

noncomputable def finitePlaceIdealResidueEquivLocalization
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      IsLocalRing.ResidueField (v.valuationSubringAtPrime K) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal
    v.asIdeal (v.valuationSubringAtPrime K)).toRingEquiv

noncomputable def finitePlaceIdealResidueEquivCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      𝓀[ChosenFinitePlaceBaseCompletion (K := K) v] := by
  let a := HeightOneSpectrum.adicAbv K v
  let ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat a).1
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v)
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC : LubinTate.Valuations.NonarchimedeanAbsoluteValue aC :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat aC).1
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean a
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v))
  let eBase :
      (v.valuationSubringAtPrime K) ≃+*
        LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha) :=
    RingEquiv.restrict (RingEquiv.refl K)
      (v.valuationSubringAtPrime K)
      (LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha)) (by
          intro x
          rw [v.valuationSubringAtPrime_eq_valuationSubring]
          change (v.valuation K) x ≤ 1 ↔
            x ∈ LubinTate.Valuations.exponentialValuationSubring
              (absoluteValueExponentialValuation a ha)
          rw [mem_absoluteValueExponentialSubring_iff]
          rw [HeightOneSpectrum.adicAbv_def]
          exact (WithZeroMulInt.toNNReal_le_one_iff
            (HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm)
  let eCompletion :
      LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation aC haC) ≃+*
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] :=
    RingEquiv.restrict (RingEquiv.refl a.Completion)
      (LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation aC haC))
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] (by
        intro x
        rw [mem_absoluteValueExponentialSubring_iff]
        rw [finitePlaceCompletion_mem_integers_iff_norm_le_one]
        rfl)
  exact (finitePlaceIdealResidueEquivLocalization v).trans
    ((IsLocalRing.ResidueField.mapEquiv eBase).trans
      ((completionResidueEquiv a ha).trans
        (IsLocalRing.ResidueField.mapEquiv eCompletion)))

@[simp]
theorem finitePlaceIdealResidueEquivCompletion_apply_mk
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    finitePlaceIdealResidueEquivCompletion v
        (Ideal.Quotient.mk v.asIdeal x) =
      IsLocalRing.residue
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
        (finitePlaceIntegerToCompletion v x) := by
  unfold finitePlaceIdealResidueEquivCompletion
    finitePlaceIdealResidueEquivLocalization
  rfl

theorem finitePlaceCompletion_residueField_card
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card 𝓀[ChosenFinitePlaceBaseCompletion (K := K) v] =
      Nat.card (𝓞 K ⧸ v.asIdeal) :=
  Nat.card_congr (finitePlaceIdealResidueEquivCompletion v).symm.toEquiv

theorem finitePlaceCompletionRingEquiv_mem_integers_iff
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (x : ChosenFinitePlaceBaseCompletion (K := K) v) :
    finitePlaceCompletionRingEquiv v x ∈
        v.adicCompletionIntegers K ↔
      x ∈ 𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] := by
  symm
  have hnorm :
      ‖finitePlaceCompletionRingEquiv v x‖ = ‖x‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) x
  rw [finitePlaceCompletion_mem_integers_iff_norm_le_one
    (HeightOneSpectrum.adicAbv K v)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x]
  constructor
  · intro hx
    apply mem_adicCompletionIntegers_of_norm_le_one v
    simpa only [hnorm] using hx
  · intro hx
    have hxnorm :=
      norm_le_one_of_mem_adicCompletionIntegers v hx
    simpa only [hnorm] using hxnorm

noncomputable def finitePlaceCompletionIntegerRingEquiv
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] ≃+*
      v.adicCompletionIntegers K :=
  RingEquiv.restrict
    (finitePlaceCompletionRingEquiv v)
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
    (v.adicCompletionIntegers K).toSubring
      (fun x =>
        (finitePlaceCompletionRingEquiv_mem_integers_iff v x).symm)

set_option maxHeartbeats 1000000 in
noncomputable def chosenFinitePlaceLocalizedIntegerRingEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W :=
      finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)
    𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] ≃+*
      W.adicCompletionIntegers L := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let eField : E ≃+* W.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  exact
    RingEquiv.restrict eField 𝒪[E]
      (W.adicCompletionIntegers L).toSubring (by
        intro x
        symm
        change
          eField x ∈ W.adicCompletionIntegers L ↔
            x ∈ 𝒪[E]
        change
          finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w
                (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
                  vK (RayClass.adicAbv_isNontrivial v) w x) ∈
              W.adicCompletionIntegers L ↔
            x ∈ 𝒪[E]
        rw [
          finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff,
          mem_absoluteValueCompletionIntegers_iff,
          localizedCompletion_mem_integers_iff_norm_le_one
            vK w
            (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x]
        rfl)

noncomputable def standardToChosenLocalizedIntegerRingEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    𝒪[ChosenFinitePlaceBaseCompletion (K := L) W] ≃+*
      𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (finitePlaceCompletionIntegerRingEquiv W).trans
    (chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v).symm

noncomputable def chosenFinitePlaceIntegerToLocalizedCompletion
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 L) →+*
      𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (standardToChosenLocalizedIntegerRingEquiv
    (K := K) (L := L) v).toRingHom.comp
      (finitePlaceIntegerToCompletion W)

@[simp]
theorem chosenFinitePlaceIntegerToLocalizedCompletion_coe
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 L) :
    ((chosenFinitePlaceIntegerToLocalizedCompletion
        (K := K) (L := L) v x :
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
        ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) =
      AbsoluteValue.toAlgebraicLocalization
        (HeightOneSpectrum.adicAbv K v)
        (chosenFinitePlaceExtension (L := L) v).1
        (chosenFinitePlaceExtension (L := L) v).2
        (x : L) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let eField : E ≃+* W.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  have hRight :
      eField (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 (x : L)) =
        FinitePlace.embedding W (x : L) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK (RayClass.adicAbv_isNontrivial v) w
            (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L))) =
        FinitePlace.embedding W (x : L)
    rw [AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe,
      AbsoluteValue.toAlgebraicLocalization_apply]
    exact finitePlaceExtensionAdicCompletionRingEquiv_toCompletion v w (x : L)
  apply eField.injective
  calc
    eField
        ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x : 𝒪[E]) : E) =
      finitePlaceCompletionRingEquiv W
        ((finitePlaceIntegerToCompletion W x :
          𝒪[ChosenFinitePlaceBaseCompletion (K := L) W]) :
            ChosenFinitePlaceBaseCompletion (K := L) W) := by
        have hInteger :
            chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v
                (chosenFinitePlaceIntegerToLocalizedCompletion
                  (K := K) (L := L) v x) =
              finitePlaceCompletionIntegerRingEquiv W
                (finitePlaceIntegerToCompletion W x) := by
          change
            (chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v)
                ((chosenFinitePlaceLocalizedIntegerRingEquiv
                  (K := K) (L := L) v).symm
                  ((finitePlaceCompletionIntegerRingEquiv W)
                    (finitePlaceIntegerToCompletion W x))) = _
          exact RingEquiv.apply_symm_apply _ _
        exact congrArg
          (fun y : W.adicCompletionIntegers L =>
            (y : W.adicCompletion L)) hInteger
    _ = FinitePlace.embedding W (x : L) := by
      rw [finitePlaceIntegerToCompletion_coe]
      exact finitePlaceCompletionRingEquiv_toCompletion W (x : L)
    _ = eField (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L)) :=
      hRight.symm

theorem chosenFinitePlaceIntegerToLocalizedCompletion_equivariant
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (σ : HilbertRamification.absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1)
    (x : 𝓞 L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        vK (RayClass.adicAbv_isNontrivial v) w σ)
        ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x :
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
          ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) =
      ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x) :
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
          ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  rw [chosenFinitePlaceIntegerToLocalizedCompletion_coe,
    chosenFinitePlaceIntegerToLocalizedCompletion_coe]
  change
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        vK (RayClass.adicAbv_isNontrivial v) w σ)
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L)) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((σ : L ≃ₐ[K] L) (x : L))
  exact
    HilbertRamification.localizationRamificationGroups_decompositionGroupEquiv_toLocalization
      vK (RayClass.adicAbv_isNontrivial v) w σ (x : L)

noncomputable def chosenFinitePlaceLocalizedResidueEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    (𝓞 L ⧸ W.asIdeal) ≃+*
      𝓀[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (finitePlaceIdealResidueEquivCompletion W).trans
    (IsLocalRing.ResidueField.mapEquiv
      (standardToChosenLocalizedIntegerRingEquiv (K := K) (L := L) v))

@[simp]
theorem chosenFinitePlaceLocalizedResidueEquiv_apply_mk
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 L) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal x) =
      IsLocalRing.residue
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
        (chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x) := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  let eInteger :
      𝒪[ChosenFinitePlaceBaseCompletion (K := L) W] ≃+*
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] :=
    standardToChosenLocalizedIntegerRingEquiv (K := K) (L := L) v
  have hMap :
      eInteger (finitePlaceIntegerToCompletion W x) =
        chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x := by
    rfl
  calc
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal x) =
      (IsLocalRing.ResidueField.mapEquiv eInteger)
        (finitePlaceIdealResidueEquivCompletion W
          (Ideal.Quotient.mk W.asIdeal x)) := by
        rfl
    _ = (IsLocalRing.ResidueField.mapEquiv eInteger)
          (IsLocalRing.residue
            𝒪[ChosenFinitePlaceBaseCompletion (K := L) W]
            (finitePlaceIntegerToCompletion W x)) := by
      exact congrArg (IsLocalRing.ResidueField.mapEquiv eInteger)
        (finitePlaceIdealResidueEquivCompletion_apply_mk W x)
    _ = IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
          (eInteger (finitePlaceIntegerToCompletion W x)) := by
      rfl
    _ = IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
          (chosenFinitePlaceIntegerToLocalizedCompletion
            (K := K) (L := L) v x) := by
      exact congrArg
        (IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) hMap

theorem chosenFinitePlaceLocalizedResidueEquiv_equivariant
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (σ : HilbertRamification.absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1)
    (x : 𝓞 L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    let W := finitePlaceExtensionCentre (K := K) (L := L) v w
    let C := ChosenFinitePlaceBaseCompletion (K := K) v
    let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) =
      LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
        ((HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
          vK (RayClass.adicAbv_isNontrivial v) w) σ)
        (chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
          (Ideal.Quotient.mk W.asIdeal x)) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let f : E ≃ₐ[C] E :=
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK (RayClass.adicAbv_isNontrivial v) w) σ
  let y : 𝒪[E] := chosenFinitePlaceIntegerToLocalizedCompletion
    (K := K) (L := L) v x
  have hInt :
      LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure C E f y =
        chosenFinitePlaceIntegerToLocalizedCompletion (K := K) (L := L) v
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x) := by
    apply Subtype.ext
    rw [LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply]
    exact chosenFinitePlaceIntegerToLocalizedCompletion_equivariant
      (K := K) (L := L) v σ x
  calc
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) =
        IsLocalRing.residue 𝒪[E]
          (chosenFinitePlaceIntegerToLocalizedCompletion (K := K) (L := L) v
            (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) :=
      chosenFinitePlaceLocalizedResidueEquiv_apply_mk (K := K) (L := L) v _
    _ = IsLocalRing.residue 𝒪[E]
          (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure C E f y) :=
      congrArg (IsLocalRing.residue 𝒪[E]) hInt.symm
    _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f
          (IsLocalRing.residue 𝒪[E] y) :=
      (LocalFieldTheory.galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
        C E f y).symm
    _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f
          (chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
            (Ideal.Quotient.mk W.asIdeal x)) := by
      exact congrArg
        (LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f)
        (chosenFinitePlaceLocalizedResidueEquiv_apply_mk
          (K := K) (L := L) v x).symm

theorem chosenFinitePlaceLocalized_residueField_card
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    Nat.card 𝓀[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] =
      Nat.card (𝓞 L ⧸ W.asIdeal) := by
  exact Nat.card_congr (chosenFinitePlaceLocalizedResidueEquiv
    (K := K) (L := L) v).symm.toEquiv

theorem rationalFinitePlaceCompletion_residueField_card
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card
        𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] =
      ((Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) := by
  let p : Nat.Primes :=
    Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v
  let : Fact p.1.Prime := ⟨p.2⟩
  let eIntegers :
      𝒪[ChosenFinitePlaceBaseCompletion (K := ℚ) v] ≃+*
        v.adicCompletionIntegers ℚ :=
    finitePlaceCompletionIntegerRingEquiv v
  let ePadicIntegers :
      v.adicCompletionIntegers ℚ ≃+* ℤ_[p.1] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let eResidue :
      𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] ≃+*
        ZMod p.1 :=
    (IsLocalRing.ResidueField.mapEquiv
      (eIntegers.trans ePadicIntegers)).trans
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntResidueFieldEquivZMod
          p.1)
  change Nat.card
      𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] = p.1
  calc
    Nat.card
          𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] =
        Nat.card (ZMod p.1) :=
      Nat.card_congr eResidue.toEquiv
    _ = p.1 := Nat.card_zmod p.1
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidueNaturality
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory
open RamificationTheory

variable (K : Type) [Field K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

noncomputable def intermediateFieldRestrictContinuous
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    Gal(F / K) →ₜ* Gal(E / K) :=
  { intermediateFieldRestrictNormalHom E F hEF with
    continuous_toFun := continuous_of_discreteTopology }

theorem abelianLocalArtinMonoidHom_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    (intermediateFieldRestrictNormalHom E F hEF).comp
        (abelianLocalArtinMonoidHom K F) =
      abelianLocalArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro a
  exact localArtinAutomorphism_restrict K E F hEF a

theorem abelianLocalArtinMap_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    (intermediateFieldRestrictContinuous K E F hEF).comp
        (abelianLocalArtinMap K F) =
      abelianLocalArtinMap K E := by
  apply ContinuousMonoidHom.ext
  intro a
  change intermediateFieldRestrictNormalHom E F hEF
      (abelianLocalArtinMap K F a) =
    abelianLocalArtinMap K E a
  rw [show abelianLocalArtinMap K F a =
      abelianLocalArtinMonoidHom K F a by
        exact DFunLike.congr_fun (abelianLocalArtinMap_toMonoidHom K F) a,
    show abelianLocalArtinMap K E a =
      abelianLocalArtinMonoidHom K E a by
        exact DFunLike.congr_fun (abelianLocalArtinMap_toMonoidHom K E) a]
  exact DFunLike.congr_fun
    (abelianLocalArtinMonoidHom_restrict K E F hEF) a

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.ProfiniteUnitDecomposition.Decomposition
section
open scoped Topology

noncomputable section

namespace KummerTheory

open ClassFormation
open LocalFieldTheory.Padic

noncomputable def zHatUnitsDecomposition :
    ZHatˣ ≃ₜ* Multiplicative ZHat × CyclotomicFinitePart :=
  zHatUnitsContinuousMulEquivPrimeProduct.trans <|
    ProfiniteUnitDecomposition.Internal.localDecomposition.symm.trans <|
      ProfiniteUnitDecomposition.Internal.finiteFreeSplit.trans <|
        continuousMulEquivProdCongr
          ProfiniteUnitDecomposition.Internal.gatherFree
          (ContinuousMulEquiv.refl CyclotomicFinitePart)

end KummerTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.IdealToCompletion
section
open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

structure FinitePlaceCompletionIntegralUniformizer
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) where

  integer : 𝓞 F

  completionInteger :
    𝒪[ChosenFinitePlaceBaseCompletion (K := F) v]

  intValuation_eq_exp_neg_one :
    v.intValuation integer = WithZero.exp (-1 : ℤ)

  coe_completionInteger :
    (completionInteger :
        ChosenFinitePlaceBaseCompletion (K := F) v) =
      algebraMap F
        (ChosenFinitePlaceBaseCompletion (K := F) v)
        (integer : F)

  completionInteger_isUniformizer :
    (ValuativeRel.valuation
        (ChosenFinitePlaceBaseCompletion (K := F) v)).IsUniformizer
      (completionInteger :
        ChosenFinitePlaceBaseCompletion (K := F) v)

  completionInteger_mem_maximalIdeal :
    completionInteger ∈
      (𝓂[ChosenFinitePlaceBaseCompletion (K := F) v] :
        Ideal
          𝒪[ChosenFinitePlaceBaseCompletion (K := F) v])

noncomputable def chosenFinitePlaceCompletionIntegralUniformizer
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    FinitePlaceCompletionIntegralUniformizer v := by
  let vF := HeightOneSpectrum.adicAbv F v
  let eBaseField :
      vF.Completion ≃+* v.adicCompletion F :=
    finitePlaceCompletionRingEquiv v
  let eBase :
      𝒪[vF.Completion] ≃+*
        v.adicCompletionIntegers F :=
    finitePlaceCompletionIntegerRingEquiv v
  let π : 𝓞 F :=
    Classical.choose v.intValuation_exists_uniformizer
  have hπ :
      v.intValuation π = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec v.intValuation_exists_uniformizer
  let πConcrete :
      v.adicCompletionIntegers F :=
    ⟨algebraMap (𝓞 F) (v.adicCompletion F) π, by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (π : v.adicCompletion F) ≤ 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap, hπ]
      change WithZero.exp (-1 : ℤ) ≤ WithZero.exp 0
      rw [WithZero.exp_le_exp]
      omega⟩
  let baseDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (v.adicCompletion F) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hπConcreteUniformizer :
      baseDVF.valuation.IsUniformizer
        (πConcrete : v.adicCompletion F) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective F)]
    change Valued.v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap, hπ]
  let πCompletion : 𝒪[vF.Completion] :=
    eBase.symm πConcrete
  have hπCompletionField :
      (πCompletion : vF.Completion) =
        algebraMap F vF.Completion (π : F) := by
    apply eBaseField.injective
    have happ :=
      congrArg Subtype.val
        (eBase.apply_symm_apply πConcrete)
    change
      eBaseField (πCompletion : vF.Completion) =
        (πConcrete : v.adicCompletion F) at happ
    rw [happ, AbsoluteValue.Completion.algebraMap_def]
    let x : WithAbs vF :=
      (WithAbs.equiv vF).symm (π : F)
    change
      (π : v.adicCompletion F) =
        finitePlaceCompletionRingHom v
          (x : vF.Completion)
    rw [finitePlaceCompletionRingHom_coe]
    rfl
  have hπCompletionMaximal :
      πCompletion ∈
        (IsLocalRing.maximalIdeal
          𝒪[vF.Completion]) := by
    have hπConcreteMaximal :
        πConcrete ∈
          (IsLocalRing.maximalIdeal
            (v.adicCompletionIntegers F)) :=
      baseDVF.uniformizer_mem_maximalIdeal
        hπConcreteUniformizer
    have hpow :
        eBase πCompletion ∈
          (IsLocalRing.maximalIdeal
              (v.adicCompletionIntegers F)) ^ 1 := by
      simpa [πCompletion] using hπConcreteMaximal
    have hmem :=
      (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eBase 1 πCompletion).1 hpow
    simpa using hmem
  have hπConcreteNotDeep :
      πConcrete ∉
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers F)) ^ 2 :=
    baseDVF.uniformizer_not_mem_maximalIdeal_sq
      hπConcreteUniformizer
  have hπCompletionNotDeep :
      πCompletion ∉
        (IsLocalRing.maximalIdeal
          𝒪[vF.Completion]) ^ 2 := by
    intro hdeep
    apply hπConcreteNotDeep
    simpa [πCompletion] using
      ((ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eBase 2 πCompletion).2 hdeep)
  let completionDVF :
      ValuationTheory.DiscreteValuationField.DVF
        vF.Completion :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero vF.Completion
      valuation := ValuativeRel.valuation vF.Completion }
  have hπCompletionUniformizer :
      completionDVF.valuation.IsUniformizer
        (πCompletion : vF.Completion) :=
    completionDVF.isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
      hπCompletionMaximal hπCompletionNotDeep
  exact
    { integer := π
      completionInteger := πCompletion
      intValuation_eq_exp_neg_one := hπ
      coe_completionInteger := hπCompletionField
      completionInteger_isUniformizer :=
        hπCompletionUniformizer
      completionInteger_mem_maximalIdeal :=
        hπCompletionMaximal }

theorem chosenFinitePlace_integral_uniformizer_not_mem_maximalIdeal_sq
    (v : HeightOneSpectrum (𝓞 K))
    (π : 𝓞 K)
    (πBase :
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v])
    (hπ :
      v.intValuation π = WithZero.exp (-1 : ℤ))
    (hπBase :
      (πBase :
          ChosenFinitePlaceBaseCompletion (K := K) v) =
        algebraMap K
          (ChosenFinitePlaceBaseCompletion (K := K) v)
          (π : K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    algebraMap
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v] πBase ∉
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) ^ 2 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let eTarget :
      𝒪[E] ≃+* W.adicCompletionIntegers L :=
    chosenFinitePlaceLocalizedIntegerRingEquiv
      (K := K) (L := L) v
  let πTarget : 𝒪[E] :=
    algebraMap 𝒪[vK.Completion] 𝒪[E] πBase
  change πTarget ∉
    (IsLocalRing.maximalIdeal 𝒪[E]) ^ 2
  intro hπTargetDeep
  have hπTargetConcrete :
      eTarget πTarget ∈
        (IsLocalRing.maximalIdeal
          (W.adicCompletionIntegers L)) ^ 2 :=
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      eTarget 2 πTarget).2 hπTargetDeep
  have hπTargetField :
      (eTarget πTarget : W.adicCompletion L) =
        (algebraMap L (W.adicCompletion L)
          (algebraMap K L (π : K))) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (localizedCompletionEquivCompletion
              vK (RayClass.adicAbv_isNontrivial v) w
              (algebraMap vK.Completion E
                (πBase : vK.Completion))) =
        _
    rw [(localizedCompletionEquivCompletion
      vK (RayClass.adicAbv_isNontrivial v) w).commutes, hπBase]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (AbsoluteValue.completionMap
              vK w.1 w.2
              (algebraMap K vK.Completion
                (π : K))) =
        _
    rw [AbsoluteValue.completionMap_coe,
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
    rfl
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (W.adicCompletion L) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hπTargetValuation :
      targetDVF.valuation
          (eTarget πTarget : W.adicCompletion L) =
        WithZero.exp (-1 : ℤ) := by
    rw [hπTargetField]
    change
      Valued.v
          (algebraMap L (W.adicCompletion L)
            (algebraMap K L (π : K))) =
        WithZero.exp (-1 : ℤ)
    calc
      Valued.v
          (algebraMap L (W.adicCompletion L)
            (algebraMap K L (π : K))) =
          W.valuation L (algebraMap K L (π : K)) :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          W (algebraMap K L (π : K))
      _ =
          (v.valuation K (π : K)) ^
            v.asIdeal.ramificationIdx' W.asIdeal := by
        symm
        have hval := HeightOneSpectrum.valuation_liesOver
          L v W (π : K)
        rw [← Ideal.ramificationIdx'_eq_ramificationIdx
          v.asIdeal W.asIdeal v.ne_bot] at hval
        exact hval
      _ = WithZero.exp (-1 : ℤ) := by
        rw [hglobal, pow_one,
          HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have hπTargetUniformizer :
      targetDVF.valuation.IsUniformizer
        (eTarget πTarget : W.adicCompletion L) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (W.valuedAdicCompletion_surjective L)]
    exact hπTargetValuation
  exact
    (targetDVF.uniformizer_not_mem_maximalIdeal_sq
      hπTargetUniformizer) hπTargetConcrete

theorem chosenFinitePlace_maximalIdeal_map_not_le_sq_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    ¬ (𝓂[ChosenFinitePlaceBaseCompletion (K := K) v] :
          Ideal
            𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]).map
        (algebraMap
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
          𝒪[ChosenFinitePlaceLocalizedCompletion
            (K := K) (L := L) v]) ≤
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) ^ 2 := by
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  intro hdeep
  apply
    chosenFinitePlace_integral_uniformizer_not_mem_maximalIdeal_sq
      (K := K) (L := L) v
      πData.integer πData.completionInteger
      πData.intValuation_eq_exp_neg_one
      πData.coe_completionInteger hglobal
  exact
    hdeep
      (Ideal.mem_map_of_mem
        (algebraMap
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
          𝒪[ChosenFinitePlaceLocalizedCompletion
            (K := K) (L := L) v])
        πData.completionInteger_mem_maximalIdeal)

theorem chosenFinitePlace_maximalIdeal_ramificationIdx'_eq_one_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    (𝓂[ChosenFinitePlaceBaseCompletion (K := K) v] :
        Ideal
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]).ramificationIdx'
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  change
    (𝓂[vK.Completion] :
        Ideal 𝒪[vK.Completion]).ramificationIdx'
      (𝓂[E] : Ideal 𝒪[E]) = 1
  let :
      IsLocalHom (algebraMap vK.Completion E) :=
    IsLocalRing.instIsLocalHomRingHomOfNontrivial
      (algebraMap vK.Completion E)
  let :
      IsLocalHom
        (algebraMap 𝒪[vK.Completion] 𝒪[E]) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
  rw [← not_ne_iff,
    Ideal.ramificationIdx'_ne_one_iff
      (IsLocalRing.map_maximalIdeal_le
        (algebraMap 𝒪[vK.Completion] 𝒪[E]))]
  exact
    chosenFinitePlace_maximalIdeal_map_not_le_sq_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

omit [FiniteDimensional K L] in

theorem finitePlaceExtensionCentre_ramificationIdx_eq_one_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal =
      1 := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
    v.asIdeal W.asIdeal v.ne_bot]
  let : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := hunram
  exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 K)

theorem chosenFinitePlace_maximalIdeal_ramificationIdx_eq_one_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]).ramificationIdx
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  change
    (𝓂[E] : Ideal 𝒪[E]).ramificationIdx
      𝒪[vK.Completion] = 1
  have hbaseBot :
      (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal
        𝒪[vK.Completion])
      (IsDiscreteValuationRing.not_isField
        𝒪[vK.Completion])
  let :
      Module.IsTorsionFree vK.Completion E :=
    DivisionSemiring.to_moduleIsTorsionFree
  let :
      Module.IsTorsionFree
        𝒪[vK.Completion] 𝒪[E] :=
    Valuation.HasExtension.instIsTorsionFreeInteger
  let :
      (𝓂[E] : Ideal 𝒪[E]).LiesOver
        (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) := by
    exact
      ⟨(Valuation.HasExtension.maximalIdeal_comap_algebraMap_eq_maximalIdeal
        (ValuativeRel.valuation vK.Completion)
        (ValuativeRel.valuation E)).symm⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx
    (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion])
    (𝓂[E] : Ideal 𝒪[E]) hbaseBot]
  exact
    chosenFinitePlace_maximalIdeal_ramificationIdx'_eq_one_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

theorem chosenFinitePlaceIsUnramified_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  change
    IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      (ChosenFinitePlaceBaseCompletion (K := K) v)
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v)
  refine
    { maximalIdeal_ramificationIdx_eq_one := ?_ }
  exact
    chosenFinitePlace_maximalIdeal_ramificationIdx_eq_one_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

theorem chosenFinitePlaceIsUnramified_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  apply
    chosenFinitePlaceIsUnramified_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v
  exact
    finitePlaceExtensionCentre_ramificationIdx_eq_one_of_isUnramifiedAt
      (K := K) (L := L) v hunram
end
end

