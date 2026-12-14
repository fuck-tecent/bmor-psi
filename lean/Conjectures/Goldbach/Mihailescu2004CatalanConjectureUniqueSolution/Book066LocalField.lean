import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book062AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book063LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book064LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book065LocalField

-- ValuedFieldTheory.LocalField.Analytic.ContinuousFieldUnitLog
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

open Filter
open scoped Topology

variable {K : Type u} [Field K]

theorem continuous_principalUnitLogSeriesHomOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e : ℕ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (principalUnitLogSeriesHomOfWithZeroValuationScaled
        (v := v) (p := p) e hnK hnval hcomplete) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  have hMulSubring :
      Continuous (fun z : F.valuationSubring × F.valuationSubring =>
        z.1 * z.2) := by
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
  let : ContinuousMul F.valuationSubring := ⟨hMulSubring⟩
  have hInv :
      Continuous (fun u : F.valuationSubringˣ => u⁻¹) := by
    rw [Units.continuous_iff]
    constructor
    · change Continuous (fun u : F.valuationSubringˣ =>
        ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring))
      exact Units.continuous_coe_inv
    · simpa using (Units.continuous_val :
        Continuous (fun u : F.valuationSubringˣ =>
          (u : F.valuationSubring)))
  have hMul :
      Continuous (fun z : F.valuationSubringˣ × F.valuationSubringˣ =>
        z.1 * z.2) := by
    rw [Units.continuous_iff]
    constructor
    · exact
        (Units.continuous_val.comp continuous_fst).mul
          (Units.continuous_val.comp continuous_snd)
    · change Continuous (fun z : F.valuationSubringˣ × F.valuationSubringˣ =>
        (((z.1 * z.2)⁻¹ : F.valuationSubringˣ) : F.valuationSubring))
      have hc : Continuous
          (fun z : F.valuationSubringˣ × F.valuationSubringˣ =>
            ((z.1⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
              ((z.2⁻¹ : F.valuationSubringˣ) : F.valuationSubring)) :=
        (Units.continuous_coe_inv.comp continuous_fst).mul
          (Units.continuous_coe_inv.comp continuous_snd)
      simpa [Units.val_inv_eq_inv_val, mul_comm] using hc
  let : ContinuousMul F.valuationSubringˣ := ⟨hMul⟩
  let : ContinuousInv F.valuationSubringˣ := ⟨hInv⟩
  have : IsTopologicalGroup F.valuationSubringˣ := by infer_instance
  have : IsTopologicalGroup ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) := by
    infer_instance
  let φ :=
    principalUnitLogSeriesHomOfWithZeroValuationScaled
      (v := v) (p := p) e hnK hnval hcomplete
  apply continuous_of_continuousAt_one φ
  dsimp [φ, principalUnitLogSeriesHomOfWithZeroValuationScaled]
  rw [ContinuousAt]
  suffices hlog :
    Tendsto
      (fun u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 =>
        principalUnitLogSeriesOfWithZeroValuation v u hnK)
      (𝓝 1) (𝓝 0) by
    rw [principalUnitLogSeries_one_ofWithZeroValuation v hnK]
    change Tendsto
      (fun u => Multiplicative.ofAdd
        (principalUnitLogSeriesOfWithZeroValuation v u hnK))
      (𝓝 1) (𝓝 (Multiplicative.ofAdd (0 : K)))
    exact (continuous_ofAdd.tendsto (0 : K)).comp hlog
  rw [(Valued.hasBasis_nhds_zero K
    (WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro γ _
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  obtain ⟨N₀, hN₀γ⟩ :=
    WithZero.exists_exp_neg_natCast_lt γ'.ne_zero
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ,
      (e : ℚ) / ((p : ℚ) - 1) < (N₁ : ℚ) :=
    exists_nat_gt ((e : ℚ) / ((p : ℚ) - 1))
  let N := max N₀ N₁
  have hNγ : WithZero.exp (-(N : ℤ)) <
      (γ' : WithZero (Multiplicative ℤ)) := by
    exact lt_of_le_of_lt
      (by
        apply WithZero.exp_le_exp.mpr
        simp only [neg_le_neg_iff]
        exact_mod_cast Nat.le_max_left N₀ N₁)
      hN₀γ
  have hNth :
      (e : ℚ) / ((p : ℚ) - 1) < (N : ℚ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast Nat.le_max_right N₀ N₁)
  have hsubContinuous :
      Continuous
        (fun u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 =>
          principalUnitSubOneOfWithZeroValuation v u) := by
    unfold principalUnitSubOneOfWithZeroValuation
    fun_prop
  have hball :
      {x : K | v x < WithZero.exp (-(N : ℤ))} ∈ 𝓝 (0 : K) := by
    let g : (WithZero (Multiplicative ℤ))ˣ :=
      Valuation.IsRankOneDiscrete.generator v
    have hg : (g : WithZero (Multiplicative ℤ)) < 1 := by
      exact Valuation.IsRankOneDiscrete.generator_lt_one v
    let a : ℤ := WithZero.log (g : WithZero (Multiplicative ℤ))
    have ha : a ≤ -1 := by
      have ha0 : a < 0 := by
        have hlog := (WithZero.log_lt_log (Units.ne_zero g)
          (one_ne_zero : (1 : WithZero (Multiplicative ℤ)) ≠ 0)).2 hg
        simpa [a] using hlog
      omega
    let m := N + 1
    have hm :
        (g : WithZero (Multiplicative ℤ)) ^ m <
          WithZero.exp (-(N : ℤ)) := by
      rw [show m = N + 1 by rfl, ← WithZero.exp_log (Units.ne_zero g),
        ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
      change ((N + 1 : ℕ) : ℤ) * a < -(N : ℤ)
      calc
        ((N + 1 : ℕ) : ℤ) * a ≤ ((N + 1 : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left ha (by omega)
        _ < -(N : ℤ) := by omega
    rcases Valuation.IsRankOneDiscrete.generator_mem_range K v with ⟨z, hz⟩
    have hz0 : z ≠ 0 := (Valuation.ne_zero_iff v).mp (by
      rw [hz]
      exact Units.ne_zero g)
    have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
    rw [Valued.mem_nhds_zero]
    refine ⟨Units.mk0 (v.restrict (z ^ m))
      ((Valuation.ne_zero_iff v.restrict).2 hzm0), ?_⟩
    intro x hx
    change v.restrict x < v.restrict (z ^ m) at hx
    have hx' : v x < v (z ^ m) := v.restrict_lt_iff.mp hx
    exact hx'.trans (by simpa [v.map_pow, hz] using hm)
  have hpre :
      {u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 |
        v (principalUnitSubOneOfWithZeroValuation v u) <
          WithZero.exp (-(N : ℤ))} ∈ 𝓝 1 := by
    have hballOne :
        {x : K | v x < WithZero.exp (-(N : ℤ))} ∈
          𝓝 (principalUnitSubOneOfWithZeroValuation v
            (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)) := by
      simpa using hball
    have ht := (hsubContinuous.tendsto
      (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)) hballOne
    exact ht
  refine Filter.mem_of_superset hpre ?_
  intro u hu
  change
    v.restrict (principalUnitLogSeriesOfWithZeroValuation v u hnK) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  let x := principalUnitSubOneOfWithZeroValuation v u
  by_cases hx : x = 0
  · have hlog : principalUnitLogSeriesOfWithZeroValuation v u hnK = 0 := by
      simp [principalUnitLogSeriesOfWithZeroValuation, x, hx]
    rw [hlog, v.map_zero]
    exact zero_lt_iff.mpr
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
  · have hxv_ne : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
    have hloglt : WithZero.log (v x) < -(N : ℤ) := by
      exact
        (WithZero.log_lt_log hxv_ne
          (WithZero.exp_ne_zero (a := -(N : ℤ)))).2 (by simpa [x] using hu)
    have hvalN :
        (N : ℤ) < (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      change (N : ℤ) < -WithZero.log (v x)
      linarith
    have hthreshold :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) :=
      lt_of_lt_of_le hNth (by exact_mod_cast hvalN.le)
    have hvx : v x < (1 : WithZero (Multiplicative ℤ)) :=
      principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
    have hval :=
      valuation_logOnePlusSeriesField_eq_self_of_scaled_inv_sub_one_lt
        (v := v) (p := p) e (x := x) hx hnK hnval hvx hthreshold hcomplete
    rw [principalUnitLogSeriesOfWithZeroValuation, hval]
    exact lt_trans (by simpa [x] using hu) (by simpa [γ'] using hNγ)

theorem uniformizerValueExponent_residueCharacteristic_ne_zero
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    {π : (LocalField.ofWithZeroValuation v).valuationSubring}
    (hπ : (LocalField.ofWithZeroValuation v).toCompleteDVF.valuation.IsUniformizer
      (π : K)) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent (LocalField.ofWithZeroValuation v).toCompleteDVF) hπ
        (Units.mk0
          ((LocalField.ofWithZeroValuation v).residueCharacteristic : K)
          (LocalField.ofWithZeroValuation v).natCast_residueCharacteristic_ne_zero_of_charZero) ≠ 0 := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let pUnit : Kˣ :=
    Units.mk0 (F.residueCharacteristic : K)
      F.natCast_residueCharacteristic_ne_zero_of_charZero
  intro hm
  have hvalue :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F.toCompleteDVF)
      hπ pUnit
  rw [hm, zpow_zero] at hvalue
  have hvalue' :=
    congrArg (fun γ : F.toCompleteDVF.ValueGroupˣ =>
      (γ : F.toCompleteDVF.ValueGroup)) hvalue
  have hpone : F.toCompleteDVF.valuation (F.residueCharacteristic : K) = 1 := by
    simpa [CompleteDVF.fieldUnitValueUnit, pUnit] using hvalue'.symm
  exact (ne_of_lt F.valuation_natCast_residueCharacteristic_lt_one) hpone

theorem fieldUnitLogHomWithUniformizerValue_unique_of_killing
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF K) [Finite F.residueField] [CharZero K]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative K) (a : Kˣ)
    (ha : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ a ≠ 0)
    (ψ : Kˣ →* Multiplicative K)
    (hψprincipal : ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1,
      ψ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (u : F.valuationSubringˣ)) = φ u)
    (hψa : ψ a = 1) :
    ψ = fieldUnitLogHomWithUniformizerValue F
      (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ) φ
      (uniformizerLogValueKilling F
        (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ a) := by
  let d :=
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let L := fieldUnitLogHomWithUniformizerValue F d φ
    (uniformizerLogValueKilling F d φ a)
  let ϖ : Kˣ := Units.mk0 (π : K) hπ.ne_zero
  let z := d.symm a
  let m : ℤ := Multiplicative.toAdd z.2
  have hm : m ≠ 0 := by
    simpa [m, z, d] using ha
  have hLa : L a = 1 := by
    exact fieldUnitLogHomWithUniformizerValue_uniformizerLogValueKilling
      F d φ a hm
  have hψformula :
      Multiplicative.toAdd (ψ a) =
        Multiplicative.toAdd (φ z.1.2) +
          m • Multiplicative.toAdd (ψ ϖ) := by
    have hdecomp : d z = a := d.apply_symm_apply a
    rw [← hdecomp]
    rw [CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]
    rw [ψ.map_mul, ψ.map_mul, ψ.map_zpow]
    rw [toAdd_mul, toAdd_mul, toAdd_zpow]
    rw [monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F ψ z.1.1]
    rw [hψprincipal z.1.2]
    simp [ϖ, m]
  have hLformula :
      Multiplicative.toAdd (L a) =
        Multiplicative.toAdd (φ z.1.2) +
          m • Multiplicative.toAdd (L ϖ) := by
    have hdecomp : d z = a := d.apply_symm_apply a
    rw [← hdecomp]
    rw [CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]
    rw [L.map_mul, L.map_mul, L.map_zpow]
    rw [toAdd_mul, toAdd_mul, toAdd_zpow]
    have hLprincipal :
        L (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (z.1.2 : F.valuationSubringˣ)) = φ z.1.2 := by
      simpa [L, d] using
        fieldUnitLogHomWithUniformizerValue_eq_of_completeDVF_principal
          F hπ φ (uniformizerLogValueKilling F d φ a) z.1.2
    rw [monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F L z.1.1]
    rw [hLprincipal]
    simp [ϖ, m]
  have hpow :
      m • Multiplicative.toAdd (ψ ϖ) =
        m • Multiplicative.toAdd (L ϖ) := by
    rw [hψa] at hψformula
    rw [hLa] at hLformula
    simpa only [toAdd_one] using add_left_cancel (hψformula.symm.trans hLformula)
  have hϖ : ψ ϖ = L ϖ := by
    apply Multiplicative.toAdd.injective
    exact zsmul_right_injective hm hpow
  apply monoidHom_toMultiplicative_ext_of_agree_principalUnits_and_uniformizer
    F ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ)
  · intro y
    exact
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ)
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup F) hπ)
        y
  · exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer F) hπ
  · intro u
    rw [hψprincipal u]
    simpa [L, d] using
      (fieldUnitLogHomWithUniformizerValue_eq_of_completeDVF_principal
        F hπ φ (uniformizerLogValueKilling F d φ a) u).symm
  · exact hϖ

theorem continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K)) :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ).symm := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let direct : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let restricted : Valued K
      (MonoidHom.mrange v.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have huniform :
      (Valued.mk' v).toUniformSpace =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
          F).toUniformSpace := by
    change (Valued.mk' v).toUniformSpace =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  let hcontinuousRestricted :=
    letI : Valued K
        (MonoidHom.mrange v.toMonoidWithZeroHom) := restricted
    CompleteDVF.higherPrincipalUnitGroup.continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_mrangeRestrict
      F hπ
  have htop : direct.toTopologicalSpace = restricted.toTopologicalSpace := by
    exact congrArg (fun U : UniformSpace K => U.toTopologicalSpace) huniform
  let unitsTopology (t : TopologicalSpace K) : TopologicalSpace Kˣ :=
    letI : TopologicalSpace K := t
    inferInstance
  let factorsTopology (t : TopologicalSpace K) :
      TopologicalSpace
        (CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :=
    letI : TopologicalSpace K := t
    inferInstance
  have hdom :
      unitsTopology direct.toTopologicalSpace =
        unitsTopology restricted.toTopologicalSpace :=
    congrArg unitsTopology htop
  have hcod :
      factorsTopology direct.toTopologicalSpace =
        factorsTopology restricted.toTopologicalSpace :=
    congrArg factorsTopology htop
  let : Valued K (WithZero (Multiplicative ℤ)) := direct
  change @Continuous Kˣ
    (CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F)
    (unitsTopology direct.toTopologicalSpace)
    (factorsTopology direct.toTopologicalSpace)
    (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ).symm
  rw [hdom, hcod]
  exact hcontinuousRestricted

theorem existsUnique_continuous_log
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
    let pUnit : Kˣ :=
      Units.mk0 (F.residueCharacteristic : K)
        F.natCast_residueCharacteristic_ne_zero_of_charZero
    let hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0) :=
      fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ∃! L : Kˣ →* Multiplicative K,
      Continuous L ∧
      L pUnit = 1 ∧
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1,
        Multiplicative.toAdd
            (L (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
              F.toCompleteDVF (u : F.toCompleteDVF.valuationSubringˣ))) =
          principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let e : ℕ := LocalField.ramificationIndexOfWithZeroValuation v
  let pUnit : Kˣ :=
    Units.mk0 (F.residueCharacteristic : K)
      F.natCast_residueCharacteristic_ne_zero_of_charZero
  let hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0) :=
    fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))) := by
    intro n
    simpa [F, p, e] using
      LocalField.valuation_natCast_succ_eq_exp_neg_ramificationIndex_mul_padicValNat
        v n
  have hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K :=
    WithZeroValuationTopology.completeSpace_ofWithZeroValuation v
  let : Fact p.Prime := by
    dsimp [p, F]
    infer_instance
  let φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1 →* Multiplicative K :=
    principalUnitLogSeriesHomOfWithZeroValuationScaled
      (v := v) (p := p) e hnK hnval hcomplete
  have hφ :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Continuous φ := by
    convert
      continuous_principalUnitLogSeriesHomOfWithZeroValuationScaled
        (v := v) (p := p) e hnK hnval hcomplete using 1
    all_goals rfl
  rcases F.exists_uniformizer with ⟨π, hπ⟩
  let d :=
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F.toCompleteDVF hπ
  let c : K := uniformizerLogValueKilling F.toCompleteDVF d φ pUnit
  let L : Kˣ →* Multiplicative K :=
    fieldUnitLogHomWithUniformizerValue F.toCompleteDVF d φ c
  have hpExponent :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F.toCompleteDVF) hπ pUnit ≠ 0 := by
    simpa [F, pUnit] using
      uniformizerValueExponent_residueCharacteristic_ne_zero v hπ
  have hLp : L pUnit = 1 := by
    simpa [L, c] using
      fieldUnitLogHomWithUniformizerValue_uniformizerLogValueKilling
        F.toCompleteDVF d φ pUnit (by simpa [d] using hpExponent)
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hd : Continuous d.symm := by
    convert
      continuous_fieldUnitsEquivRootsPrincipalUnitsUniformizer_symm_ofWithZeroValuation
        v hπ using 1
    all_goals rfl
  have hL : Continuous L := by
    exact
      (continuous_fieldUnitDecompositionLogHomWithUniformizerValue
        F.toCompleteDVF φ c hφ).comp hd
  have hLprincipal : ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1,
      Multiplicative.toAdd
          (L (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            F.toCompleteDVF (u : F.toCompleteDVF.valuationSubringˣ))) =
        principalUnitLogSeriesOfWithZeroValuation v u hnK := by
    intro u
    have hu :=
      fieldUnitLogHomWithUniformizerValue_eq_of_completeDVF_principal
        F.toCompleteDVF hπ φ c u
    rw [show L = fieldUnitLogHomWithUniformizerValue F.toCompleteDVF d φ c from rfl]
    rw [show d =
      CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F.toCompleteDVF hπ from rfl]
    rw [hu]
    exact
      principalUnitLogSeriesHomOfWithZeroValuationScaled_apply_toAdd
        (v := v) (p := p) e hnK hnval hcomplete u
  refine ⟨L, ⟨hL, hLp, hLprincipal⟩, ?_⟩
  intro ψ hψ
  apply fieldUnitLogHomWithUniformizerValue_unique_of_killing
    F.toCompleteDVF hπ φ pUnit hpExponent ψ
  · intro u
    apply Multiplicative.toAdd.injective
    calc
      Multiplicative.toAdd
          (ψ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            F.toCompleteDVF (u : F.toCompleteDVF.valuationSubringˣ))) =
          principalUnitLogSeriesOfWithZeroValuation v u hnK := hψ.2.2 u
      _ = Multiplicative.toAdd (φ u) := by
        symm
        exact
          principalUnitLogSeriesHomOfWithZeroValuationScaled_apply_toAdd
            (v := v) (p := p) e hnK hnval hcomplete u
  · exact hψ.2.1

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpContinuity
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

open Filter
open WithZeroValuation
open scoped Topology

variable {K : Type u} [Field K]

noncomputable def principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) →*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  exact
    { toFun := fun a =>
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete a.toAdd
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        apply Subtype.ext
        simp [principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]
      map_mul' := by
        intro a b
        simpa using
          principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnK hnval hcomplete a.toAdd b.toAdd }

@[simp] theorem principalUnitExpSeriesHomOfMaximalIdealPow_apply
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a : Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete a =
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π)
        (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
        hπval hn hlevel
        hnK hnval hcomplete a.toAdd :=
  rfl

theorem continuousAt_zero_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousAt
      (fun a :
          ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
            Ideal (completeDVFOfWithZeroValuation v).valuationSubring) =>
        ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnK hnval hcomplete a :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n) :
          (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring) : K))
      0 := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let E :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete
  have hcoe : Continuous
      (fun a : (F.maximalIdeal ^ n : Ideal F.valuationSubring) =>
        ((a : F.valuationSubring) : K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hEzero : ((((E 0 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K) = 1 := by
    simp [E, principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  rw [hEzero, Valued.mem_nhds] at hs
  obtain ⟨γ, hγ⟩ := hs
  have hball : {x : K |
      v x < MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈
      𝓝 (0 : K) := by
    apply Valued.mem_nhds_zero.mpr
    exact ⟨γ, by
      intro x hx
      change v.restrict x < γ.1 at hx
      rw [Valuation.restrict_lt_iff_lt_embedding] at hx
      exact hx⟩
  have hpre :
      {a : (F.maximalIdeal ^ n : Ideal F.valuationSubring) |
        v (((a : F.valuationSubring) : K)) <
          MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈ 𝓝 0 := by
    have ht := (hcoe.tendsto
      (0 : (F.maximalIdeal ^ n : Ideal F.valuationSubring))) hball
    simpa using ht
  refine Filter.mem_of_superset hpre ?_
  intro a ha
  change v (((a : F.valuationSubring) : K)) <
    MonoidWithZeroHom.ValueGroup₀.embedding γ.1 at ha
  apply hγ
  change v.restrict
    (((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K) - 1) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  let x : K := ((a : F.valuationSubring) : K)
  by_cases hx : x = 0
  · simpa [E, principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled,
      x, hx] using
        (MonoidWithZeroHom.ValueGroup₀.embedding_unit_pos γ)
  · have hge :
        (n : ℤ) ≤ (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    have hthreshold :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) :=
      lt_of_lt_of_le hlevel (by exact_mod_cast hge)
    have hv :=
      valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (x := x) hx hnK hnval hthreshold hcomplete
    rw [principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled,
      hv]
    simpa [x] using ha

theorem continuous_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (fun a :
          ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
            Ideal (completeDVFOfWithZeroValuation v).valuationSubring) =>
        ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnK hnval hcomplete a :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n) :
          (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let E :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete
  let f : (F.maximalIdeal ^ n : Ideal F.valuationSubring) → K :=
    fun a => ((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K)
  have hzero : ContinuousAt f 0 := by
    simpa [F, E, f] using
      continuousAt_zero_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete
  rw [continuous_iff_continuousAt]
  intro a
  have hshiftContinuous : Continuous
      (fun b : (F.maximalIdeal ^ n : Ideal F.valuationSubring) => b - a) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp continuous_subtype_val).sub
        continuous_const
  have hshift : ContinuousAt
      (fun b : (F.maximalIdeal ^ n : Ideal F.valuationSubring) => b - a) a :=
    hshiftContinuous.continuousAt
  have hshiftExp : ContinuousAt (fun b => f (b - a)) a :=
    hzero.comp_of_eq hshift (sub_self a)
  have htranslated : ContinuousAt (fun b => f a * f (b - a)) a :=
    continuousAt_const.mul hshiftExp
  convert htranslated using 1
  funext b
  have hadd :=
    principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete a (b - a)
  have hfield := congrArg
    (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
      ((((u : F.valuationSubringˣ) : F.valuationSubring) : K))) hadd
  simpa [f, E, add_sub_cancel_right] using hfield

theorem continuous_principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let I : Type u := (F.maximalIdeal ^ n : Ideal F.valuationSubring)
  let H : Multiplicative I →* LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n :=
    principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπval hn hlevel
      hnK hnval hcomplete
  have hFieldAdd : Continuous
      (fun a : I => ((((H (Multiplicative.ofAdd a) :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
        F.valuationSubring) : K)) := by
    simpa [F, I, H] using
      continuous_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete
  have hField : Continuous
      (fun a : Multiplicative I => ((((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
        F.valuationSubringˣ) : F.valuationSubring) : K)) := by
    convert hFieldAdd.comp continuous_toAdd using 1
    rfl
  have hVal : Continuous
      (fun a : Multiplicative I =>
        (((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
          F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hField
  have hNegI : Continuous (fun a : I => -a) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg
  have hNeg : Continuous (fun a : Multiplicative I => -(a.toAdd)) :=
    hNegI.comp continuous_toAdd
  let Hinv : Multiplicative I → F.valuationSubringˣ :=
    fun a => ((H a : F.valuationSubringˣ)⁻¹)
  have hFieldInv : Continuous
      (fun a : Multiplicative I => ((Hinv a : F.valuationSubring) : K)) := by
    have hnegexp := hFieldAdd.comp hNeg
    convert hnegexp using 1
    funext a
    simp [Hinv]
  have hInvVal : Continuous
      (fun a : Multiplicative I => (Hinv a : F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hFieldInv
  have hUnits : Continuous
      (fun a : Multiplicative I =>
        ((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ)) := by
    rw [Units.continuous_iff]
    exact ⟨hVal, by simpa [Hinv] using hInvVal⟩
  change Continuous H
  apply Continuous.subtype_mk
  exact hUnits

theorem continuous_principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π)
        (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
        hπval hn hlevel
        hnK hnval hcomplete) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let ι : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n → LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 :=
    fun u => ⟨(u : F.valuationSubringˣ),
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.antitone F hn u.property⟩
  have hι : Continuous ι := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  let L : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 →* Multiplicative K :=
    principalUnitLogSeriesHomOfWithZeroValuationScaled
      (v := v) (p := p) e hnK hnval hcomplete
  have hL : Continuous L := by
    simpa [F, L] using
      continuous_principalUnitLogSeriesHomOfWithZeroValuationScaled
        (v := v) (p := p) e hnK hnval hcomplete
  have hfield : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n => (L (ι u)).toAdd) :=
    continuous_toAdd.comp (hL.comp hι)
  have hfieldEndpoint : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
        (((principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete u :
            (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
          F.valuationSubring) : K)) := by
    convert hfield using 1
    funext u
    change principalUnitLogSeriesOfWithZeroValuation v (ι u) hnK =
      Multiplicative.toAdd (L (ι u))
    exact
      (principalUnitLogSeriesHomOfWithZeroValuationScaled_apply_toAdd
        (v := v) (p := p) e hnK hnval hcomplete (ι u)).symm
  have hValEndpoint : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
        ((principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete u :
            (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
          F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hfieldEndpoint
  apply Continuous.subtype_mk
  exact hValEndpoint

noncomputable def principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π)
          (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
          hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnKexp hnvalExp hcomplete a) = a)
    (hexp_log :
      ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π)
          (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
          hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnKlog hnvalLog hcomplete u) = u) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  exact
    { __ :=
        principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hnKlog hnvalLog hcomplete hlog_exp hexp_log
      continuous_toFun :=
        continuous_principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπval hn hlevel
          hnKexp hnvalExp hcomplete
      continuous_invFun :=
        continuous_ofAdd.comp
          (continuous_principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπval hn hlevel
            hnKlog hnvalLog hcomplete) }

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitFactors
section
noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF
namespace higherPrincipalUnitGroup

variable {K : Type u} [Field K]

noncomputable def continuousMulEquivOfCompactToT2
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Mul A] [Mul B] [CompactSpace A] [T2Space B]
    (e : A ≃* B) (he : Continuous e) : A ≃ₜ* B :=
  ContinuousMulEquiv.mk'
    (he.homeoOfEquivCompactToT2 (f := e.toEquiv)) e.map_mul

noncomputable def continuousAddEquivOfCompactToT2
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Add A] [Add B] [CompactSpace A] [T2Space B]
    (e : A ≃+ B) (he : Continuous e) : A ≃ₜ+ B :=
  ContinuousAddEquiv.mk'
    (he.homeoOfEquivCompactToT2 (f := e.toEquiv)) e.map_add

noncomputable def continuousMulEquivProdCongr
    {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [MulOneClass A] [MulOneClass B] [MulOneClass C] [MulOneClass D]
    (e : A ≃ₜ* B) (f : C ≃ₜ* D) : A × C ≃ₜ* B × D :=
  { e.toMulEquiv.prodCongr f.toMulEquiv with
    continuous_toFun := by
      change Continuous (fun x : A × C => (e x.1, f x.2))
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : B × D => (e.symm x.1, f.symm x.2))
      fun_prop }

noncomputable def continuousMulEquivProdComm
    (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [MulOneClass A] [MulOneClass B] : A × B ≃ₜ* B × A :=
  { (MulEquiv.prodComm : A × B ≃* B × A) with
    continuous_toFun := by
      change Continuous (fun x : A × B => (x.2, x.1))
      fun_prop
    continuous_invFun := by
      change Continuous (fun x : B × A => (x.2, x.1))
      fun_prop }

noncomputable def residueRootsOfUnityContinuousMulEquivZMod
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F
    Multiplicative (ZMod (Nat.card F.residueField - 1)) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F := by
  letI : Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F
  rw [← Nat.card_units F.residueField]
  let e : Multiplicative (ZMod (Nat.card F.residueFieldˣ)) ≃*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F :=
    (zmodCyclicMulEquiv
      (G := F.residueFieldˣ) (inferInstance : IsCyclic F.residueFieldˣ)).trans
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
  haveI : Finite (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
    Finite.of_equiv F.residueFieldˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm.toEquiv
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

noncomputable def fieldUnitsContinuousMulEquivCyclicRootsPrincipalUnitsUniformizer
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F
    ((Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) × Multiplicative ℤ) ≃ₜ* Kˣ := by
  letI : Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F
  exact
    (continuousMulEquivProdCongr
      (continuousMulEquivProdCongr
        (residueRootsOfUnityContinuousMulEquivZMod F)
        (ContinuousMulEquiv.refl (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1)))
      (ContinuousMulEquiv.refl (Multiplicative ℤ))).trans
      (fieldUnitsContinuousMulEquivRootsPrincipalUnitsUniformizer_of_completeDVF_mrangeRestrict
        F hπ)

noncomputable def fieldUnitsContinuousMulEquivRootsPrincipalUnitsUniformizerOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {π : (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K)) :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃ₜ* Kˣ := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  let direct : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let restricted : Valued K
      (MonoidHom.mrange v.toMonoidWithZeroHom) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F
  have huniform :
      (Valued.mk' v).toUniformSpace =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
          F).toUniformSpace := by
    change (Valued.mk' v).toUniformSpace =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  let E :=
    letI : Valued K
        (MonoidHom.mrange v.toMonoidWithZeroHom) := restricted
    fieldUnitsContinuousMulEquivRootsPrincipalUnitsUniformizer_of_completeDVF_mrangeRestrict
      F hπ
  have htop : direct.toTopologicalSpace = restricted.toTopologicalSpace := by
    exact congrArg (fun U : UniformSpace K => U.toTopologicalSpace) huniform
  let unitsTopology (t : TopologicalSpace K) : TopologicalSpace Kˣ :=
    letI : TopologicalSpace K := t
    inferInstance
  let factorsTopology (t : TopologicalSpace K) :
      TopologicalSpace
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
          F) :=
    letI : TopologicalSpace K := t
    inferInstance
  have hdom :
      factorsTopology direct.toTopologicalSpace =
        factorsTopology restricted.toTopologicalSpace :=
    congrArg factorsTopology htop
  have hcod :
      unitsTopology direct.toTopologicalSpace =
        unitsTopology restricted.toTopologicalSpace :=
    congrArg unitsTopology htop
  let e := E.toMulEquiv
  have heContinuous :
      @Continuous
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
          F)
        Kˣ
        (factorsTopology restricted.toTopologicalSpace)
        (unitsTopology restricted.toTopologicalSpace) e := by
    exact E.continuous
  have heSymmContinuous :
      @Continuous
        Kˣ
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
          F)
        (unitsTopology restricted.toTopologicalSpace)
        (factorsTopology restricted.toTopologicalSpace) e.symm := by
    exact E.symm.continuous
  letI : Valued K (WithZero (Multiplicative ℤ)) := direct
  exact
    { e with
      continuous_toFun := by
        change @Continuous
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
            F)
          Kˣ
          (factorsTopology direct.toTopologicalSpace)
          (unitsTopology direct.toTopologicalSpace) e
        rw [hdom, hcod]
        exact heContinuous
      continuous_invFun := by
        change @Continuous
          Kˣ
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
            F)
          (unitsTopology direct.toTopologicalSpace)
          (factorsTopology direct.toTopologicalSpace) e.symm
        rw [hdom, hcod]
        exact heSymmContinuous }

noncomputable def residueRootsOfUnityContinuousMulEquivZModOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative (ZMod (Nat.card F.residueField - 1)) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  change Multiplicative (ZMod (Nat.card F.residueField - 1)) ≃ₜ*
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F
  rw [← Nat.card_units F.residueField]
  let e : Multiplicative (ZMod (Nat.card F.residueFieldˣ)) ≃*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F :=
    (zmodCyclicMulEquiv
      (G := F.residueFieldˣ) (inferInstance : IsCyclic F.residueFieldˣ)).trans
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
  haveI : Finite (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
    Finite.of_equiv F.residueFieldˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm.toEquiv
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

noncomputable def fieldUnitsContinuousMulEquivCyclicRootsPrincipalUnitsUniformizerOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {π : (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K)) :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ((Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) × Multiplicative ℤ) ≃ₜ* Kˣ := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    (continuousMulEquivProdCongr
      (continuousMulEquivProdCongr
        (residueRootsOfUnityContinuousMulEquivZModOfWithZeroValuation v)
        (ContinuousMulEquiv.refl (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1)))
      (ContinuousMulEquiv.refl (Multiplicative ℤ))).trans
      (fieldUnitsContinuousMulEquivRootsPrincipalUnitsUniformizerOfWithZeroValuation
        v hπ)

noncomputable def fieldUnitsContinuousMulEquivUniformizerRootsPrincipalUnitsOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    {π : (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (P : Type*) [TopologicalSpace P] [MulOneClass P] :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    letI : Finite F.residueField := by
      change Finite (IsLocalRing.ResidueField v.valuationSubring)
      infer_instance
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    (P ≃ₜ* LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) →
      Multiplicative ℤ ×
        (Multiplicative (ZMod (Nat.card F.residueField - 1)) × P) ≃ₜ* Kˣ := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  change (P ≃ₜ* LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) →
    Multiplicative ℤ ×
      (Multiplicative (ZMod (Nat.card F.residueField - 1)) × P) ≃ₜ* Kˣ
  intro eP
  exact
    (continuousMulEquivProdComm (Multiplicative ℤ)
      (Multiplicative (ZMod (Nat.card F.residueField - 1)) × P)).trans
      ((continuousMulEquivProdCongr
        (continuousMulEquivProdCongr
          (ContinuousMulEquiv.refl
            (Multiplicative (ZMod (Nat.card F.residueField - 1)))) eP)
        (ContinuousMulEquiv.refl (Multiplicative ℤ))).trans
        (fieldUnitsContinuousMulEquivCyclicRootsPrincipalUnitsUniformizerOfWithZeroValuation
          v hπ))

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PadicModuleStructure
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF
namespace higherPrincipalUnitGroup

noncomputable def chosenPadicModuleContinuousAddEquivZModProdFinPi
    (p : ℕ) [Fact p.Prime]
    (M : Type u) [TopologicalSpace M] [AddCommGroup M] [Module ℤ_[p] M]
    [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    [CompactSpace M] [T2Space M] [Module.Finite ℤ_[p] M]
    (a d : ℕ)
    [Finite (Submodule.torsion ℤ_[p] M)]
    (hcyclic : IsAddCyclic (Submodule.torsion ℤ_[p] M))
    (hcard : Nat.card (Submodule.torsion ℤ_[p] M) = p ^ a)
    (hfinrank : Module.finrank ℤ_[p]
      (M ⧸ Submodule.torsion ℤ_[p] M) = d) :
    (ZMod (p ^ a) × (Fin d → ℤ_[p])) ≃ₜ+ M := by
  let T : Submodule ℤ_[p] M := Submodule.torsion ℤ_[p] M
  let Q := M ⧸ T
  letI : Module.Finite ℤ_[p] Q := Module.Finite.quotient ℤ_[p] T
  letI : Module.IsTorsionFree ℤ_[p] Q :=
    Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Free ℤ_[p] Q :=
    Module.free_of_finite_type_torsion_free'
  let b : Module.Basis (Fin d) ℤ_[p] Q :=
    Module.finBasisOfFinrankEq ℤ_[p] Q (by simpa [Q, T] using hfinrank)
  let q : M →ₗ[ℤ_[p]] Q := T.mkQ
  have hliftExists : ∃ lift : Q →ₗ[ℤ_[p]] M,
      q.comp lift = LinearMap.id :=
    Module.projective_lifting_property q LinearMap.id T.mkQ_surjective
  let lift : Q →ₗ[ℤ_[p]] M := Classical.choose hliftExists
  have hlift : q.comp lift = LinearMap.id := Classical.choose_spec hliftExists
  have hexact : LinearMap.range T.subtype = LinearMap.ker q := by
    change LinearMap.range T.subtype = LinearMap.ker T.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let split : (T × Q) ≃ₗ[ℤ_[p]] M :=
    lequivProdOfRightSplitExact T.injective_subtype hexact hlift
  let torsionEquiv : ZMod (p ^ a) ≃+ T := by
    rw [← hcard]
    exact zmodAddCyclicAddEquiv hcyclic
  let freeEquiv : (Fin d → ℤ_[p]) ≃ₗ[ℤ_[p]] Q := b.equivFun.symm
  let algebraic : (ZMod (p ^ a) × (Fin d → ℤ_[p])) ≃+ M :=
    (torsionEquiv.prodCongr freeEquiv.toAddEquiv).trans split.toAddEquiv
  let freeToM : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M :=
    split.toLinearMap.comp
      ((LinearMap.inr ℤ_[p] T Q).comp freeEquiv.toLinearMap)
  have hfree : Continuous freeToM :=
    continuous_padicInt_finPi_linearMap d freeToM
  have htorsion : Continuous (fun z : ZMod (p ^ a) =>
      split (torsionEquiv z, (0 : Q))) :=
    continuous_of_discreteTopology
  have halgebraic : Continuous algebraic := by
    have hfun : (fun z : ZMod (p ^ a) × (Fin d → ℤ_[p]) => algebraic z) =
        fun z =>
          split (torsionEquiv z.1, (0 : Q)) +
            freeToM z.2 := by
      funext z
      change split (torsionEquiv z.1, freeEquiv z.2) =
        split (torsionEquiv z.1, 0) + split (0, freeEquiv z.2)
      rw [← split.map_add]
      simp
    change Continuous (fun z => algebraic z)
    rw [hfun]
    exact (htorsion.comp continuous_fst).add (hfree.comp continuous_snd)
  exact continuousAddEquivOfCompactToT2 algebraic halgebraic

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.LevelValuation
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

theorem standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{u, v, u, 0, 0}
      (base := F.toCompleteDVF)
      (target := standardLubinTateLevelCompleteDVF hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_isGalois hπ n
  intro Gamma' _ v'
  exact
    (hasUniqueValuationExtension_of_finite_separable.{u, v, u, 0, 0}
      F.toCompleteDVF (standardLubinTateLevelCompleteDVF hπ n)) v'

theorem standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, 0, 0}
      F.toCompleteDVF.toDVF
      (standardLubinTateLevelCompleteDVF hπ n).toDVF :=
  standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension hπ n

end LubinTate
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveDisplacement
section
noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

noncomputable local instance (priority := 50)
    primitiveDisplacementCoefficientUniformSpace :
    UniformSpace F.valuationSubring :=
  ⊥

noncomputable local instance primitiveDisplacementTargetWithIdeal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

noncomputable local instance primitiveDisplacementTargetCompleteSpace
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance primitiveDisplacementTargetT2Space
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

section FormalFactors

private theorem coeff_subst_X_zero
    {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ)
    (hd : d 1 = 0) :
    PowerSeries.coeff (d 0)
        (MvPowerSeries.subst
          ![(PowerSeries.X : PowerSeries R), 0] f) =
      MvPowerSeries.coeff d f := by
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst,
    finsum_eq_single _ d]
  · simp [hd, PowerSeries.coeff_X_pow]
  · intro e hed
    by_cases he : e 1 = 0
    · have he0 : e 0 ≠ d 0 := by
        intro he0
        apply hed
        ext i
        fin_cases i
        · exact he0
        · exact he.trans hd.symm
      simp [he, PowerSeries.coeff_X_pow, he0.symm]
    · simp [he]
  · exact MvPowerSeries.HasSubst.X_zero

private theorem standardLubinTateFormalGroup_rightDisplacement_dvd
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) F.valuationSubring) ∣
      SameUniformizer.standardFormalGroupPowerSeries hπ -
        MvPowerSeries.X (0 : Fin 2) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  let D :=
    SameUniformizer.standardFormalGroupPowerSeries hπ -
      MvPowerSeries.X (0 : Fin 2)
  have hhas :
      MvPowerSeries.HasSubst
        (![(PowerSeries.X : PowerSeries F.valuationSubring), 0] :
          Fin 2 → PowerSeries F.valuationSubring) := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero,
        PowerSeries.X_apply] using
        (MvPowerSeries.constantCoeff_X
          (R := F.valuationSubring) ())
    · simp
  have hsubst :
      MvPowerSeries.subst
          ![(PowerSeries.X : PowerSeries F.valuationSubring), 0] D =
        0 := by
    dsimp only [D]
    rw [MvPowerSeries.subst_sub hhas]
    have hformal :
        MvPowerSeries.subst
            ![(PowerSeries.X : PowerSeries F.valuationSubring), 0]
            (SameUniformizer.standardFormalGroupPowerSeries hπ) =
          PowerSeries.X := by
      simpa only [PowerSeries.X_apply] using
        SameUniformizer.standardFormalGroupPowerSeries_subst_X_zero hπ
    rw [hformal, MvPowerSeries.subst_X hhas]
    exact sub_self _
  have hcoeff :=
    congrArg (PowerSeries.coeff (d 0)) hsubst
  rw [coeff_subst_X_zero D d hd] at hcoeff
  simpa [D] using hcoeff

private noncomputable def standardLubinTateFormalGroupRightDisplacementFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    MvPowerSeries (Fin 2) F.valuationSubring :=
  Classical.choose
    (standardLubinTateFormalGroup_rightDisplacement_dvd hπ)

private theorem standardLubinTateFormalGroup_rightDisplacement_factor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    SameUniformizer.standardFormalGroupPowerSeries hπ -
        MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.X (1 : Fin 2) *
        standardLubinTateFormalGroupRightDisplacementFactor hπ :=
  Classical.choose_spec
    (standardLubinTateFormalGroup_rightDisplacement_dvd hπ)

private theorem
    standardLubinTateFormalGroupRightDisplacementFactor_constantCoeff
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    MvPowerSeries.constantCoeff
        (standardLubinTateFormalGroupRightDisplacementFactor hπ) = 1 := by
  let H := standardLubinTateFormalGroupRightDisplacementFactor hπ
  have hfactor :=
    congrArg
      (MvPowerSeries.coeff
        (Finsupp.single (1 : Fin 2) 1))
      (standardLubinTateFormalGroup_rightDisplacement_factor hπ)
  have hleft :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
          (SameUniformizer.standardFormalGroupPowerSeries hπ -
            MvPowerSeries.X (0 : Fin 2)) = 1 := by
    rw [map_sub,
      (SameUniformizer.standardFormalGroupPowerSeries_hasLinearTerm
        hπ).coeff_single]
    simp [MvPowerSeries.coeff_index_single_X]
  have hright :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
          (MvPowerSeries.X (1 : Fin 2) * H) =
        MvPowerSeries.constantCoeff H := by
    rw [MvPowerSeries.X_def]
    simpa only [add_zero, one_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (MvPowerSeries.coeff_add_monomial_mul
        (m := Finsupp.single (1 : Fin 2) 1)
        (n := 0) H 1)
  rw [hleft, hright] at hfactor
  exact hfactor.symm

private theorem standardLubinTateFormalGroupRightDisplacementFactor_isUnit
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    IsUnit (standardLubinTateFormalGroupRightDisplacementFactor hπ) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,
    standardLubinTateFormalGroupRightDisplacementFactor_constantCoeff]
  exact isUnit_one

private noncomputable def standardLubinTateEndomorphismLinearFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff (m + 1)
      (SameUniformizer.standardLubinTateEndomorphism hπ a)

private theorem standardLubinTateEndomorphism_eq_X_mul_linearFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    SameUniformizer.standardLubinTateEndomorphism hπ a =
      PowerSeries.X *
        standardLubinTateEndomorphismLinearFactor hπ a := by
  have hsplit :=
    PowerSeries.eq_X_mul_shift_add_const
      (SameUniformizer.standardLubinTateEndomorphism hπ a)
  have hconstant :
      PowerSeries.constantCoeff
          (SameUniformizer.standardLubinTateEndomorphism hπ a) = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ a).constantCoeff_eq_zero
  calc
    SameUniformizer.standardLubinTateEndomorphism hπ a =
        PowerSeries.X *
            standardLubinTateEndomorphismLinearFactor hπ a +
          PowerSeries.C
            (PowerSeries.constantCoeff
              (SameUniformizer.standardLubinTateEndomorphism hπ a)) := hsplit
    _ = PowerSeries.X *
          standardLubinTateEndomorphismLinearFactor hπ a := by
      rw [hconstant, map_zero, add_zero]

private theorem standardLubinTateEndomorphismLinearFactor_constantCoeff
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    PowerSeries.constantCoeff
        (standardLubinTateEndomorphismLinearFactor hπ a) = a := by
  change
    PowerSeries.coeff 1
      (SameUniformizer.standardLubinTateEndomorphism hπ a) = a
  exact SameUniformizer.standardLubinTateEndomorphism_coeff_one hπ a

private theorem standardLubinTateEndomorphismLinearFactor_isUnit
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) :
    IsUnit
      (standardLubinTateEndomorphismLinearFactor hπ
        (a : F.valuationSubring)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    standardLubinTateEndomorphismLinearFactor_constantCoeff]
  exact a.isUnit

end FormalFactors

section AnalyticValuation

private noncomputable local instance
    standardLubinTatePrimitiveDisplacementCoefficientUniformSpace :
    UniformSpace F.valuationSubring :=
  ⊥

private noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetWithIdeal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

private noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetCompleteSpace
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

private noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetT2Space
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private noncomputable local instance
    standardLubinTatePrimitiveDisplacementAlgebra
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (standardLubinTateLevelCoefficientHom hπ n).toAlgebra

private theorem hasEval_fin_two
    {R : Type*} [CommRing R] [TopologicalSpace R]
    {x y : R} (hx : PowerSeries.HasEval x)
    (hy : PowerSeries.HasEval y) :
    MvPowerSeries.HasEval (![x, y] : Fin 2 → R) := by
  constructor
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · simp [Filter.cofinite_eq_bot]

private theorem
    standardLubinTateEndomorphismEvalAt_congr_point_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx a =
      standardLubinTateEndomorphismEvalAt hπ n y hy a := by
  subst y
  rfl

theorem standardLubinTateFormalAdd_sub_left_addVal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x z :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hz : PowerSeries.HasEval z) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateFormalAdd hπ n x z - x) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring z := by
  let hvec : MvPowerSeries.HasEval (![x, z] : Fin 2 →
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :=
    hasEval_fin_two hx hz
  let ev :
      MvPowerSeries (Fin 2) F.valuationSubring →+*
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
    MvPowerSeries.eval₂Hom
      (φ := standardLubinTateLevelCoefficientHom hπ n)
      continuous_of_discreteTopology hvec
  let e :=
    ev (standardLubinTateFormalGroupRightDisplacementFactor hπ)
  have he : IsUnit e :=
    (standardLubinTateFormalGroupRightDisplacementFactor_isUnit hπ).map ev
  have hfactor := congrArg ev
    (standardLubinTateFormalGroup_rightDisplacement_factor hπ)
  have hdisplacement :
      standardLubinTateFormalAdd hπ n x z - x = z * e := by
    calc
      standardLubinTateFormalAdd hπ n x z - x =
          ev (SameUniformizer.standardFormalGroupPowerSeries hπ) -
            ev (MvPowerSeries.X (0 : Fin 2)) := by
        simp [standardLubinTateFormalAdd, ev,
          MvPowerSeries.coe_eval₂Hom]
      _ =
          ev
            (SameUniformizer.standardFormalGroupPowerSeries hπ -
              MvPowerSeries.X (0 : Fin 2)) :=
        (map_sub ev _ _).symm
      _ =
          ev
            (MvPowerSeries.X (1 : Fin 2) *
              standardLubinTateFormalGroupRightDisplacementFactor hπ) :=
        hfactor
      _ =
          ev (MvPowerSeries.X (1 : Fin 2)) *
            ev (standardLubinTateFormalGroupRightDisplacementFactor hπ) :=
        map_mul ev _ _
      _ = z * e := by
        simp [ev, e, MvPowerSeries.coe_eval₂Hom]
  rw [hdisplacement, IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 he, add_zero]

theorem standardLubinTateEndomorphismEvalAt_unit_addVal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubringˣ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismEvalAt hπ n x hx
          (a : F.valuationSubring)) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring x := by
  let ev :=
    standardLubinTateLevelPowerSeriesEval hπ n x hx
  let e :=
    ev (standardLubinTateEndomorphismLinearFactor hπ
      (a : F.valuationSubring))
  have he : IsUnit e :=
    (standardLubinTateEndomorphismLinearFactor_isUnit hπ a).map ev
  have hfactor := congrArg ev
    (standardLubinTateEndomorphism_eq_X_mul_linearFactor
      hπ (a : F.valuationSubring))
  have heval :
      standardLubinTateEndomorphismEvalAt hπ n x hx
          (a : F.valuationSubring) =
        x * e := by
    simpa [standardLubinTateEndomorphismEvalAt, ev, e] using hfactor
  rw [heval, IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 he, add_zero]

theorem standardLubinTateEndomorphismValue_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    standardLubinTateEndomorphismValue hπ n (π ^ k) =
      standardLubinTatePrimitivePointIterateInteger hπ n k := by
  exact
    standardLubinTateEndomorphismEvalAt_uniformizer_pow hπ n
      (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePointInteger_hasEval hπ n) k

theorem standardLubinTatePrimitivePointIterateInteger_hasEval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointIterateInteger hπ n k) := by
  rw [← standardLubinTateEndomorphismValue_uniformizer_pow hπ n k]
  exact standardLubinTateEndomorphismValue_hasEval hπ n (π ^ k)

private theorem exists_unit_mul_uniformizer_pow_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1)) :
    ∃ c : F.valuationSubringˣ,
      (a : F.valuationSubring) - 1 =
        (c : F.valuationSubring) * π ^ k := by
  have hamem :
      (a : F.valuationSubring) - 1 ∈
        F.toCompleteDVF.maximalIdeal ^ k :=
    (CompleteDVF.higherPrincipalUnitGroup.mem_iff
      F.toCompleteDVF k a).mp ha
  have hanot :
      (a : F.valuationSubring) - 1 ∉
        F.toCompleteDVF.maximalIdeal ^ (k + 1) := by
    intro h
    exact hnot
      ((CompleteDVF.higherPrincipalUnitGroup.mem_iff
        F.toCompleteDVF (k + 1) a).mpr h)
  have hdiv :
      π ^ k ∣ (a : F.valuationSubring) - 1 :=
    (F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      hπ k).mp hamem
  rcases hdiv with ⟨c, hc⟩
  have hcnot : c ∉ F.toCompleteDVF.maximalIdeal := by
    intro hcmem
    have hdeep :
        c * π ^ k ∈ F.toCompleteDVF.maximalIdeal ^ (k + 1) :=
      (F.toCompleteDVF.toDVF
        |>.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff
          hπ k c).mpr hcmem
    apply hanot
    rw [hc, mul_comm]
    exact hdeep
  have hcunit : IsUnit c :=
    (IsLocalRing.notMem_maximalIdeal).mp hcnot
  rcases hcunit with ⟨cunit, rfl⟩
  refine ⟨cunit, ?_⟩
  simpa [mul_comm] using hc

theorem standardLubinTateEndomorphismValue_sub_one_addVal_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismValue hπ n
          ((a : F.valuationSubring) - 1)) =
      (Nat.card F.residueField ^ k : ℕ) := by
  obtain ⟨c, hc⟩ :=
    exists_unit_mul_uniformizer_pow_of_exactDepth hπ a k ha hnot
  calc
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismValue hπ n
          ((a : F.valuationSubring) - 1)) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismEvalAt hπ n
          (standardLubinTatePrimitivePointIterateInteger hπ n k)
          (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k)
          (c : F.valuationSubring)) := by
            rw [hc, standardLubinTateEndomorphismValue_mul]
            apply congrArg
              (IsDiscreteValuationRing.addVal
                (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
            exact
              standardLubinTateEndomorphismEvalAt_congr_point_forPrimitiveDisplacement
                hπ n
                (standardLubinTateEndomorphismValue hπ n (π ^ k))
                (standardLubinTatePrimitivePointIterateInteger hπ n k)
                (standardLubinTateEndomorphismValue_hasEval hπ n (π ^ k))
                (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k)
                (standardLubinTateEndomorphismValue_uniformizer_pow hπ n k)
                (c : F.valuationSubring)
    _ =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointIterateInteger hπ n k) :=
      standardLubinTateEndomorphismEvalAt_unit_addVal hπ n
        (standardLubinTatePrimitivePointIterateInteger hπ n k)
        (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k) c
    _ = (Nat.card F.residueField ^ k : ℕ) :=
      standardLubinTatePrimitivePointIterateInteger_addVal hπ n k hk

theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointIntegerAction hπ n a -
          standardLubinTatePrimitivePointInteger hπ n) =
      (Nat.card F.residueField ^ k : ℕ) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let z :=
    standardLubinTateEndomorphismValue hπ n
      ((a : F.valuationSubring) - 1)
  have haction :
      standardLubinTatePrimitivePointIntegerAction hπ n a =
        standardLubinTateFormalAdd hπ n lambda z := by
    change
      standardLubinTateEndomorphismValue hπ n
          (a : F.valuationSubring) =
        standardLubinTateFormalAdd hπ n lambda z
    calc
      standardLubinTateEndomorphismValue hπ n
          (a : F.valuationSubring) =
        standardLubinTateEndomorphismValue hπ n
          (1 + ((a : F.valuationSubring) - 1)) := by
            congr 1
            ring
      _ =
        standardLubinTateFormalAdd hπ n
          (standardLubinTateEndomorphismValue hπ n 1)
          (standardLubinTateEndomorphismValue hπ n
            ((a : F.valuationSubring) - 1)) :=
        standardLubinTateEndomorphismValue_add hπ n 1
          ((a : F.valuationSubring) - 1)
      _ = standardLubinTateFormalAdd hπ n lambda z := by
        rw [standardLubinTateEndomorphismValue_one]
  rw [haction]
  calc
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateFormalAdd hπ n lambda z - lambda) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring z :=
      standardLubinTateFormalAdd_sub_left_addVal hπ n lambda z
        (standardLubinTatePrimitivePointInteger_hasEval hπ n)
        (standardLubinTateEndomorphismValue_hasEval hπ n
          ((a : F.valuationSubring) - 1))
    _ = (Nat.card F.residueField ^ k : ℕ) :=
      standardLubinTateEndomorphismValue_sub_one_addVal_of_exactDepth
        hπ n a k ha hnot hk

private theorem higherPrincipalUnitGroup_mem_of_le
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) {k r : ℕ} (hkr : k ≤ r)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF r) :
    a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff] at ha ⊢
  rw [F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
    hπ r] at ha
  rw [F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
    hπ k]
  exact (pow_dvd_pow π hkr).trans ha

private theorem
    mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a c : F.valuationSubringˣ) (r k : ℕ)
    (hsub :
      (a : F.valuationSubring) - 1 =
        (c : F.valuationSubring) * π ^ r) :
    a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k ↔
      k ≤ r := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff,
    F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hπ k]
  constructor
  · intro hdiv
    by_contra hkr
    have hrk : r + 1 ≤ k := by omega
    have hdeepDiv :
        π ^ (r + 1) ∣ (a : F.valuationSubring) - 1 :=
      (pow_dvd_pow π hrk).trans hdiv
    have hdeep :
        (a : F.valuationSubring) - 1 ∈
          F.toCompleteDVF.maximalIdeal ^ (r + 1) :=
      (F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
        hπ (r + 1)).mpr hdeepDiv
    have hcmem : (c : F.valuationSubring) ∈
        F.toCompleteDVF.maximalIdeal := by
      exact
        (F.toCompleteDVF.toDVF
          |>.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff
            hπ r (c : F.valuationSubring)).mp (by
          simpa [hsub] using hdeep)
    exact
      ((IsLocalRing.notMem_maximalIdeal).mpr c.isUnit) hcmem
  · intro hkr
    rcases pow_dvd_pow π hkr with ⟨b, hb⟩
    refine ⟨(c : F.valuationSubring) * b, ?_⟩
    rw [hsub, hb]
    ring

theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (hk : k ≤ n + 1) :
    ((Nat.card F.residueField ^ k : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTatePrimitivePointIntegerAction hπ n a -
            standardLubinTatePrimitivePointInteger hπ n) ↔
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  by_cases hdeep :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)
  · have hfix :=
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n a).2 hdeep
    have hmem :=
      higherPrincipalUnitGroup_mem_of_le hπ a hk hdeep
    constructor
    · intro
      exact hmem
    · intro
      rw [hfix, sub_self]
      simp
  · have hsubne :
        (a : F.valuationSubring) - 1 ≠ 0 := by
      intro hzero
      apply hdeep
      rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
      simp [hzero]
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨r, c, hsub⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        hsubne hπirr
    have hr : r ≤ n := by
      by_contra hrn
      apply hdeep
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c r (n + 1) hsub).2 (by omega)
    have hrmem :
        a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF r :=
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c r r hsub).2 le_rfl
    have hrnot :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (r + 1) := by
      rw [
        mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c r (r + 1) hsub]
      omega
    have hval :=
      standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
        hπ n a r hrmem hrnot hr
    rw [hval,
      mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c r k hsub]
    have hqone : 1 < Nat.card F.residueField :=
      Finite.one_lt_card
    constructor
    · intro hpow
      by_contra hkr
      have hrk : r < k := Nat.lt_of_not_ge hkr
      have hltNat :
          Nat.card F.residueField ^ r <
            Nat.card F.residueField ^ k :=
        Nat.pow_lt_pow_right hqone hrk
      have hlt :
          (Nat.card F.residueField ^ r : ℕ∞) <
            (Nat.card F.residueField ^ k : ℕ) := by
        exact_mod_cast hltNat
      exact (not_lt_of_ge hpow) hlt
    · intro hkr
      have hpowNat :
          Nat.card F.residueField ^ k ≤
            Nat.card F.residueField ^ r :=
        Nat.pow_le_pow_right (Nat.zero_lt_one.trans hqone) hkr
      exact_mod_cast hpowNat

theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem_of_pow_interval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k r : ℕ)
    (hkpos : 1 ≤ k) (hk : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    (((r + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTatePrimitivePointIntegerAction hπ n a -
            standardLubinTatePrimitivePointInteger hπ n)) ↔
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  constructor
  · intro hdisplacement
    by_contra hnot
    have hnotDeep :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
          (n + 1) := by
      intro hdeep
      exact hnot
        (higherPrincipalUnitGroup_mem_of_le hπ a hk hdeep)
    have hsubne :
        (a : F.valuationSubring) - 1 ≠ 0 := by
      intro hzero
      apply hnotDeep
      rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
      simp [hzero]
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨j, c, hsub⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        hsubne hπirr
    have hj : j ≤ n := by
      by_contra hjn
      apply hnotDeep
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j (n + 1) hsub).2 (by omega)
    have hjmem :
        a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF j :=
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c j j hsub).2 le_rfl
    have hjnot :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (j + 1) := by
      rw [
        mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j (j + 1) hsub]
      omega
    have hjk : j < k := by
      by_contra hjk
      apply hnot
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j k hsub).2 (by omega)
    have hval :=
      standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
        hπ n a j hjmem hjnot hj
    rw [hval] at hdisplacement
    have hdisplacementNat :
        r + 1 ≤ Nat.card F.residueField ^ j := by
      exact_mod_cast hdisplacement
    have hqpos : 0 < Nat.card F.residueField :=
      Nat.zero_lt_one.trans Finite.one_lt_card
    have hjpred : j ≤ k - 1 := by omega
    have hjpow :
        Nat.card F.residueField ^ j ≤
          Nat.card F.residueField ^ (k - 1) :=
      Nat.pow_le_pow_right hqpos hjpred
    omega
  · intro hmem
    have hthreshold :=
      (standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
        hπ n a k hk).2 hmem
    have hrqNat :
        r + 1 ≤ Nat.card F.residueField ^ k :=
      Nat.succ_le_of_lt hupper
    have hrq :
        ((r + 1 : ℕ) : ℕ∞) ≤
          (Nat.card F.residueField ^ k : ℕ) := by
      exact_mod_cast hrqNat
    exact hrq.trans hthreshold

section ParameterDisplacement

private noncomputable local instance
    standardLubinTateLevelField_finiteDimensional_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

private noncomputable local instance
    standardLubinTateLevelField_isGalois_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_isGalois hπ n

theorem standardLubinTateUnitParameterToGal_apply_primitivePointInteger
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    valuationSubringAutOfUniqueExtension
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
        (standardLubinTateUnitParameterToGal F hπ n a)
        (standardLubinTatePrimitivePointInteger hπ n) =
      standardLubinTatePrimitivePointIntegerAction hπ n
        (standardLubinTateUnitParameterChosenRepresentative F n a) := by
  apply Subtype.ext
  change
    standardLubinTateUnitParameterToGal F hπ n a
        (standardLubinTateLevelGenerator hπ n) =
      (standardLubinTatePrimitivePointIntegerAction hπ n
          (standardLubinTateUnitParameterChosenRepresentative F n a)).val
  change
    standardLubinTateUnitParameterAlgEquiv F hπ n a
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTateUnitParameterLevelRoot F hπ n a
  exact standardLubinTateUnitParameterAlgEquiv_apply_gen F hπ n a

theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_of_chosenRepresentative_exactDepth
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k : ℕ)
    (ha :
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      standardLubinTateUnitParameterChosenRepresentative F n a ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              hπ n)
            (standardLubinTateUnitParameterToGal F hπ n a)
            (standardLubinTatePrimitivePointInteger hπ n) -
          standardLubinTatePrimitivePointInteger hπ n) =
      (Nat.card F.residueField ^ k : ℕ) := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)
      k ha hnot hk

theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_chosenRepresentative_mem
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k : ℕ)
    (hk : k ≤ n + 1) :
    ((Nat.card F.residueField ^ k : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              (standardLubinTateUnitParameterToGal F hπ n a)
              (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n) ↔
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a) k hk

theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_chosenRepresentative_mem_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k r : ℕ)
    (hkpos : 1 ≤ k) (hk : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    (((r + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              (standardLubinTateUnitParameterToGal F hπ n a)
              (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n)) ↔
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem_of_pow_interval
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)
      k r hkpos hk hlower hupper

theorem standardLubinTateGal_displacement_addVal_le_of_ne
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (σ : Gal(standardLubinTateLevelField hπ n / K))
    (hne :
      valuationSubringAutOfUniqueExtension
          (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
            hπ n)
          σ (standardLubinTatePrimitivePointInteger hπ n) ≠
        standardLubinTatePrimitivePointInteger hπ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              hπ n)
            σ (standardLubinTatePrimitivePointInteger hπ n) -
          standardLubinTatePrimitivePointInteger hπ n) ≤
      ((Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  let representative :=
    standardLubinTateUnitParameterChosenRepresentative F n a
  have hnotDeep :
      representative ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) := by
    intro hdeep
    apply hne
    rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
    exact
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n representative).2 hdeep
  have hsubne :
      (representative : F.valuationSubring) - 1 ≠ 0 := by
    intro hzero
    apply hnotDeep
    rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
    simp [hzero]
  have hπirr : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
  obtain ⟨k, c, hsub⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hsubne hπirr
  have hk : k ≤ n := by
    by_contra hkn
    apply hnotDeep
    exact
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ representative c k (n + 1) hsub).2 (by omega)
  have hkmem :
      representative ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k :=
    (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
      hπ representative c k k hsub).2 le_rfl
  have hknot :
      representative ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1) := by
    rw [
      mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ representative c k (k + 1) hsub]
    omega
  have hval :=
    standardLubinTateUnitParameterToGal_displacement_addVal_of_chosenRepresentative_exactDepth
      F hπ n a k hkmem hknot hk
  rw [hval]
  exact_mod_cast
    Nat.pow_le_pow_right
      (Nat.zero_lt_one.trans Finite.one_lt_card) hk

end ParameterDisplacement

end AnalyticValuation

end LubinTate

end
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanHilbert90
section
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand

noncomputable section

namespace LocalClassFieldTheory

variable {K L : Type}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem localHerbrandHMinusOne_subsingleton
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    letI : FiniteDimensional vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    letI : IsGalois vK.Completion
        (LocalizedCompletion vK w) :=
      HilbertRamification.algebraicLocalization_isGalois vK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    Subsingleton
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen)) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let :=
    decompositionGroupLocalUnitsAction vK hvK w
  let E :=
    localHerbrandHMinusOneEquivUnitsTateHminusOne
      vK hvK w σ hgen
  let g :=
    localizedCompletionGaloisGenerator
      vK hvK w σ hgen
  let hg :=
    localizedCompletionGaloisGenerator_generates
      vK hvK w σ hgen
  have hzero :
      CategoryTheory.Limits.IsZero
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) (-1)) :=
    hilbert90_unitsTateHminusOne_isZero
      vK.Completion (LocalizedCompletion vK w) g hg
  let :
      Subsingleton
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits vK.Completion
            (LocalizedCompletion vK w)) (-1)) :=
    ModuleCat.subsingleton_of_isZero hzero
  exact
    ⟨fun x y =>
      E.injective (Subsingleton.elim (E x) (E y))⟩

theorem localHerbrandHMinusOne_card_eq_one_of_absoluteValue
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    letI : FiniteDimensional vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    letI : IsGalois vK.Completion
        (LocalizedCompletion vK w) :=
      HilbertRamification.algebraicLocalization_isGalois vK w
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI :=
      decompositionGroupLocalUnitsAction vK hvK w
    Nat.card
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion vK w)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen)) = 1 := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let :=
    decompositionGroupLocalUnitsAction vK hvK w
  let :
      Subsingleton
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion vK w)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.1)
            σ hgen)) :=
    localHerbrandHMinusOne_subsingleton
      vK hvK w σ hgen
  exact Nat.card_unique

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.EmbeddingNorm
section
open scoped BigOperators TensorProduct
open NumberField

noncomputable section

namespace RelativeIdeleGroup

universe u v w z

section EmbeddingsIntoGaloisExtension

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]

def embeddingToAlgebraicClosure :
    (L →ₐ[K] M) →
      (L →ₐ[K] AlgebraicClosure M) :=
  fun f =>
    (IsScalarTower.toAlgHom K M
      (AlgebraicClosure M)).comp f

omit [Algebra L M] [IsScalarTower K L M] in
theorem embeddingToAlgebraicClosure_injective :
    Function.Injective
      (embeddingToAlgebraicClosure
        (K := K) (L := L) (M := M)) := by
  intro f g h
  ext x
  exact
    (algebraMap M (AlgebraicClosure M)).injective
      (DFunLike.congr_fun h x)

theorem embeddingToAlgebraicClosure_surjective
    [FiniteDimensional K M] [Normal K M] :
    Function.Surjective
      (embeddingToAlgebraicClosure
        (K := K) (L := L) (M := M)) := by
  intro f
  let C := AlgebraicClosure M
  let e : C →ₐ[K] C := f.liftNormal C
  let r : M →ₐ[K] M := e.restrictNormal M
  let j : L →ₐ[K] M :=
    IsScalarTower.toAlgHom K L M
  refine ⟨r.comp j, ?_⟩
  ext x
  change algebraMap M C
      (r (algebraMap L M x)) = f x
  rw [AlgHom.restrictNormal_commutes]
  change e (algebraMap L C x) = f x
  exact f.liftNormal_commutes C x

noncomputable def embeddingToAlgebraicClosureEquiv
    [FiniteDimensional K M] [Normal K M] :
    (L →ₐ[K] M) ≃
      (L →ₐ[K] AlgebraicClosure M) :=
  Equiv.ofBijective embeddingToAlgebraicClosure
    ⟨embeddingToAlgebraicClosure_injective,
      embeddingToAlgebraicClosure_surjective⟩

def fixingSubextension :
    Subgroup (M ≃ₐ[K] M) :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup

def restrictToSubextension
    (σ : M ≃ₐ[K] M) : L →ₐ[K] M :=
  σ.toAlgHom.comp
    (IsScalarTower.toAlgHom K L M)

noncomputable def liftSubextensionEmbedding
    [Normal K M] (f : L →ₐ[K] M) :
    M ≃ₐ[K] M :=
  AlgEquiv.ofBijective (f.liftNormal M)
    (AlgHom.normal_bijective K M M _)

theorem restrict_liftSubextensionEmbedding
    [Normal K M] (f : L →ₐ[K] M) :
    restrictToSubextension
        (liftSubextensionEmbedding f) = f := by
  ext x
  exact f.liftNormal_commutes M x

noncomputable def cosetToEmbedding
    [Normal K M] :
    (M ≃ₐ[K] M) ⧸
        fixingSubextension (K := K) (L := L) (M := M) →
      (L →ₐ[K] M) :=
  fun q ↦
    Quotient.liftOn' q restrictToSubextension (by
      intro σ τ hστ
      rw [QuotientGroup.leftRel_apply] at hστ
      ext x
      have hfix :=
        (IntermediateField.mem_fixingSubgroup_iff
          (IsScalarTower.toAlgHom K L M).fieldRange
          (σ⁻¹ * τ)).1 hστ
          (algebraMap L M x)
          (by exact ⟨x, rfl⟩)
      change σ (algebraMap L M x) =
        τ (algebraMap L M x)
      have ht : τ = σ * (σ⁻¹ * τ) := by
        group
      rw [ht, AlgEquiv.mul_apply, hfix])

noncomputable def cosetEquivEmbedding
    [Normal K M] :
    (M ≃ₐ[K] M) ⧸
        fixingSubextension (K := K) (L := L) (M := M) ≃
      (L →ₐ[K] M) where
  toFun := cosetToEmbedding
  invFun f :=
    (liftSubextensionEmbedding f :
      (M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M))
  right_inv f :=
    restrict_liftSubextensionEmbedding f
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro σ
    apply QuotientGroup.eq.mpr
    change
      (liftSubextensionEmbedding
          (restrictToSubextension σ))⁻¹ * σ ∈
        (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff
      (IsScalarTower.toAlgHom K L M).fieldRange]
    intro y hy
    rcases hy with ⟨x, rfl⟩
    change
      ((liftSubextensionEmbedding
          (restrictToSubextension σ))⁻¹ * σ)
          (algebraMap L M x) =
        algebraMap L M x
    rw [AlgEquiv.mul_apply]
    have hres :=
      DFunLike.congr_fun
        (restrict_liftSubextensionEmbedding
          (restrictToSubextension σ)) x
    change
      liftSubextensionEmbedding
          (restrictToSubextension σ)
          (algebraMap L M x) =
        σ (algebraMap L M x) at hres
    rw [← hres]
    exact
      (liftSubextensionEmbedding
        (restrictToSubextension σ)).symm_apply_apply
          (algebraMap L M x)

theorem norm_eq_prod_embeddings_in_galoisExtension
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] (x : L) :
    algebraMap K M (Algebra.norm K x) =
      ∏ f : L →ₐ[K] M, f x := by
  let : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L M
  apply
    (algebraMap M
      (AlgebraicClosure M)).injective
  rw [map_prod]
  calc
    algebraMap M (AlgebraicClosure M)
        (algebraMap K M (Algebra.norm K x)) =
      algebraMap K (AlgebraicClosure M)
        (Algebra.norm K x) := by
          rw [IsScalarTower.algebraMap_apply
            K M (AlgebraicClosure M)]
    _ = ∏ f : L →ₐ[K] AlgebraicClosure M, f x :=
      Algebra.norm_eq_prod_embeddings K
        (AlgebraicClosure M) x
    _ = ∏ f : L →ₐ[K] M,
        algebraMap M (AlgebraicClosure M) (f x) := by
      exact ((embeddingToAlgebraicClosureEquiv
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ f x)).symm

end EmbeddingsIntoGaloisExtension

section UniversalPolynomial

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M]

local instance :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

def embeddingPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M) :
    MvPolynomial ι M :=
  ∑ i, MvPolynomial.X i *
    MvPolynomial.C (f (b i))

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in
@[simp]
theorem eval_embeddingPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M)
    (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K M (b.repr x i))
        (embeddingPolynomial b f) =
      f x := by
  rw [embeddingPolynomial, map_sum]
  simp only [map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  calc
    ∑ i, algebraMap K M (b.repr x i) *
        f (b i) =
      ∑ i, f ((b.repr x i) • b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Algebra.smul_def]
    _ = f (∑ i, (b.repr x i) • b i) := by
      rw [map_sum]
    _ = f x := by rw [b.sum_repr]

def embeddingProductPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial ι M :=
  ∏ f : L →ₐ[K] M, embeddingPolynomial b f

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K M] [IsGalois K M] in
@[simp]
theorem eval_embeddingProductPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K M (b.repr x i))
        (embeddingProductPolynomial
          (M := M) b) =
      ∏ f : L →ₐ[K] M, f x := by
  simp [embeddingProductPolynomial]

theorem map_normPolynomial_eq_embeddingProductPolynomial
    [Infinite K]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial.map (algebraMap K M)
        (normPolynomial b) =
      embeddingProductPolynomial (M := M) b := by
  apply MvPolynomial.funext_set
    (fun _ : ι ↦ Set.range (algebraMap K M))
  · intro i
    exact Set.infinite_range_of_injective
      (algebraMap K M).injective
  · intro c hc
    choose d hd using fun i ↦
      hc i (Set.mem_univ i)
    let x : L :=
      b.repr.symm (Finsupp.equivFunOnFinite.symm d)
    have hcoords :
        c = fun i ↦
          algebraMap K M (b.repr x i) := by
      funext i
      calc
        c i = algebraMap K M (d i) :=
          (hd i).symm
        _ = algebraMap K M (b.repr x i) := by
          simp [x]
    rw [hcoords, eval_embeddingProductPolynomial]
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (algebraMap K M)
        ((algebraMap K M) ∘
          fun i ↦ b.repr x i)
        (normPolynomial b) =
      _
    rw [← MvPolynomial.eval₂_comp]
    rw [eval_normPolynomial]
    exact
      norm_eq_prod_embeddings_in_galoisExtension x

def scalarEmbedding
    (A : Type*) [CommRing A] [Algebra K A]
    (f : L →ₐ[K] M) :
    A ⊗[K] L →ₐ[A] A ⊗[K] M :=
  Algebra.TensorProduct.map
    (AlgHom.id A A) f

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in
@[simp]
theorem scalarEmbedding_tmul
    (A : Type*) [CommRing A] [Algebra K A]
    (f : L →ₐ[K] M) (a : A) (x : L) :
    scalarEmbedding A f (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] f x :=
  rfl

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in

theorem eval₂_embeddingPolynomial_baseChange
    (A : Type*) [CommRing A] [Algebra K A]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M)
    (x : A ⊗[K] L) :
    MvPolynomial.eval₂
        ((Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := M)).toRingHom)
        (fun i ↦
          (Algebra.TensorProduct.includeLeft
            (R := K) (S := K) (A := A) (B := M))
            ((Algebra.TensorProduct.basis A b).repr x i))
        (embeddingPolynomial b f) =
      scalarEmbedding A f x := by
  simp only [embeddingPolynomial,
    MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_C]
  calc
    ∑ i,
        (Algebra.TensorProduct.includeLeft
          (R := K) (S := K) (A := A) (B := M))
          ((Algebra.TensorProduct.basis A b).repr x i) *
        (Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := M))
          (f (b i)) =
      ∑ i, scalarEmbedding A f
        (((Algebra.TensorProduct.basis A b).repr x i) •
          Algebra.TensorProduct.basis A b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Algebra.TensorProduct.basis_apply,
          Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.smul_def]
    _ = scalarEmbedding A f
        (∑ i,
          ((Algebra.TensorProduct.basis A b).repr x i) •
            Algebra.TensorProduct.basis A b i) := by
      rw [map_sum]
    _ = scalarEmbedding A f x := by
      rw [(Algebra.TensorProduct.basis A b).sum_repr]

theorem includeLeft_norm_eq_prod_scalarEmbeddings
    [Infinite K]
    (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] (x : A ⊗[K] L) :
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ f : L →ₐ[K] M,
        scalarEmbedding A f x := by
  classical
  let b := Module.Free.chooseBasis K L
  let c : Module.Free.ChooseBasisIndex K L → A :=
    fun i ↦
      (Algebra.TensorProduct.basis A b).repr x i
  let iL : A →+* A ⊗[K] M :=
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M)).toRingHom
  let iR : M →+* A ⊗[K] M :=
    (Algebra.TensorProduct.includeRight
      (R := K) (A := A) (B := M)).toRingHom
  have hmaps :
      iL.comp (algebraMap K A) =
        iR.comp (algebraMap K M) := by
    ext t
    simp [iL, iR]
  have hleft :
      MvPolynomial.eval₂ iR
          (fun i ↦ iL (c i))
          (MvPolynomial.map (algebraMap K M)
            (normPolynomial b)) =
        iL (Algebra.norm A x) := by
    rw [MvPolynomial.eval₂_map]
    rw [← hmaps]
    rw [← MvPolynomial.hom_eval₂]
    rw [eval₂_normPolynomial_baseChange]
  have hright :
      MvPolynomial.eval₂ iR
          (fun i ↦ iL (c i))
          (embeddingProductPolynomial
            (M := M) b) =
        ∏ f : L →ₐ[K] M,
          scalarEmbedding A f x := by
    rw [embeddingProductPolynomial,
      MvPolynomial.eval₂_prod]
    apply Finset.prod_congr rfl
    intro f hf
    exact
      eval₂_embeddingPolynomial_baseChange
        A b f x
  change iL (Algebra.norm A x) =
    ∏ f : L →ₐ[K] M,
      scalarEmbedding A f x
  rw [← hright, ← hleft,
    map_normPolynomial_eq_embeddingProductPolynomial b]

theorem includeLeft_norm_eq_prod_galoisCosets
    [Infinite K]
    (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] (x : A ⊗[K] L) :
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        scalarEmbedding A
          (cosetEquivEmbedding q) x := by
  calc
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ f : L →ₐ[K] M,
        scalarEmbedding A f x :=
      includeLeft_norm_eq_prod_scalarEmbeddings
        (K := K) (L := L) (M := M) A x
    _ = ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        scalarEmbedding A
          (cosetEquivEmbedding q) x := by
      exact
        ((cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ scalarEmbedding A f x)).symm

end UniversalPolynomial

section RelativeAdeles

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [NumberField K]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M]

local instance :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

def adeleEmbedding (f : L →ₐ[K] M) :
    RelativeAdeleRing K L →ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K M :=
  scalarEmbedding
    (NumberField.AdeleRing (𝓞 K) K) f

def ideleEmbedding (f : L →ₐ[K] M) :
    RelativeIdeleGroup K L →*
      RelativeIdeleGroup K M :=
  Units.map (adeleEmbedding f).toMonoidHom

theorem adeleInclusion_norm_eq_prod_embeddings
    (x : RelativeAdeleRing K L) :
    adeleInclusion K M
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K) x) =
      ∏ f : L →ₐ[K] M,
        adeleEmbedding f x := by
  exact
    includeLeft_norm_eq_prod_scalarEmbeddings
      (K := K) (L := L) (M := M)
      (NumberField.AdeleRing (𝓞 K) K) x

theorem inclusion_norm_eq_prod_embeddings
    (a : RelativeIdeleGroup K L) :
    inclusion K M (norm K L a) =
      ∏ f : L →ₐ[K] M,
        ideleEmbedding f a := by
  apply Units.ext
  simp only [inclusion, norm, MonoidHom.comp_apply,
    Units.coe_map, Units.coe_prod, ideleEmbedding,
    adeleEmbedding]
  exact
    adeleInclusion_norm_eq_prod_embeddings
      (K := K) (L := L) (M := M)
      (a : RelativeAdeleRing K L)

theorem inclusion_norm_eq_prod_galoisCosets
    (a : RelativeIdeleGroup K L) :
    inclusion K M (norm K L a) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        ideleEmbedding
          (cosetEquivEmbedding q) a := by
  calc
    inclusion K M (norm K L a) =
      ∏ f : L →ₐ[K] M,
        ideleEmbedding f a :=
      inclusion_norm_eq_prod_embeddings
        (K := K) (L := L) (M := M) a
    _ = ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        ideleEmbedding
          (cosetEquivEmbedding q) a := by
      exact
        ((cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ ideleEmbedding f a)).symm

end RelativeAdeles

end RelativeIdeleGroup
end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicTorsionField
section
noncomputable section

namespace KummerTheory

open scoped IsMulCommutative

def rationalCyclotomicTorsionClosure :
    ClosedSubgroup
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) where
  toSubgroup :=
    (CommGroup.torsion
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)).topologicalClosure
  isClosed' :=
    Subgroup.isClosed_topologicalClosure _

def rationalCyclotomicTorsionFixedField :
    IntermediateField ℚ rationalCyclotomicField :=
  IntermediateField.fixedField
    rationalCyclotomicTorsionClosure.toSubgroup

noncomputable instance
    rationalCyclotomicTorsionFixedField_isIntegral :
    Algebra.IsIntegral ℚ rationalCyclotomicTorsionFixedField := by
  rw [Algebra.isIntegral_def]
  intro x
  exact IntermediateField.isIntegral_iff.mpr
    (Algebra.IsIntegral.isIntegral
      (x : rationalCyclotomicField))

noncomputable instance
    rationalCyclotomicTorsionFixedField_normal :
    Normal ℚ rationalCyclotomicTorsionFixedField := by
  let : Subgroup.Normal rationalCyclotomicTorsionClosure.toSubgroup :=
    inferInstance
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  rintro σ x ⟨a, ha, rfl⟩ τ
  exact
    (AlgEquiv.symm_apply_eq σ).mp
      (ha
        ⟨σ⁻¹ * τ * σ,
          Subgroup.Normal.conj_mem'
            (H := rationalCyclotomicTorsionClosure.toSubgroup)
            inferInstance τ.1 τ.2 σ⟩)

noncomputable instance
    rationalCyclotomicTorsionFixedField_isGalois :
    IsGalois ℚ rationalCyclotomicTorsionFixedField :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

noncomputable instance
    rationalCyclotomicTorsionFixedField_isAbelianGalois :
    IsAbelianGalois ℚ rationalCyclotomicTorsionFixedField :=
  IsAbelianGalois.tower_bot ℚ rationalCyclotomicTorsionFixedField
    rationalCyclotomicField

end KummerTheory
end
end

