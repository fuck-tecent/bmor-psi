import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book060LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book061LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book063LocalField

-- ClassFieldTheory.LubinTate.Padic.CompletedUnramifiedField
section
noncomputable section

namespace LubinTate

open Filter
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open scoped Topology Valued WithZero

abbrev padicCompletedUnramifiedField (p : ℕ) [Fact p.Prime] :=
  FractionRing (padicCompletedUnramifiedWittRing p)

theorem padicCompletedUnramifiedWittRing_maximalIdeal
    (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (padicCompletedUnramifiedWittRing p) =
      Ideal.span
        ({(p : padicCompletedUnramifiedWittRing p)} : Set
          (padicCompletedUnramifiedWittRing p)) := by
  rw [← WittVector.ker_constantCoeff]
  exact
    (IsLocalRing.ker_eq_maximalIdeal
      (WittVector.constantCoeff :
        padicCompletedUnramifiedWittRing p →+*
          AlgebraicClosure (ZMod p))
      (WittVector.constantCoeff_surjective p)).symm

abbrev padicCompletedUnramifiedValuation
    (p : ℕ) [Fact p.Prime] :
    Valuation (padicCompletedUnramifiedField p) ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal
    (padicCompletedUnramifiedWittRing p)).valuation
      (padicCompletedUnramifiedField p)

noncomputable instance padicCompletedUnramifiedFieldValued
    (p : ℕ) [Fact p.Prime] :
    Valued (padicCompletedUnramifiedField p) ℤᵐ⁰ :=
  Valued.mk' (padicCompletedUnramifiedValuation p)

noncomputable def
    padicCompletedUnramifiedWittRingEquivValuationSubring
    (p : ℕ) [Fact p.Prime] :
    padicCompletedUnramifiedWittRing p ≃+*
      (padicCompletedUnramifiedValuation p).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring
    (A := padicCompletedUnramifiedWittRing p)
    (K := padicCompletedUnramifiedField p)

theorem padicCompletedUnramifiedValuation_isAdicComplete
    (p : ℕ) [Fact p.Prime] :
    IsAdicComplete
      (IsLocalRing.maximalIdeal
        (padicCompletedUnramifiedValuation p).valuationSubring)
      (padicCompletedUnramifiedValuation p).valuationSubring := by
  let W := padicCompletedUnramifiedWittRing p
  let v := padicCompletedUnramifiedValuation p
  let e : W ≃+* v.valuationSubring :=
    padicCompletedUnramifiedWittRingEquivValuationSubring p
  let : Algebra W v.valuationSubring := e.toRingHom.toAlgebra
  let eLin : W ≃ₗ[W] v.valuationSubring :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (r * x) =
          (algebraMap W v.valuationSubring r) * e x
        simp [RingHom.algebraMap_toAlgebra] }
  have hcompleteW :
      IsAdicComplete (IsLocalRing.maximalIdeal W) W := by
    rw [show IsLocalRing.maximalIdeal W =
      Ideal.span ({(p : W)} : Set W) by
        simpa only [W] using
          padicCompletedUnramifiedWittRing_maximalIdeal p]
    infer_instance
  let : IsAdicComplete (IsLocalRing.maximalIdeal W) W :=
    hcompleteW
  have hcompleteAsW :
      IsAdicComplete (IsLocalRing.maximalIdeal W)
        v.valuationSubring :=
    isAdicComplete_of_linearEquiv
      (M := W) (N := v.valuationSubring)
      (IsLocalRing.maximalIdeal W) eLin
  have hcompleteMap :
      IsAdicComplete
        ((IsLocalRing.maximalIdeal W).map
          (algebraMap W v.valuationSubring))
        v.valuationSubring :=
    (isAdicComplete_map_algebraMap_iff
      (I := IsLocalRing.maximalIdeal W)
      (S := v.valuationSubring)).2 hcompleteAsW
  rw [RingHom.algebraMap_toAlgebra,
    ValuationTheory.ringEquiv_map_maximalIdeal e] at hcompleteMap
  simpa only [v] using hcompleteMap

noncomputable def padicCompletedUnramifiedCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    CompleteDVF (padicCompletedUnramifiedField p) where
  ValueGroup := ℤᵐ⁰
  valuation := padicCompletedUnramifiedValuation p
  instCompleteDiscrete :=
    { isRankOneDiscrete := inferInstance
      isAdicComplete :=
        padicCompletedUnramifiedValuation_isAdicComplete p }

theorem
    padicCompletedUnramifiedWittRing_intValuation_frobenius
    (p : ℕ) [Fact p.Prime]
    (x : padicCompletedUnramifiedWittRing p) :
    (IsDiscreteValuationRing.maximalIdeal
        (padicCompletedUnramifiedWittRing p)).intValuation
        (WittVector.frobenius x) =
      (IsDiscreteValuationRing.maximalIdeal
        (padicCompletedUnramifiedWittRing p)).intValuation x := by
  let W := padicCompletedUnramifiedWittRing p
  let v := IsDiscreteValuationRing.maximalIdeal W
  by_cases hx : x = 0
  · subst x
    simp
  obtain ⟨m, u, hxu⟩ :=
    WittVector.exists_eq_pow_p_mul' x hx
  have hu : v.intValuation (u : W) = 1 := by
    apply
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
    change (u : W) ∉ IsLocalRing.maximalIdeal W
    intro hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem u.isUnit
  have hfuUnit :
      IsUnit (WittVector.frobenius (u : W)) :=
    u.isUnit.map WittVector.frobenius
  have hfu :
      v.intValuation (WittVector.frobenius (u : W)) = 1 := by
    apply
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
    change
      WittVector.frobenius (u : W) ∉
        IsLocalRing.maximalIdeal W
    intro hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem hfuUnit
  rw [hxu]
  calc
    v.intValuation
        (WittVector.frobenius
          ((p : W) ^ m * (u : W))) =
        v.intValuation
          ((p : W) ^ m * WittVector.frobenius (u : W)) := by
      rw [map_mul, map_pow, map_natCast]
    _ =
        v.intValuation (p : W) ^ m *
          v.intValuation (WittVector.frobenius (u : W)) := by
      rw [map_mul, map_pow]
    _ = v.intValuation (p : W) ^ m := by
      rw [hfu, mul_one]
    _ =
        v.intValuation (p : W) ^ m *
          v.intValuation (u : W) := by
      rw [hu, mul_one]
    _ = v.intValuation ((p : W) ^ m * (u : W)) := by
      rw [map_mul, map_pow]

theorem padicIntToCompletedUnramifiedWittRing_injective
    (p : ℕ) [Fact p.Prime] :
    Function.Injective (padicIntToCompletedUnramifiedWittRing p) := by
  exact
    (WittVector.map_injective
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).comp
      (WittVector.equiv p).symm.injective

noncomputable instance padicCompletedUnramifiedFieldAlgebra
    (p : ℕ) [Fact p.Prime] :
    Algebra ℚ_[p] (padicCompletedUnramifiedField p) := by
  let g : ℤ_[p] →+* padicCompletedUnramifiedField p :=
    (algebraMap (padicCompletedUnramifiedWittRing p)
      (padicCompletedUnramifiedField p)).comp
      (padicIntToCompletedUnramifiedWittRing p)
  have hg : Function.Injective g :=
    (IsFractionRing.injective
      (padicCompletedUnramifiedWittRing p)
      (padicCompletedUnramifiedField p)).comp
      (padicIntToCompletedUnramifiedWittRing_injective p)
  exact (IsFractionRing.lift hg).toAlgebra

@[simp]
theorem padicCompletedUnramifiedField_algebraMap_padicInt
    (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    algebraMap ℚ_[p] (padicCompletedUnramifiedField p)
        (algebraMap ℤ_[p] ℚ_[p] z) =
      algebraMap (padicCompletedUnramifiedWittRing p)
        (padicCompletedUnramifiedField p)
        (padicIntToCompletedUnramifiedWittRing p z) := by
  change IsFractionRing.lift _ (algebraMap ℤ_[p] ℚ_[p] z) = _
  exact IsFractionRing.lift_algebraMap _ z

noncomputable def padicCompletedUnramifiedIntegerMap
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).valuationSubring →+*
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
  (padicCompletedUnramifiedWittRingEquivValuationSubring p).toRingHom.comp
    (padicValuationSubringToCompletedUnramifiedWittRing p)

@[simp]
theorem padicCompletedUnramifiedIntegerMap_coe
    (p : ℕ) [Fact p.Prime]
    (z : (padicLocalField p).valuationSubring) :
    ((padicCompletedUnramifiedIntegerMap p z :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      algebraMap ℚ_[p] (padicCompletedUnramifiedField p) (z : ℚ_[p]) := by
  let a : ℤ_[p] := (padicIntEquivValuationSubring p).symm z
  have hz : padicIntEquivValuationSubring p a = z :=
    (padicIntEquivValuationSubring p).apply_symm_apply z
  rw [← hz]
  change
    (((padicCompletedUnramifiedWittRingEquivValuationSubring p)
        (padicValuationSubringToCompletedUnramifiedWittRing p
          (padicIntEquivValuationSubring p a)) :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      algebraMap ℚ_[p] (padicCompletedUnramifiedField p)
        (algebraMap ℤ_[p] ℚ_[p] a)
  have hsource :
      padicValuationSubringToCompletedUnramifiedWittRing p
          (padicIntEquivValuationSubring p a) =
        padicIntToCompletedUnramifiedWittRing p a := by
    change
      padicIntToCompletedUnramifiedWittRing p
          ((padicIntEquivValuationSubring p).symm
            (padicIntEquivValuationSubring p a)) =
        padicIntToCompletedUnramifiedWittRing p a
    rw [RingEquiv.symm_apply_apply]
  rw [hsource]
  change
    algebraMap (padicCompletedUnramifiedWittRing p)
        (padicCompletedUnramifiedField p)
        (padicIntToCompletedUnramifiedWittRing p a) =
      algebraMap ℚ_[p] (padicCompletedUnramifiedField p)
        (algebraMap ℤ_[p] ℚ_[p] a)
  exact (padicCompletedUnramifiedField_algebraMap_padicInt p a).symm

theorem padicCompletedUnramifiedIntegerMap_map_maximalIdeal
    (p : ℕ) [Fact p.Prime] :
    Ideal.map (padicCompletedUnramifiedIntegerMap p)
        (padicLocalField p).maximalIdeal =
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  let W := padicCompletedUnramifiedWittRing p
  let e : W ≃+*
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
    padicCompletedUnramifiedWittRingEquivValuationSubring p
  have hπ :
      (padicLocalField p).toCompleteDVF.valuation.IsUniformizer
        ((padicIntEquivValuationSubring p (p : ℤ_[p]) :
          (padicLocalField p).valuationSubring) : ℚ_[p]) := by
    change (padicDVRValuation p).IsUniformizer
      ((padicIntEquivValuationSubring p (p : ℤ_[p]) :
        (padicDVRValuation p).valuationSubring) : ℚ_[p])
    simpa using padicDVRValuation_isUniformizer_p p
  have hW :
      Ideal.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (padicLocalField p).maximalIdeal =
        IsLocalRing.maximalIdeal W := by
    change
      Ideal.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (padicLocalField p).toCompleteDVF.maximalIdeal =
        IsLocalRing.maximalIdeal W
    rw [(padicLocalField p).toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ,
      padicCompletedUnramifiedWittRing_maximalIdeal,
      Ideal.map_span]
    exact congrArg (Ideal.span : Set W → Ideal W)
      ((Set.image_singleton
        (f := padicValuationSubringToCompletedUnramifiedWittRing p)
        (a := show (padicLocalField p).valuationSubring from
          padicIntEquivValuationSubring p (p : ℤ_[p]))).trans
            (congrArg (fun x : W => ({x} : Set W))
              (padicValuationSubringToCompletedUnramifiedWittRing_uniformizer p)))
  change
    Ideal.map
        (e.toRingHom.comp
          (padicValuationSubringToCompletedUnramifiedWittRing p))
        (padicLocalField p).maximalIdeal =
      IsLocalRing.maximalIdeal
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring
  calc
    Ideal.map
        (e.toRingHom.comp
          (padicValuationSubringToCompletedUnramifiedWittRing p))
        (padicLocalField p).maximalIdeal =
        Ideal.map e.toRingHom
          (Ideal.map
            (padicValuationSubringToCompletedUnramifiedWittRing p)
            (padicLocalField p).maximalIdeal) :=
      (Ideal.map_map
        (padicValuationSubringToCompletedUnramifiedWittRing p)
        e.toRingHom).symm
    _ = Ideal.map e.toRingHom (IsLocalRing.maximalIdeal W) := by
      rw [hW]
    _ =
        IsLocalRing.maximalIdeal
          (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
      ValuationTheory.ringEquiv_map_maximalIdeal e

theorem padicCompletedUnramifiedValuation_hasExtension
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.HasExtension
      (padicCompletedUnramifiedCompleteDVF p).valuation := by
  let f := padicCompletedUnramifiedIntegerMap p
  let : IsLocalHom f := by
    apply ((IsLocalRing.local_hom_TFAE f).out 3 1).mp
    rw [padicCompletedUnramifiedIntegerMap_map_maximalIdeal]
  exact
    ValuationTheory.DiscreteValuationField.ValuedExtension.valuation_hasExtension_of_local_valuationSubring_map
        (padicLocalField p).toCompleteDVF
        (padicCompletedUnramifiedCompleteDVF p)
        f
        (padicCompletedUnramifiedIntegerMap_coe p)

noncomputable instance
    padicCompletedUnramifiedValuation_hasExtensionInstance
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.HasExtension
      (padicCompletedUnramifiedCompleteDVF p).valuation :=
  padicCompletedUnramifiedValuation_hasExtension p

noncomputable def padicCompletedUnramifiedFrobenius
    (p : ℕ) [Fact p.Prime] :
    padicCompletedUnramifiedField p ≃ₐ[ℚ_[p]]
      padicCompletedUnramifiedField p := by
  let k := AlgebraicClosure (ZMod p)
  let W := padicCompletedUnramifiedWittRing p
  let E := padicCompletedUnramifiedField p
  let φ : E ≃+* E :=
    IsFractionRing.ringEquivOfRingEquiv
      (WittVector.frobeniusEquiv p k)
  refine
    { __ := φ
      commutes' := ?_ }
  intro x
  have h :
      φ.toRingHom.comp (algebraMap ℚ_[p] E) =
        algebraMap ℚ_[p] E := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro z
    rw [RingHom.comp_apply,
      padicCompletedUnramifiedField_algebraMap_padicInt]
    dsimp only [φ]
    change
      IsFractionRing.ringEquivOfRingEquiv
          (WittVector.frobeniusEquiv p k)
          (algebraMap W E
            (padicIntToCompletedUnramifiedWittRing p z)) =
        algebraMap W E
          (padicIntToCompletedUnramifiedWittRing p z)
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change
      algebraMap W E
          (WittVector.frobenius
            (padicIntToCompletedUnramifiedWittRing p z)) =
        algebraMap W E
          (padicIntToCompletedUnramifiedWittRing p z)
    rw [padicIntToCompletedUnramifiedWittRing_frobenius]
  exact RingHom.congr_fun h x

@[simp]
theorem padicCompletedUnramifiedFrobenius_algebraMap_witt
    (p : ℕ) [Fact p.Prime]
    (x : padicCompletedUnramifiedWittRing p) :
    padicCompletedUnramifiedFrobenius p
        (algebraMap (padicCompletedUnramifiedWittRing p)
          (padicCompletedUnramifiedField p) x) =
      algebraMap (padicCompletedUnramifiedWittRing p)
        (padicCompletedUnramifiedField p)
        (WittVector.frobenius x) := by
  unfold padicCompletedUnramifiedFrobenius
  change
    IsFractionRing.ringEquivOfRingEquiv
        (WittVector.frobeniusEquiv p
          (AlgebraicClosure (ZMod p)))
        (algebraMap (padicCompletedUnramifiedWittRing p)
          (padicCompletedUnramifiedField p) x) =
      algebraMap (padicCompletedUnramifiedWittRing p)
        (padicCompletedUnramifiedField p)
        (WittVector.frobenius x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

@[simp]
theorem padicCompletedUnramifiedFrobenius_valuation
    (p : ℕ) [Fact p.Prime]
    (x : padicCompletedUnramifiedField p) :
    padicCompletedUnramifiedValuation p
        (padicCompletedUnramifiedFrobenius p x) =
      padicCompletedUnramifiedValuation p x := by
  let W := padicCompletedUnramifiedWittRing p
  let E := padicCompletedUnramifiedField p
  let v := IsDiscreteValuationRing.maximalIdeal W
  rcases IsFractionRing.div_surjective (A := W) x with
    ⟨a, b, _hb, rfl⟩
  change
    v.valuation E
        (padicCompletedUnramifiedFrobenius p
          (algebraMap W E a / algebraMap W E b)) =
      v.valuation E
        (algebraMap W E a / algebraMap W E b)
  rw [map_div₀ (padicCompletedUnramifiedFrobenius p),
    padicCompletedUnramifiedFrobenius_algebraMap_witt,
    padicCompletedUnramifiedFrobenius_algebraMap_witt]
  change
    v.valuation E
        (algebraMap W E (WittVector.frobenius a) /
          algebraMap W E (WittVector.frobenius b)) =
      v.valuation E (algebraMap W E a / algebraMap W E b)
  calc
    v.valuation E
        (algebraMap W E (WittVector.frobenius a) /
          algebraMap W E (WittVector.frobenius b)) =
        v.intValuation (WittVector.frobenius a) /
          v.intValuation (WittVector.frobenius b) := by
      rw [(v.valuation E).map_div,
        v.valuation_of_algebraMap (K := E),
        v.valuation_of_algebraMap (K := E)]
    _ = v.intValuation a / v.intValuation b := by
      rw [padicCompletedUnramifiedWittRing_intValuation_frobenius,
        padicCompletedUnramifiedWittRing_intValuation_frobenius]
    _ = v.valuation E
        (algebraMap W E a / algebraMap W E b) := by
      rw [(v.valuation E).map_div,
        v.valuation_of_algebraMap (K := E),
        v.valuation_of_algebraMap (K := E)]

theorem padicCompletedUnramifiedFrobenius_continuous
    (p : ℕ) [Fact p.Prime] :
    Continuous (padicCompletedUnramifiedFrobenius p) := by
  apply continuous_of_continuousAt_zero
    (padicCompletedUnramifiedFrobenius p).toAddMonoidHom
  simp_rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero
      (padicCompletedUnramifiedField p) ℤᵐ⁰).tendsto_iff
      (Valued.hasBasis_nhds_zero
        (padicCompletedUnramifiedField p) ℤᵐ⁰),
    true_and, forall_const]
  intro γ
  refine ⟨γ, fun x hx ↦ ?_⟩
  change
    (Valued.v :
      Valuation (padicCompletedUnramifiedField p) ℤᵐ⁰).restrict
        (padicCompletedUnramifiedFrobenius p x) < γ.1
  change
    (Valued.v :
      Valuation (padicCompletedUnramifiedField p) ℤᵐ⁰).restrict
        x < γ.1 at hx
  rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  change
    padicCompletedUnramifiedValuation p
        (padicCompletedUnramifiedFrobenius p x) <
      MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (.ofClass
          (padicCompletedUnramifiedValuation p))) γ.1
  change
    padicCompletedUnramifiedValuation p x <
      MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (.ofClass
          (padicCompletedUnramifiedValuation p))) γ.1 at hx
  rw [padicCompletedUnramifiedFrobenius_valuation]
  exact hx

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.MultiplicativeSeries
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

noncomputable def padicMultiplicativeLubinTateSeries
    (p : ℕ) [Fact p.Prime] :
    LubinTateSeries (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) where
  toPowerSeries :=
    PowerSeries.binomialSeries
        (padicLocalField p).valuationSubring (p : ℤ) -
      1
  constantCoeff_eq_zero := by
    simp
  coeff_one_eq_uniformizer := by
    have hcoeff : PowerSeries.coeff 1
        (PowerSeries.binomialSeries
            (padicLocalField p).valuationSubring (p : ℤ) - 1) =
        (p : (padicLocalField p).valuationSubring) := by
      simp only [PowerSeries.binomialSeries_nat, map_sub,
        PowerSeries.coeff_one]
      rw [PowerSeries.coeff_one_pow]
      simp
    exact hcoeff.trans (map_natCast (padicIntEquivValuationSubring p) p).symm
  map_residue_eq_frobenius := by
    let eO : ℤ_[p] ≃+*
        (padicDVRValuation p).valuationSubring :=
      padicIntEquivValuationSubring p
    let eRes :
        (padicLocalField p).residueField ≃+* ZMod p := by
      change
        IsLocalRing.ResidueField
            (padicDVRValuation p).valuationSubring ≃+*
          ZMod p
      exact
        (IsLocalRing.ResidueField.mapEquiv eO).symm.trans
          (padicIntResidueFieldEquivZMod p)
    let : CharP (padicLocalField p).residueField p :=
      charP_of_injective_ringHom
        (f := eRes.symm.toRingHom) eRes.symm.injective p
    let : CharP (PowerSeries (padicLocalField p).residueField) p :=
      CharP.of_ringHom_of_ne_zero
        PowerSeries.C p ((Fact.out : p.Prime).ne_zero)
    have hcard :
        Nat.card (padicLocalField p).residueField = p := by
      simpa [padicLocalField] using
        padicCompleteDVF_residueField_card p
    rw [hcard, PowerSeries.binomialSeries_nat (R := ℤ)]
    simp only [map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
    rw [add_pow_char]
    simp

namespace LubinTateSeries

@[simp]
theorem padicMultiplicativeLubinTateSeries_toPowerSeries
    (p : ℕ) [Fact p.Prime] :
    (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      PowerSeries.binomialSeries
          (padicLocalField p).valuationSubring (p : ℤ) -
        1 :=
  rfl

end LubinTateSeries

theorem padicMultiplicativeLubinTateSeries_isUniformizer
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.IsUniformizer
      ((padicIntEquivValuationSubring p (p : ℤ_[p]) :
          (padicLocalField p).valuationSubring) : ℚ_[p]) := by
  change
    (padicDVRValuation p).IsUniformizer
      ((padicIntEquivValuationSubring p (p : ℤ_[p]) :
          (padicDVRValuation p).valuationSubring) : ℚ_[p])
  simpa using padicDVRValuation_isUniformizer_p p

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.CompletedSeries
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

noncomputable def padicCompletedMultiplicativeSeries
    (p : ℕ) [Fact p.Prime] :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (padicMultiplicativeLubinTateSeries p).toPowerSeries

noncomputable def padicCompletedChangedStandardSeries
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (standardLubinTateSeries
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries

theorem padicCompletedMultiplicativeSeries_eq
    (p : ℕ) [Fact p.Prime] :
    padicCompletedMultiplicativeSeries p =
      (1 + PowerSeries.X) ^ p - 1 := by
  rw [padicCompletedMultiplicativeSeries,
    LubinTateSeries.padicMultiplicativeLubinTateSeries_toPowerSeries,
    PowerSeries.binomialSeries_nat]
  simp only [map_sub, map_pow, map_add, map_one, PowerSeries.map_X]

theorem padicCompletedChangedStandardSeries_eq
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedChangedStandardSeries p u =
      PowerSeries.C
          (((padicValuationUnitToCompletedUnramifiedWittUnit p u :
              (padicCompletedUnramifiedWittRing p)ˣ) : padicCompletedUnramifiedWittRing p) *
            (p : padicCompletedUnramifiedWittRing p)) *
          PowerSeries.X +
        PowerSeries.X ^ p := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [padicCompletedChangedStandardSeries,
    LubinTateSeries.standardLubinTateSeries_toPowerSeries]
  simp only [standardLubinTatePowerSeries,
    standardLubinTateChangedUniformizer,
    map_add, map_mul, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, hcard]
  have hcoeff :
      padicValuationSubringToCompletedUnramifiedWittRing p
          ((u : (padicLocalField p).valuationSubring) *
            (show (padicLocalField p).valuationSubring from
              padicIntEquivValuationSubring p (p : ℤ_[p]))) =
        padicValuationSubringToCompletedUnramifiedWittRing p u *
          (p : padicCompletedUnramifiedWittRing p) :=
    (map_mul (padicValuationSubringToCompletedUnramifiedWittRing p)
      (u : (padicLocalField p).valuationSubring)
      (show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p]))).trans
      (congrArg (fun z : padicCompletedUnramifiedWittRing p =>
        padicValuationSubringToCompletedUnramifiedWittRing p u * z)
        (padicValuationSubringToCompletedUnramifiedWittRing_uniformizer p))
  exact congrArg (fun z : PowerSeries (padicCompletedUnramifiedWittRing p) =>
      z * PowerSeries.X + PowerSeries.X ^ p)
    ((congrArg PowerSeries.C hcoeff).trans
      (map_mul PowerSeries.C
        (padicValuationSubringToCompletedUnramifiedWittRing p u)
        (p : padicCompletedUnramifiedWittRing p)))

theorem padicCompletedMultiplicativeSeries_constantCoeff
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff
        (padicCompletedMultiplicativeSeries p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    padicCompletedMultiplicativeSeries,
    PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact
    (congrArg (padicValuationSubringToCompletedUnramifiedWittRing p)
      (padicMultiplicativeLubinTateSeries p).constantCoeff_eq_zero).trans
      (map_zero (padicValuationSubringToCompletedUnramifiedWittRing p))

theorem padicCompletedMultiplicativeSeries_coeff_one
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.coeff 1
        (padicCompletedMultiplicativeSeries p) =
      (p : padicCompletedUnramifiedWittRing p) := by
  rw [padicCompletedMultiplicativeSeries,
    PowerSeries.coeff_map]
  exact
    (congrArg (padicValuationSubringToCompletedUnramifiedWittRing p)
      (padicMultiplicativeLubinTateSeries p).coeff_one_eq_uniformizer).trans
      (padicValuationSubringToCompletedUnramifiedWittRing_uniformizer p)

theorem padicCompletedChangedStandardSeries_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.constantCoeff
        (padicCompletedChangedStandardSeries p u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    padicCompletedChangedStandardSeries,
    PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LubinTateSeries.constantCoeff_eq_zero,
    map_zero]

theorem padicCompletedMultiplicativeSeries_hasSubst
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.HasSubst (padicCompletedMultiplicativeSeries p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicCompletedMultiplicativeSeries_constantCoeff p)

theorem padicCompletedChangedStandardSeries_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasSubst (padicCompletedChangedStandardSeries p u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicCompletedChangedStandardSeries_constantCoeff p u)

theorem padicCompletedMultiplicativeSeries_map_constantCoeff
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.map WittVector.constantCoeff
        (padicCompletedMultiplicativeSeries p) =
      (PowerSeries.X :
        PowerSeries (AlgebraicClosure (ZMod p))) ^ p := by
  let : CharP (PowerSeries (AlgebraicClosure (ZMod p))) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  rw [padicCompletedMultiplicativeSeries_eq]
  simp only [map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
  rw [add_pow_char]
  simp

theorem padicCompletedChangedStandardSeries_map_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.map WittVector.constantCoeff
        (padicCompletedChangedStandardSeries p u) =
      (PowerSeries.X :
        PowerSeries (AlgebraicClosure (ZMod p))) ^ p := by
  let : CharP (PowerSeries (AlgebraicClosure (ZMod p))) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  rw [padicCompletedChangedStandardSeries_eq]
  simp only [map_add, map_mul, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, map_natCast]
  rw [CharP.cast_eq_zero (PowerSeries (AlgebraicClosure (ZMod p))) p]
  simp

theorem padicChangedUniformizerFrobenius_constantCoeff_eq_zero
    (p : ℕ) [Fact p.Prime]
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0) :
    PowerSeries.constantCoeff
        (PowerSeries.map WittVector.frobenius H) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hH, map_zero]

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.DefectCorrection
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

noncomputable def padicChangedUniformizerDefect
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p)) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.subst
      (padicCompletedMultiplicativeSeries p)
      (PowerSeries.map WittVector.frobenius H) -
    PowerSeries.subst H
      (padicCompletedChangedStandardSeries p u)

theorem padicChangedUniformizerFrobenius_map_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (H : PowerSeries (padicCompletedUnramifiedWittRing p)) :
    PowerSeries.map WittVector.constantCoeff
        (PowerSeries.map WittVector.frobenius H) =
      PowerSeries.map
        (frobenius (AlgebraicClosure (ZMod p)) p)
        (PowerSeries.map WittVector.constantCoeff H) := by
  apply PowerSeries.ext
  intro n
  simp [PowerSeries.coeff_map, WittVector.constantCoeff_apply,
    WittVector.coeff_frobenius_charP, frobenius_def]

theorem padicChangedUniformizerDefect_map_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0) :
    PowerSeries.map WittVector.constantCoeff
        (padicChangedUniformizerDefect p u H) = 0 := by
  have hM :
      PowerSeries.HasSubst (padicCompletedMultiplicativeSeries p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (padicCompletedMultiplicativeSeries_constantCoeff p)
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hHbar :
      PowerSeries.HasSubst
        (PowerSeries.map WittVector.constantCoeff H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      change WittVector.constantCoeff
          (PowerSeries.constantCoeff H) = 0
      rw [hH, map_zero])
  rw [padicChangedUniformizerDefect, map_sub]
  change
    MvPowerSeries.map WittVector.constantCoeff
          (PowerSeries.subst (padicCompletedMultiplicativeSeries p)
            (PowerSeries.map WittVector.frobenius H)) -
        MvPowerSeries.map WittVector.constantCoeff
          (PowerSeries.subst H
            (padicCompletedChangedStandardSeries p u)) =
      0
  rw [PowerSeries.map_subst hM,
    PowerSeries.map_subst hHsubst]
  change
    PowerSeries.subst
          (PowerSeries.map WittVector.constantCoeff
            (padicCompletedMultiplicativeSeries p))
          (PowerSeries.map WittVector.constantCoeff
            (PowerSeries.map WittVector.frobenius H)) -
        PowerSeries.subst
          (PowerSeries.map WittVector.constantCoeff H)
          (PowerSeries.map WittVector.constantCoeff
            (padicCompletedChangedStandardSeries p u)) =
      0
  rw [padicCompletedMultiplicativeSeries_map_constantCoeff,
    padicCompletedChangedStandardSeries_map_constantCoeff,
    padicChangedUniformizerFrobenius_map_constantCoeff]
  rw [← PowerSeries.expand_apply, ← PowerSeries.map_expand]
  change
    MvPowerSeries.map
          (frobenius (AlgebraicClosure (ZMod p)) p)
          (MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero
            (PowerSeries.map WittVector.constantCoeff H)) -
        PowerSeries.subst
          (PowerSeries.map WittVector.constantCoeff H)
          (PowerSeries.X ^ p) =
      0
  rw [MvPowerSeries.map_frobenius_expand p
    (Fact.out : p.Prime).ne_zero]
  rw [PowerSeries.subst_pow hHbar,
    PowerSeries.subst_X hHbar]
  exact sub_self _

theorem padicChangedUniformizerDefect_coeff_mem_span_p
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) :
    PowerSeries.coeff m (padicChangedUniformizerDefect p u H) ∈
      Ideal.span ({(p : padicCompletedUnramifiedWittRing p)} : Set _) := by
  rw [← WittVector.ker_constantCoeff]
  change
    WittVector.constantCoeff
      (PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H)) = 0
  rw [← PowerSeries.coeff_map,
    padicChangedUniformizerDefect_map_constantCoeff p u H hH,
    map_zero]

theorem exists_padicChangedUniformizerNormalizedDefect
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) :
    ∃ b : padicCompletedUnramifiedWittRing p,
      (p : padicCompletedUnramifiedWittRing p) * b =
        PowerSeries.coeff m
          (padicChangedUniformizerDefect p u H) := by
  have hmem :=
    padicChangedUniformizerDefect_coeff_mem_span_p p u H hH m
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨b, hb⟩
  exact ⟨b, hb.symm⟩

noncomputable def padicChangedUniformizerNormalizedDefect
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) :
    padicCompletedUnramifiedWittRing p :=
  Classical.choose
    (exists_padicChangedUniformizerNormalizedDefect p u H hH m)

theorem padicChangedUniformizerNormalizedDefect_spec
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) :
    (p : padicCompletedUnramifiedWittRing p) *
        padicChangedUniformizerNormalizedDefect p u H hH m =
      PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H) :=
  Classical.choose_spec
    (exists_padicChangedUniformizerNormalizedDefect p u H hH m)

theorem padicCompletedMultiplicativeSeries_order
    (p : ℕ) [Fact p.Prime] :
    (padicCompletedMultiplicativeSeries p).order = 1 := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [padicCompletedMultiplicativeSeries_coeff_one]
    exact
      WittVector.p_nonzero p (AlgebraicClosure (ZMod p))
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      padicCompletedMultiplicativeSeries_constantCoeff p

theorem padicCompletedMultiplicativeSeries_coeff_pow_self
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    PowerSeries.coeff m
        ((padicCompletedMultiplicativeSeries p) ^ m) =
      (p : padicCompletedUnramifiedWittRing p) ^ m := by
  let M := padicCompletedMultiplicativeSeries p
  have hMorder : M.order = 1 :=
    padicCompletedMultiplicativeSeries_order p
  calc
    PowerSeries.coeff m (M ^ m) =
        PowerSeries.constantCoeff
          (PowerSeries.divXPowOrder (M ^ m)) := by
      rw [PowerSeries.constantCoeff_divXPowOrder,
        PowerSeries.order_pow, hMorder]
      simp
    _ =
        PowerSeries.constantCoeff
          ((PowerSeries.divXPowOrder M) ^ m) := by
      rw [PowerSeries.divXPowOrder_pow]
    _ =
        (PowerSeries.constantCoeff
          (PowerSeries.divXPowOrder M)) ^ m := by
      exact map_pow PowerSeries.constantCoeff _ _
    _ = (PowerSeries.coeff 1 M) ^ m := by
      rw [PowerSeries.constantCoeff_divXPowOrder, hMorder]
      rfl
    _ = (p : padicCompletedUnramifiedWittRing p) ^ m := by
      rw [padicCompletedMultiplicativeSeries_coeff_one]

theorem padicChangedUniformizer_coeff_pow_add_monomial
    (p : ℕ) [Fact p.Prime]
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m)
    (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.coeff m
        ((H + PowerSeries.monomial m c) ^ p) =
      PowerSeries.coeff m (H ^ p) := by
  let N := PowerSeries.monomial m c
  let A := H + N
  have hm0 : m ≠ 0 := by omega
  have hNconstant : PowerSeries.constantCoeff N = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hm0)]
  have hAconstant : PowerSeries.constantCoeff A = 0 := by
    simp [A, hH, hNconstant]
  let Q :=
    ∑ i ∈ Finset.range p, A ^ i * H ^ (p - 1 - i)
  have hQ :
      ((p - 1 : ℕ) : ℕ∞) ≤ Q.order := by
    classical
    have hterm : ∀ i ∈ Finset.range p,
        ((p - 1 : ℕ) : ℕ∞) ≤
          (A ^ i * H ^ (p - 1 - i)).order := by
      intro i hi
      have hi' : i < p := Finset.mem_range.mp hi
      calc
        ((p - 1 : ℕ) : ℕ∞) =
            (i : ℕ∞) + ((p - 1 - i : ℕ) : ℕ∞) := by
          norm_cast
          omega
        _ ≤ (A ^ i).order + (H ^ (p - 1 - i)).order := add_le_add
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero
              i hAconstant)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero
              (p - 1 - i) hH)
        _ ≤ (A ^ i * H ^ (p - 1 - i)).order :=
          PowerSeries.le_order_mul _ _
    have hsum (s : Finset ℕ)
        (hs : ∀ i ∈ s,
          ((p - 1 : ℕ) : ℕ∞) ≤
            (A ^ i * H ^ (p - 1 - i)).order) :
        ((p - 1 : ℕ) : ℕ∞) ≤
          (∑ i ∈ s, A ^ i * H ^ (p - 1 - i)).order := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi]
          exact
            (le_min
              (hs i (Finset.mem_insert_self i s))
              (ih fun j hj =>
                hs j (Finset.mem_insert_of_mem hj))).trans
            (PowerSeries.min_order_le_order_add _ _)
    simpa only [Q] using hsum (Finset.range p) hterm
  have hNorder : (m : ℕ∞) ≤ N.order := by
    apply PowerSeries.nat_le_order
    intro i hi
    rw [PowerSeries.coeff_monomial, ite_eq_right]
    exact Nat.ne_of_lt hi
  have hfactor :
      (A - H) * Q = A ^ p - H ^ p := by
    exact (Commute.all A H).mul_geom_sum₂ p
  have horder :
      ((m + (p - 1) : ℕ) : ℕ∞) ≤
        (A ^ p - H ^ p).order := by
    calc
      ((m + (p - 1) : ℕ) : ℕ∞) =
          (m : ℕ∞) + ((p - 1 : ℕ) : ℕ∞) := by
        norm_cast
      _ ≤ (A - H).order + Q.order := by
        apply add_le_add
        · simpa [A, N] using hNorder
        · exact hQ
      _ ≤ ((A - H) * Q).order :=
        PowerSeries.le_order_mul _ _
      _ = (A ^ p - H ^ p).order := by
        rw [hfactor]
  have hpTwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hltNat : m < m + (p - 1) := by omega
  have hlt :
      (m : ℕ∞) < (A ^ p - H ^ p).order := by
    have hcast :
        (m : ℕ∞) < ((m + (p - 1) : ℕ) : ℕ∞) := by
      exact_mod_cast hltNat
    exact hcast.trans_le horder
  have hcoeff :=
    PowerSeries.coeff_of_lt_order m hlt
  rw [map_sub, sub_eq_zero] at hcoeff
  exact hcoeff

theorem padicChangedUniformizer_subst_monomial
    (p : ℕ) [Fact p.Prime]
    (m : ℕ) (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.subst
        (padicCompletedMultiplicativeSeries p)
        (PowerSeries.monomial m c) =
      PowerSeries.C c *
        (padicCompletedMultiplicativeSeries p) ^ m := by
  have hM :
      PowerSeries.HasSubst (padicCompletedMultiplicativeSeries p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (padicCompletedMultiplicativeSeries_constantCoeff p)
  rw [PowerSeries.monomial_eq_C_mul_X_pow,
    PowerSeries.subst_mul hM,
    PowerSeries.subst_C,
    PowerSeries.subst_pow hM,
    PowerSeries.subst_X hM]
  rfl

theorem
    padicChangedUniformizerFrobenius_add_monomial
    (p : ℕ) [Fact p.Prime]
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (m : ℕ) (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.map WittVector.frobenius
        (H + PowerSeries.monomial m c) =
      PowerSeries.map WittVector.frobenius H +
        PowerSeries.monomial m (WittVector.frobenius c) := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i = m
  · subst i
    simp [PowerSeries.coeff_map]
  · simp [PowerSeries.coeff_map, PowerSeries.coeff_monomial, hi]

theorem padicChangedUniformizer_coeff_subst_frobenius_add_monomial
    (p : ℕ) [Fact p.Prime]
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (m : ℕ) (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.coeff m
        (PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius
            (H + PowerSeries.monomial m c))) =
      PowerSeries.coeff m
          (PowerSeries.subst
            (padicCompletedMultiplicativeSeries p)
            (PowerSeries.map WittVector.frobenius H)) +
        (p : padicCompletedUnramifiedWittRing p) ^ m *
          WittVector.frobenius c := by
  have hM :
      PowerSeries.HasSubst (padicCompletedMultiplicativeSeries p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (padicCompletedMultiplicativeSeries_constantCoeff p)
  rw [padicChangedUniformizerFrobenius_add_monomial,
    PowerSeries.subst_add hM, map_add,
    padicChangedUniformizer_subst_monomial,
    PowerSeries.coeff_C_mul,
    padicCompletedMultiplicativeSeries_coeff_pow_self]
  ring

theorem padicChangedUniformizer_coeff_subst_changed_add_monomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m)
    (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.coeff m
        (PowerSeries.subst
          (H + PowerSeries.monomial m c)
          (padicCompletedChangedStandardSeries p u)) =
      PowerSeries.coeff m
          (PowerSeries.subst H
            (padicCompletedChangedStandardSeries p u)) +
        ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
            padicCompletedUnramifiedWittRing p) *
          (p : padicCompletedUnramifiedWittRing p) * c := by
  let a : padicCompletedUnramifiedWittRing p :=
    (padicValuationUnitToCompletedUnramifiedWittUnit p u :
      padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p)
  let N := PowerSeries.monomial m c
  let A := H + N
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hm0 : m ≠ 0 := by omega
  have hNconstant : PowerSeries.constantCoeff N = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hm0)]
  have hAsubst : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      change PowerSeries.constantCoeff H +
          PowerSeries.constantCoeff N = 0
      rw [hH, hNconstant, zero_add])
  rw [padicCompletedChangedStandardSeries_eq,
    PowerSeries.subst_add hAsubst,
    PowerSeries.subst_mul hAsubst,
    PowerSeries.subst_C,
    PowerSeries.subst_X hAsubst,
    PowerSeries.subst_pow hAsubst,
    PowerSeries.subst_X hAsubst,
    PowerSeries.subst_add hHsubst,
    PowerSeries.subst_mul hHsubst,
    PowerSeries.subst_C,
    PowerSeries.subst_X hHsubst,
    PowerSeries.subst_pow hHsubst,
    PowerSeries.subst_X hHsubst]
  change
    PowerSeries.coeff m (PowerSeries.C a * A + A ^ p) =
      PowerSeries.coeff m (PowerSeries.C a * H + H ^ p) + a * c
  rw [map_add, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  change
    a * PowerSeries.coeff m A + PowerSeries.coeff m (A ^ p) =
      a * PowerSeries.coeff m H + PowerSeries.coeff m (H ^ p) +
        a * c
  rw [show PowerSeries.coeff m A =
      PowerSeries.coeff m H + c by
    simp [A, N],
    padicChangedUniformizer_coeff_pow_add_monomial p H hH m hm c]
  ring

theorem padicChangedUniformizerDefect_coeff_add_monomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m)
    (c : padicCompletedUnramifiedWittRing p) :
    PowerSeries.coeff m
        (padicChangedUniformizerDefect p u
          (H + PowerSeries.monomial m c)) =
      PowerSeries.coeff m
          (padicChangedUniformizerDefect p u H) +
        (p : padicCompletedUnramifiedWittRing p) ^ m *
          WittVector.frobenius c -
        ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
            padicCompletedUnramifiedWittRing p) *
          (p : padicCompletedUnramifiedWittRing p) * c := by
  rw [padicChangedUniformizerDefect, map_sub,
    padicChangedUniformizer_coeff_subst_frobenius_add_monomial,
    padicChangedUniformizer_coeff_subst_changed_add_monomial
      p u H hH m hm c]
  rw [padicChangedUniformizerDefect, map_sub]
  ring

noncomputable def padicChangedUniformizerCorrectionCoefficient
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m) :
    padicCompletedUnramifiedWittRing p :=
  Classical.choose
    (existsUnique_padicChangedUniformizerCoefficient p u m hm
      ((↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
          padicCompletedUnramifiedWittRing p) *
        padicChangedUniformizerNormalizedDefect p u H hH m))

theorem padicChangedUniformizerCorrectionCoefficient_spec
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m) :
    padicChangedUniformizerCorrectionCoefficient p u H hH m hm =
      (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
          padicCompletedUnramifiedWittRing p) *
        padicChangedUniformizerNormalizedDefect p u H hH m +
      (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
          padicCompletedUnramifiedWittRing p) *
        (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
        WittVector.frobenius
          (padicChangedUniformizerCorrectionCoefficient
            p u H hH m hm) :=
  (Classical.choose_spec
    (existsUnique_padicChangedUniformizerCoefficient p u m hm
      ((↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
          padicCompletedUnramifiedWittRing p) *
        padicChangedUniformizerNormalizedDefect p u H hH m))).1

theorem padicChangedUniformizerCorrectionCoefficient_kills_defect
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (H : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hH : PowerSeries.constantCoeff H = 0)
    (m : ℕ) (hm : 2 ≤ m) :
    PowerSeries.coeff m
        (padicChangedUniformizerDefect p u
          (H + PowerSeries.monomial m
            (padicChangedUniformizerCorrectionCoefficient
              p u H hH m hm))) = 0 := by
  let V : (padicCompletedUnramifiedWittRing p)ˣ :=
    padicValuationUnitToCompletedUnramifiedWittUnit p u
  let b :=
    padicChangedUniformizerNormalizedDefect p u H hH m
  let c :=
    padicChangedUniformizerCorrectionCoefficient p u H hH m hm
  rw [padicChangedUniformizerDefect_coeff_add_monomial
    p u H hH m hm c,
    ← padicChangedUniformizerNormalizedDefect_spec p u H hH m]
  have hc :=
    padicChangedUniformizerCorrectionCoefficient_spec
      p u H hH m hm
  change c =
      (↑(V⁻¹) : padicCompletedUnramifiedWittRing p) * b +
        (↑(V⁻¹) : padicCompletedUnramifiedWittRing p) *
          (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
          WittVector.frobenius c at hc
  have hc' :
      (V : padicCompletedUnramifiedWittRing p) * c =
        b + (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
          WittVector.frobenius c := by
    calc
      (V : padicCompletedUnramifiedWittRing p) * c =
          (V : padicCompletedUnramifiedWittRing p) *
            ((↑(V⁻¹) : padicCompletedUnramifiedWittRing p) * b +
                (↑(V⁻¹) : padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c) :=
        congrArg (fun z : padicCompletedUnramifiedWittRing p =>
          (V : padicCompletedUnramifiedWittRing p) * z) hc
      _ = b + (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
          WittVector.frobenius c := by
        simp [mul_add, mul_assoc]
  have hpow :
      (p : padicCompletedUnramifiedWittRing p) ^ m =
        (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
          (p : padicCompletedUnramifiedWittRing p) := by
    calc
      (p : padicCompletedUnramifiedWittRing p) ^ m =
          (p : padicCompletedUnramifiedWittRing p) ^ ((m - 1) + 1) := by
        congr 1
        omega
      _ = (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
          (p : padicCompletedUnramifiedWittRing p) := by
        rw [pow_succ]
  rw [show
      (V : padicCompletedUnramifiedWittRing p) *
          (p : padicCompletedUnramifiedWittRing p) * c =
        (p : padicCompletedUnramifiedWittRing p) *
          ((V : padicCompletedUnramifiedWittRing p) * c) by ring,
    hc', hpow]
  ring

theorem powerSeries_truncTotal_succ_eq_of_coeff_eq_le
    {R : Type*} [CommRing R]
    {H H' : PowerSeries R} (m : ℕ)
    (hcoeff : ∀ q : ℕ, q ≤ m →
      PowerSeries.coeff q H = PowerSeries.coeff q H') :
    H.truncTotal (m + 1) = H'.truncTotal (m + 1) := by
  ext d
  by_cases hd : d.degree < m + 1
  · rw [MvPowerSeries.coeff_truncTotal H hd,
      MvPowerSeries.coeff_truncTotal H' hd]
    have hdegree : d.degree = d () :=
      Finset.sum_eq_single () (by simp) (by simp)
    simpa only [PowerSeries.coeff_def (R := R) (s := d) rfl] using
      hcoeff (d ()) (by omega)
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero H (not_lt.mp hd),
      MvPowerSeries.coeff_truncTotal_eq_zero H' (not_lt.mp hd)]

theorem padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    {H H' : PowerSeries (padicCompletedUnramifiedWittRing p)}
    (hH : PowerSeries.constantCoeff H = 0)
    (hH' : PowerSeries.constantCoeff H' = 0)
    (m : ℕ)
    (hcoeff : ∀ q : ℕ, q ≤ m →
      PowerSeries.coeff q H = PowerSeries.coeff q H') :
    PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H) =
      PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H') := by
  let M := padicCompletedMultiplicativeSeries p
  let E := padicCompletedChangedStandardSeries p u
  let ΦH := PowerSeries.map WittVector.frobenius H
  let ΦH' := PowerSeries.map WittVector.frobenius H'
  let k := m + 1
  have htruncH : H.truncTotal k = H'.truncTotal k :=
    powerSeries_truncTotal_succ_eq_of_coeff_eq_le m hcoeff
  have hcoeffΦ : ∀ q : ℕ, q ≤ m →
      PowerSeries.coeff q ΦH = PowerSeries.coeff q ΦH' := by
    intro q hq
    simp [ΦH, ΦH', PowerSeries.coeff_map, hcoeff q hq]
  have htruncΦ : ΦH.truncTotal k = ΦH'.truncTotal k :=
    powerSeries_truncTotal_succ_eq_of_coeff_eq_le m hcoeffΦ
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hH'subst : PowerSeries.HasSubst H' :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH'
  have hMconstant : PowerSeries.constantCoeff M = 0 :=
    padicCompletedMultiplicativeSeries_constantCoeff p
  have hleft :
      (PowerSeries.subst H E).truncTotal k =
        (PowerSeries.subst H' E).truncTotal k := by
    change
      (MvPowerSeries.subst (fun _ : Unit ↦ H) E).truncTotal k =
        (MvPowerSeries.subst (fun _ : Unit ↦ H') E).truncTotal k
    calc
      (MvPowerSeries.subst (fun _ : Unit ↦ H) E).truncTotal k =
          (MvPowerSeries.subst
            (fun _ : Unit ↦ (H.truncTotal k).toMvPowerSeries)
            E).truncTotal k := by
        exact
          MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
            (f := E) (a := fun _ : Unit ↦ H)
            (x := fun _ : Unit ↦ k) hHsubst.const (fun _ ↦ le_rfl)
      _ = (MvPowerSeries.subst
            (fun _ : Unit ↦ (H'.truncTotal k).toMvPowerSeries)
            E).truncTotal k := by
        rw [htruncH]
      _ = (MvPowerSeries.subst (fun _ : Unit ↦ H') E).truncTotal k := by
        exact
          (MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
            (f := E) (a := fun _ : Unit ↦ H')
            (x := fun _ : Unit ↦ k) hH'subst.const
            (fun _ ↦ le_rfl)).symm
  have hright :
      (PowerSeries.subst M ΦH).truncTotal k =
        (PowerSeries.subst M ΦH').truncTotal k := by
    change
      (MvPowerSeries.subst (fun _ : Unit ↦ M) ΦH).truncTotal k =
        (MvPowerSeries.subst (fun _ : Unit ↦ M) ΦH').truncTotal k
    calc
      (MvPowerSeries.subst (fun _ : Unit ↦ M) ΦH).truncTotal k =
          (MvPowerSeries.subst (fun _ : Unit ↦ M)
            (ΦH.truncTotal k).toMvPowerSeries).truncTotal k := by
        exact
          MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
            (f := ΦH) (a := fun _ : Unit ↦ M)
            (fun _ ↦ hMconstant)
      _ = (MvPowerSeries.subst (fun _ : Unit ↦ M)
            (ΦH'.truncTotal k).toMvPowerSeries).truncTotal k := by
        rw [htruncΦ]
      _ = (MvPowerSeries.subst (fun _ : Unit ↦ M) ΦH').truncTotal k := by
        exact
          (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
            (f := ΦH') (a := fun _ : Unit ↦ M)
            (fun _ ↦ hMconstant)).symm
  have hdefect :
      (padicChangedUniformizerDefect p u H).truncTotal k =
        (padicChangedUniformizerDefect p u H').truncTotal k := by
    unfold padicChangedUniformizerDefect
    rw [map_sub, map_sub, hright, hleft]
  have hmDegree :
      (Finsupp.single () m).degree < k := by
    simp [k]
  calc
    PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H) =
        MvPowerSeries.coeff (Finsupp.single () m)
          ((padicChangedUniformizerDefect p u H).truncTotal k) :=
      (MvPowerSeries.coeff_truncTotal
        (padicChangedUniformizerDefect p u H) hmDegree).symm
    _ = MvPowerSeries.coeff (Finsupp.single () m)
          ((padicChangedUniformizerDefect p u H').truncTotal k) := by
      rw [hdefect]
    _ = PowerSeries.coeff m
        (padicChangedUniformizerDefect p u H') :=
      MvPowerSeries.coeff_truncTotal
        (padicChangedUniformizerDefect p u H') hmDegree

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.IntertwinerConstruction
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

structure PadicChangedUniformizerApproximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) where
  series : PowerSeries (padicCompletedUnramifiedWittRing p)
  constantCoeff_eq_zero :
    PowerSeries.constantCoeff series = 0
  coeff_one_eq :
    PowerSeries.coeff 1 series =
      (padicChangedUniformizerLinearCoefficient p u :
        padicCompletedUnramifiedWittRing p)

public noncomputable def padicChangedUniformizerApproximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    ℕ → PadicChangedUniformizerApproximation p u
  | 0 =>
      { series :=
          PowerSeries.monomial 1
            (padicChangedUniformizerLinearCoefficient p u :
              padicCompletedUnramifiedWittRing p)
        constantCoeff_eq_zero := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_monomial]
          simp
        coeff_one_eq := by simp }
  | n + 1 =>
      let A := padicChangedUniformizerApproximation p u n
      let m := n + 2
      let c :=
        padicChangedUniformizerCorrectionCoefficient
          p u A.series A.constantCoeff_eq_zero m (by omega)
      { series := A.series + PowerSeries.monomial m c
        constantCoeff_eq_zero := by
          rw [map_add, A.constantCoeff_eq_zero,
            ← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_monomial]
          simp [m]
        coeff_one_eq := by
          rw [map_add, A.coeff_one_eq,
            PowerSeries.coeff_monomial]
          simp [m] }

theorem padicChangedUniformizerApproximation_succ
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    (padicChangedUniformizerApproximation p u (n + 1)).series =
      (padicChangedUniformizerApproximation p u n).series +
        PowerSeries.monomial (n + 2)
          (padicChangedUniformizerCorrectionCoefficient p u
            (padicChangedUniformizerApproximation p u n).series
            (padicChangedUniformizerApproximation p u n).constantCoeff_eq_zero
            (n + 2) (by omega)) :=
  rfl

theorem
    padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n q : ℕ) (hq : q < n + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u (n + 1)).series =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u n).series := by
  rw [padicChangedUniformizerApproximation_succ, map_add,
    PowerSeries.coeff_monomial, ite_eq_right (Nat.ne_of_lt hq)]
  exact add_zero _

theorem padicChangedUniformizerApproximation_coeff_eq_of_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (q : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hq : q < a + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u b).series =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u a).series := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
      rw [padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
        p u b q (by omega)]
      exact ih

theorem
    padicChangedUniformizerApproximation_succ_defect_coeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerApproximation p u (n + 1)).series) =
      0 := by
  rw [padicChangedUniformizerApproximation_succ]
  exact
    padicChangedUniformizerCorrectionCoefficient_kills_defect
      p u
      (padicChangedUniformizerApproximation p u n).series
      (padicChangedUniformizerApproximation p u n).constantCoeff_eq_zero
      (n + 2) (by omega)

noncomputable def padicChangedUniformizerIntertwiner
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff m
      (padicChangedUniformizerApproximation p u m).series

@[simp]
theorem padicChangedUniformizerIntertwiner_coeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (m : ℕ) :
    PowerSeries.coeff m
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.coeff m
        (padicChangedUniformizerApproximation p u m).series := by
  simp [padicChangedUniformizerIntertwiner]

theorem padicChangedUniformizerIntertwiner_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.constantCoeff
        (padicChangedUniformizerIntertwiner p u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    padicChangedUniformizerIntertwiner_coeff]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (padicChangedUniformizerApproximation p u 0).constantCoeff_eq_zero

@[simp]
theorem padicChangedUniformizerIntertwiner_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 1
        (padicChangedUniformizerIntertwiner p u) =
      (padicChangedUniformizerLinearCoefficient p u :
        padicCompletedUnramifiedWittRing p) := by
  rw [padicChangedUniformizerIntertwiner_coeff]
  exact
    (padicChangedUniformizerApproximation p u 1).coeff_one_eq

theorem padicChangedUniformizerIntertwiner_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasSubst
      (padicChangedUniformizerIntertwiner p u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicChangedUniformizerIntertwiner_constantCoeff p u)

theorem padicChangedUniformizerIntertwiner_coeff_eq_approximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (q a : ℕ) (hq : q < a + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u a).series := by
  rw [padicChangedUniformizerIntertwiner_coeff]
  by_cases hqa : q ≤ a
  · exact
      (padicChangedUniformizerApproximation_coeff_eq_of_le
        p u q (a := q) (b := a) hqa (by omega)).symm
  · have haq : a + 1 = q := by omega
    subst q
    rw [padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
      p u a (a + 1) (by omega)]

theorem padicChangedUniformizerDefect_coeff_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 0
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let H := padicChangedUniformizerIntertwiner p u
  have hH := padicChangedUniformizerIntertwiner_constantCoeff p u
  have hM := padicCompletedMultiplicativeSeries_constantCoeff p
  have hE := padicCompletedChangedStandardSeries_constantCoeff p u
  have hΦ :
      PowerSeries.constantCoeff
          (PowerSeries.map WittVector.frobenius H) = 0 :=
    padicChangedUniformizerFrobenius_constantCoeff_eq_zero p H hH
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    padicChangedUniformizerDefect, map_sub]
  change
    MvPowerSeries.constantCoeff
        (PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H)) -
      MvPowerSeries.constantCoeff
        (PowerSeries.subst H
          (padicCompletedChangedStandardSeries p u)) = 0
  rw [PowerSeries.constantCoeff_subst_eq_zero hM
      (PowerSeries.map WittVector.frobenius H) hΦ,
    PowerSeries.constantCoeff_subst_eq_zero hH
      (padicCompletedChangedStandardSeries p u) hE,
    sub_zero]

theorem padicChangedUniformizerDefect_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 1
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let ε : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let V : (padicCompletedUnramifiedWittRing p)ˣ :=
    padicValuationUnitToCompletedUnramifiedWittUnit p u
  let H := padicChangedUniformizerIntertwiner p u
  have hH := padicChangedUniformizerIntertwiner_constantCoeff p u
  have hcoeff :=
    padicChangedUniformizerIntertwiner_coeff_one p u
  have hlinear :=
    padicChangedUniformizerLinearCoefficient_frobenius p u
  have hcongr :
      PowerSeries.coeff 1
          (padicChangedUniformizerDefect p u H) =
        PowerSeries.coeff 1
          (padicChangedUniformizerDefect p u
            (PowerSeries.monomial 1 ε)) := by
    apply padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
      p u hH
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_monomial]
      simp
    · intro q hq
      interval_cases q
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hH,
          PowerSeries.coeff_monomial]
        simp
      · simpa [H, ε] using hcoeff
  let P : PowerSeries (padicCompletedUnramifiedWittRing p) :=
    PowerSeries.monomial 1 ε
  have hPconstant : PowerSeries.constantCoeff P = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_monomial]
    simp
  have hPsubst : PowerSeries.HasSubst P :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hPconstant
  have hΦP :
      PowerSeries.map WittVector.frobenius P =
        PowerSeries.monomial 1 (WittVector.frobenius ε) := by
    apply PowerSeries.ext
    intro q
    rw [PowerSeries.coeff_map]
    change
      WittVector.frobenius
          (PowerSeries.coeff q (PowerSeries.monomial 1 ε)) =
        PowerSeries.coeff q
          (PowerSeries.monomial 1 (WittVector.frobenius ε))
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
    by_cases hq : q = 1
    · simp [hq]
    · simp [hq]
  have hright :
      PowerSeries.coeff 1
          (PowerSeries.subst (padicCompletedMultiplicativeSeries p)
            (PowerSeries.map WittVector.frobenius P)) =
        WittVector.frobenius ε * (p : padicCompletedUnramifiedWittRing p) := by
    rw [hΦP, padicChangedUniformizer_subst_monomial,
      PowerSeries.coeff_C_mul,
      padicCompletedMultiplicativeSeries_coeff_pow_self]
    simp
  have hleft :
      PowerSeries.coeff 1
          (PowerSeries.subst P
            (padicCompletedChangedStandardSeries p u)) =
        ((V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p)) * ε := by
    rw [padicCompletedChangedStandardSeries_eq,
      PowerSeries.subst_add hPsubst,
      PowerSeries.subst_mul hPsubst,
      PowerSeries.subst_C,
      PowerSeries.subst_X hPsubst,
      PowerSeries.subst_pow hPsubst,
      PowerSeries.subst_X hPsubst,
      map_add]
    change
      PowerSeries.coeff 1
          (PowerSeries.C
              ((V : padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p)) * P) +
        PowerSeries.coeff 1 (P ^ p) =
      (V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p) * ε
    rw [PowerSeries.coeff_C_mul]
    have hpOne : 1 ≠ p := (Fact.out : p.Prime).one_lt.ne
    have hpOneMul : 1 ≠ p * 1 := by
      simpa only [mul_one] using hpOne
    rw [show P = PowerSeries.monomial 1 ε from rfl,
      PowerSeries.coeff_monomial, ite_eq_left rfl,
      PowerSeries.monomial_pow, PowerSeries.coeff_monomial,
      ite_eq_right hpOneMul]
    ring
  rw [hcongr, padicChangedUniformizerDefect, map_sub,
    hright, hleft]
  change WittVector.frobenius ε * (p : padicCompletedUnramifiedWittRing p) -
      ((V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p)) * ε = 0
  change WittVector.frobenius ε = ε * (V : padicCompletedUnramifiedWittRing p) at hlinear
  rw [hlinear]
  ring

theorem padicChangedUniformizerDefect_coeff_succ_succ
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let H := padicChangedUniformizerIntertwiner p u
  let A := padicChangedUniformizerApproximation p u (n + 1)
  calc
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u H) =
        PowerSeries.coeff (n + 2)
          (padicChangedUniformizerDefect p u A.series) := by
      apply padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
        p u
        (padicChangedUniformizerIntertwiner_constantCoeff p u)
        A.constantCoeff_eq_zero
      intro q hq
      exact
        padicChangedUniformizerIntertwiner_coeff_eq_approximation
          p u q (n + 1) (by omega)
    _ = 0 :=
      padicChangedUniformizerApproximation_succ_defect_coeff p u n

theorem padicChangedUniformizerIntertwiner_functionalEquation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (standardLubinTateSeries
            (standardLubinTateChangedUniformizer_isUniformizer
              (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries) =
      PowerSeries.subst
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (padicMultiplicativeLubinTateSeries p).toPowerSeries)
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u)) := by
  change
    PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (padicCompletedChangedStandardSeries p u) =
      PowerSeries.subst
        (padicCompletedMultiplicativeSeries p)
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u))
  rw [← sub_eq_zero]
  apply PowerSeries.ext
  intro m
  rw [map_sub, map_zero]
  have hrewrite :
      PowerSeries.coeff m
            (PowerSeries.subst
              (padicChangedUniformizerIntertwiner p u)
              (padicCompletedChangedStandardSeries p u)) -
          PowerSeries.coeff m
            (PowerSeries.subst
              (padicCompletedMultiplicativeSeries p)
              (PowerSeries.map WittVector.frobenius
                (padicChangedUniformizerIntertwiner p u))) =
        -PowerSeries.coeff m
          (padicChangedUniformizerDefect p u
            (padicChangedUniformizerIntertwiner p u)) := by
    unfold padicChangedUniformizerDefect
    rw [map_sub]
    ring
  rw [hrewrite]
  cases m with
  | zero =>
      rw [padicChangedUniformizerDefect_coeff_zero, neg_zero]
  | succ m =>
      cases m with
      | zero =>
          rw [padicChangedUniformizerDefect_coeff_one, neg_zero]
      | succ n =>
          rw [show n + 1 + 1 = n + 2 by omega,
            padicChangedUniformizerDefect_coeff_succ_succ, neg_zero]

theorem padicChangedUniformizerIntertwiner_unique
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    {H H' : PowerSeries (padicCompletedUnramifiedWittRing p)}
    (hHconstant : PowerSeries.constantCoeff H = 0)
    (hH'constant : PowerSeries.constantCoeff H' = 0)
    (hlinear :
      PowerSeries.coeff 1 H = PowerSeries.coeff 1 H')
    (hH :
      PowerSeries.subst H
          (padicCompletedChangedStandardSeries p u) =
        PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H))
    (hH' :
      PowerSeries.subst H'
          (padicCompletedChangedStandardSeries p u) =
        PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H')) :
    H = H' := by
  have hHdefect :
      padicChangedUniformizerDefect p u H = 0 := by
    rw [padicChangedUniformizerDefect, hH, sub_self]
  have hH'defect :
      padicChangedUniformizerDefect p u H' = 0 := by
    rw [padicChangedUniformizerDefect, hH', sub_self]
  apply PowerSeries.ext
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases hm0 : m = 0
      · subst m
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hHconstant, hH'constant]
      by_cases hm1 : m = 1
      · subst m
        exact hlinear
      have hm : 2 ≤ m := by omega
      let c : padicCompletedUnramifiedWittRing p :=
        PowerSeries.coeff m H - PowerSeries.coeff m H'
      let A : PowerSeries (padicCompletedUnramifiedWittRing p) :=
        H' + PowerSeries.monomial m c
      have hAconstant : PowerSeries.constantCoeff A = 0 := by
        change PowerSeries.constantCoeff H' +
            PowerSeries.constantCoeff (PowerSeries.monomial m c) = 0
        rw [hH'constant,
          ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hm0),
          zero_add]
      have hcoeff :
          ∀ q : ℕ, q ≤ m →
            PowerSeries.coeff q H = PowerSeries.coeff q A := by
        intro q hqm
        by_cases hq : q = m
        · subst q
          change PowerSeries.coeff m H =
            PowerSeries.coeff m H' +
              PowerSeries.coeff m (PowerSeries.monomial m c)
          rw [PowerSeries.coeff_monomial, ite_eq_left rfl]
          dsimp only [c]
          ring
        · have hqLt : q < m := lt_of_le_of_ne hqm hq
          change PowerSeries.coeff q H =
            PowerSeries.coeff q H' +
              PowerSeries.coeff q (PowerSeries.monomial m c)
          rw [PowerSeries.coeff_monomial, ite_eq_right hq]
          simp only [add_zero]
          exact ih q hqLt
      have hdefectA :
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
            0 := by
        calc
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
              PowerSeries.coeff m
                (padicChangedUniformizerDefect p u H) := by
            symm
            exact
              padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
                p u hHconstant hAconstant m hcoeff
          _ = 0 := by rw [hHdefect, map_zero]
      have hcHomogeneous :
          (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c -
              ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c =
            0 := by
        have hformula :=
          padicChangedUniformizerDefect_coeff_add_monomial
            p u H' hH'constant m hm c
        change
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
            PowerSeries.coeff m
                (padicChangedUniformizerDefect p u H') +
              (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c -
              ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c at hformula
        rw [hdefectA, hH'defect, map_zero,
          zero_add] at hformula
        exact hformula.symm
      let V : (padicCompletedUnramifiedWittRing p)ˣ :=
        padicValuationUnitToCompletedUnramifiedWittUnit p u
      have hpne : (p : padicCompletedUnramifiedWittRing p) ≠ 0 :=
        WittVector.p_nonzero p (AlgebraicClosure (ZMod p))
      have hpow :
          (p : padicCompletedUnramifiedWittRing p) ^ m =
            (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              (p : padicCompletedUnramifiedWittRing p) := by
        calc
          (p : padicCompletedUnramifiedWittRing p) ^ m =
              (p : padicCompletedUnramifiedWittRing p) ^ ((m - 1) + 1) := by
            congr 1
            omega
          _ = (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              (p : padicCompletedUnramifiedWittRing p) := by
            rw [pow_succ]
      have hpCancel :
          (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c =
            (V : padicCompletedUnramifiedWittRing p) * c := by
        apply mul_left_cancel₀ hpne
        have heq := sub_eq_zero.mp hcHomogeneous
        change
          (p : padicCompletedUnramifiedWittRing p) *
              ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c) =
            (p : padicCompletedUnramifiedWittRing p) *
              ((V : padicCompletedUnramifiedWittRing p) * c)
        calc
          (p : padicCompletedUnramifiedWittRing p) *
                ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                  WittVector.frobenius c) =
              (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c := by
            rw [hpow]
            ring
          _ =
              (V : padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c :=
            heq
          _ =
              (p : padicCompletedUnramifiedWittRing p) *
                ((V : padicCompletedUnramifiedWittRing p) * c) := by
            ring
      have hcFixed :
          c =
            ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                padicCompletedUnramifiedWittRing p) *
              (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              WittVector.frobenius c := by
        calc
          c =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                ((V : padicCompletedUnramifiedWittRing p) * c) := by
            simp
          _ =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                  WittVector.frobenius c) := by
            rw [← hpCancel]
          _ =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c := by
            ring
      have hunique :=
        existsUnique_padicChangedUniformizerCoefficient p u m hm 0
      have hcSolution :
          c =
            0 +
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c := by
        simpa only [zero_add] using hcFixed
      have hzeroSolution :
          (0 : padicCompletedUnramifiedWittRing p) =
            0 +
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius 0 := by
        simp
      have hcZero : c = 0 :=
        hunique.unique hcSolution hzeroSolution
      exact sub_eq_zero.mp (by simpa only [c] using hcZero)

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedLevel
section
noncomputable section

open Filter
open scoped Polynomial
open scoped PowerSeries
open scoped PowerSeries.WithPiTopology

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

noncomputable def padicCompletedPrimitivePolynomialInteger
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
  (standardLubinTatePrimitivePolynomial
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) n).map
    (padicCompletedUnramifiedIntegerMap p)

noncomputable def padicCompletedPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial (padicCompletedUnramifiedField p) :=
  (standardLubinTatePrimitivePolynomialOverField
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) n).map
    (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))

theorem padicCompletedPrimitivePolynomialInteger_map
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).map
        (algebraMap
          (padicCompletedUnramifiedCompleteDVF p).valuationSubring
          (padicCompletedUnramifiedField p)) =
      padicCompletedPrimitivePolynomial p n := by
  let O := (padicLocalField p).valuationSubring
  let A := (padicCompletedUnramifiedCompleteDVF p).valuationSubring
  let E := padicCompletedUnramifiedField p
  let Q :=
    standardLubinTatePrimitivePolynomial
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) n
  have hmaps :
      (algebraMap A E).comp
          (padicCompletedUnramifiedIntegerMap p) =
        (algebraMap ℚ_[p] E).comp (algebraMap O ℚ_[p]) := by
    ext z
    exact padicCompletedUnramifiedIntegerMap_coe p z
  change
    (Q.map (padicCompletedUnramifiedIntegerMap p)).map
        (algebraMap A E) =
      (Q.map (algebraMap O ℚ_[p])).map
        (algebraMap ℚ_[p] E)
  rw [Polynomial.map_map, Polynomial.map_map, hmaps]

theorem padicCompletedPrimitivePolynomialInteger_monic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).Monic :=
  (standardLubinTatePrimitivePolynomial_monic
    (padicLocalField p)
    (padicIntEquivValuationSubring p (p : ℤ_[p])) n).map _

theorem padicCompletedPrimitivePolynomial_monic
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomial p n).Monic :=
  (standardLubinTatePrimitivePolynomialOverField_monic
    (padicLocalField p)
    (padicIntEquivValuationSubring p (p : ℤ_[p])) n).map _

theorem padicCompletedPrimitivePolynomial_natDegree
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomial p n).natDegree =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  calc
    (padicCompletedPrimitivePolynomial p n).natDegree =
        (standardLubinTatePrimitivePolynomialOverField
          (padicLocalField p) π n).natDegree :=
      (standardLubinTatePrimitivePolynomialOverField_monic
        (padicLocalField p) π n).natDegree_map
          (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))
    _ = (Nat.card (padicLocalField p).residueField - 1) *
        Nat.card (padicLocalField p).residueField ^ n :=
      standardLubinTatePrimitivePolynomialOverField_natDegree
        (padicLocalField p) π n
    _ = (p - 1) * p ^ n := by rw [hcard]

theorem padicCompletedPrimitivePolynomial_separable
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomial p n).Separable :=
  (standardLubinTatePrimitivePolynomialOverField_separable
    (padicMultiplicativeLubinTateSeries_isUniformizer p) n).map

def padicCompletedLevelField
    (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  (padicCompletedPrimitivePolynomial p n).SplittingField

instance padicCompletedLevelField_field
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Field (padicCompletedLevelField p n) := by
  change Field (padicCompletedPrimitivePolynomial p n).SplittingField
  infer_instance

noncomputable instance padicCompletedLevelField_algebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) := by
  change Algebra (padicCompletedUnramifiedField p)
    (padicCompletedPrimitivePolynomial p n).SplittingField
  infer_instance

section

local instance padicCompletedLevelField_module
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    @Module (padicCompletedUnramifiedField p) (padicCompletedLevelField p n)
      (inferInstance : DivisionRing (padicCompletedUnramifiedField p)).toRing.toSemiring
      (inferInstance : AddCommGroup (padicCompletedLevelField p n)).toAddCommMonoid :=
  @Algebra.toModule (padicCompletedUnramifiedField p) (padicCompletedLevelField p n)
    _ _ (padicCompletedLevelField_algebra p n)

instance padicCompletedLevelField_finiteDimensional
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) := by
  change FiniteDimensional (padicCompletedUnramifiedField p)
    (padicCompletedPrimitivePolynomial p n).SplittingField
  infer_instance

end

noncomputable instance padicCompletedLevelField_isGalois
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsGalois (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) := by
  change IsGalois (padicCompletedUnramifiedField p)
    (padicCompletedPrimitivePolynomial p n).SplittingField
  exact
    IsGalois.of_separable_splitting_field
      (padicCompletedPrimitivePolynomial_separable p n)

theorem padicCompletedPrimitivePolynomial_splits
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).Splits :=
  Polynomial.SplittingField.splits
    (padicCompletedPrimitivePolynomial p n)

theorem padicCompletedPrimitivePolynomial_adjoin_rootSet
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ((padicCompletedPrimitivePolynomial p n).rootSet
          (padicCompletedLevelField p n) :
          Set (padicCompletedLevelField p n)) =
      ⊤ :=
  Polynomial.SplittingField.adjoin_rootSet
    (padicCompletedPrimitivePolynomial p n)

theorem padicCompletedPrimitivePolynomial_map_degree_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).degree ≠ 0 := by
  have hmonic :=
    (padicCompletedPrimitivePolynomial_monic p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
    (padicCompletedPrimitivePolynomial_monic p n).natDegree_map,
    padicCompletedPrimitivePolynomial_natDegree]
  exact_mod_cast
    (Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)).ne'

noncomputable def padicCompletedPrimitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedLevelField p n :=
  Polynomial.rootOfSplits
    (Polynomial.SplittingField.splits
      (padicCompletedPrimitivePolynomial p n))
    (padicCompletedPrimitivePolynomial_map_degree_ne_zero p n)

theorem padicCompletedPrimitiveRoot_isRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      (padicCompletedPrimitiveRoot p n) :=
  Polynomial.eval_rootOfSplits
    (Polynomial.SplittingField.splits
      (padicCompletedPrimitivePolynomial p n))
    (padicCompletedPrimitivePolynomial_map_degree_ne_zero p n)

theorem padicCompletedPrimitiveRoot_aeval_integerPolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        (padicCompletedPrimitivePolynomialInteger p n) = 0 := by
  calc
    Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        (padicCompletedPrimitivePolynomialInteger p n) =
      Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        ((padicCompletedPrimitivePolynomialInteger p n).map
          (algebraMap
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedUnramifiedField p))) := by
      symm
      exact
        Polynomial.aeval_map_algebraMap
          (padicCompletedUnramifiedField p)
          (padicCompletedPrimitiveRoot p n)
          (padicCompletedPrimitivePolynomialInteger p n)
    _ =
      Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        (padicCompletedPrimitivePolynomial p n) := by
      rw [padicCompletedPrimitivePolynomialInteger_map]
    _ = 0 := by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def] using
        padicCompletedPrimitiveRoot_isRoot p n

theorem padicCompletedPrimitiveRoot_isIntegral
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsIntegral
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring
      (padicCompletedPrimitiveRoot p n) :=
  ⟨padicCompletedPrimitivePolynomialInteger p n,
    padicCompletedPrimitivePolynomialInteger_monic p n,
    padicCompletedPrimitiveRoot_aeval_integerPolynomial p n⟩

theorem padicCompletedLevelCompleteDVFData_exists
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ target : CompleteDVF.{0, 0} (padicCompletedLevelField p n),
      ∃ hExt :
          (padicCompletedUnramifiedCompleteDVF p).valuation.HasExtension
            target.valuation,
        letI :
            (padicCompletedUnramifiedCompleteDVF p).valuation.HasExtension
              target.valuation := hExt
        IsIntegralClosure target.valuationSubring
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedLevelField p n) ∧
          degree (padicCompletedUnramifiedCompleteDVF p).toDVF target.toDVF =
            ramificationIndex
                (padicCompletedUnramifiedCompleteDVF p).toDVF target.toDVF *
              residueDegree
                (padicCompletedUnramifiedCompleteDVF p).toDVF target.toDVF := by
  exact
    exists_integralClosure_standard_fundamental_identity
      (K := padicCompletedUnramifiedField p)
      (L := padicCompletedLevelField p n)
      (padicCompletedUnramifiedCompleteDVF p)

noncomputable def padicCompletedLevelCompleteDVF
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteDVF.{0, 0} (padicCompletedLevelField p n) :=
  Classical.choose (padicCompletedLevelCompleteDVFData_exists p n)

theorem padicCompletedLevelCompleteDVF_hasExtension
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedUnramifiedCompleteDVF p).valuation.HasExtension
      (padicCompletedLevelCompleteDVF p n).valuation :=
  Classical.choose
    (Classical.choose_spec
      (padicCompletedLevelCompleteDVFData_exists p n))

noncomputable instance padicCompletedLevelCompleteDVF_hasExtensionInstance
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedUnramifiedCompleteDVF p).valuation.HasExtension
      (padicCompletedLevelCompleteDVF p n).valuation :=
  padicCompletedLevelCompleteDVF_hasExtension p n

theorem padicCompletedLevelCompleteDVF_isIntegralClosure
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsIntegralClosure
      (padicCompletedLevelCompleteDVF p n).valuationSubring
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring
      (padicCompletedLevelField p n) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (padicCompletedLevelCompleteDVFData_exists p n))).1

theorem padicCompletedPrimitiveRoot_mem_valuationSubring
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedPrimitiveRoot p n ∈
      (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  let : IsIntegralClosure
      (padicCompletedLevelCompleteDVF p n).valuationSubring
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring
      (padicCompletedLevelField p n) :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := (padicCompletedLevelCompleteDVF p n).valuationSubring)
        (R := (padicCompletedUnramifiedCompleteDVF p).valuationSubring)
        (B := padicCompletedLevelField p n)).1
        (padicCompletedPrimitiveRoot_isIntegral p n) with
    ⟨z, hz⟩
  change
    (padicCompletedLevelCompleteDVF p n).valuation
        (padicCompletedPrimitiveRoot p n) ≤ 1
  rw [← hz]
  exact z.property

noncomputable def padicCompletedPrimitiveRootInteger
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  ⟨padicCompletedPrimitiveRoot p n,
    padicCompletedPrimitiveRoot_mem_valuationSubring p n⟩

@[simp]
theorem padicCompletedPrimitiveRootInteger_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitiveRootInteger p n :
      padicCompletedLevelField p n) =
        padicCompletedPrimitiveRoot p n :=
  rfl

theorem padicCompletedPrimitiveRootInteger_aeval
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.aeval (padicCompletedPrimitiveRootInteger p n)
        (padicCompletedPrimitivePolynomialInteger p n) = 0 := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let i : target.valuationSubring →ₐ[base.valuationSubring]
      padicCompletedLevelField p n :=
    IsScalarTower.toAlgHom base.valuationSubring target.valuationSubring
      (padicCompletedLevelField p n)
  apply Subtype.ext
  change
    i (Polynomial.aeval (padicCompletedPrimitiveRootInteger p n)
      (padicCompletedPrimitivePolynomialInteger p n)) = i 0
  rw [← Polynomial.aeval_algHom_apply (f := i), map_zero]
  simpa [i] using
    padicCompletedPrimitiveRoot_aeval_integerPolynomial p n

theorem padicCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).IsWeaklyEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  rw [← padicCompletedUnramifiedIntegerMap_map_maximalIdeal p]
  exact
    (standardLubinTatePrimitivePolynomial_isEisensteinAt
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      n).isWeaklyEisensteinAt.map
        (padicCompletedUnramifiedIntegerMap p)

theorem padicCompletedPrimitiveRootInteger_mem_maximalIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedPrimitiveRootInteger p n ∈
      (padicCompletedLevelCompleteDVF p n).maximalIdeal := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let Q := padicCompletedPrimitivePolynomialInteger p n
  let lambda := padicCompletedPrimitiveRootInteger p n
  have hlambdaPow :
      lambda ^
          ((Q.map
            (algebraMap base.valuationSubring
              target.valuationSubring)).natDegree) ∈
        base.maximalIdeal.map
          (algebraMap base.valuationSubring target.valuationSubring) :=
    (padicCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
      p n).pow_natDegree_le_of_aeval_zero_of_monic_mem_map
        (by
          simpa [base, target, Q, lambda] using
            padicCompletedPrimitiveRootInteger_aeval p n)
        (by
          simpa [Q] using
            padicCompletedPrimitivePolynomialInteger_monic p n)
        _ le_rfl
  have hlambdaPow' :
      lambda ^
          ((Q.map
            (algebraMap base.valuationSubring
              target.valuationSubring)).natDegree) ∈
        target.maximalIdeal :=
    (maximalIdeal_map_integerMap_le base.toDVF target.toDVF) hlambdaPow
  exact
    (IsLocalRing.maximalIdeal.isMaximal
      target.valuationSubring).isPrime.mem_of_pow_mem _ hlambdaPow'

noncomputable local instance (priority := 50)
    padicCompletedLevelWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

noncomputable local instance
    padicCompletedLevelTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

noncomputable local instance
    padicCompletedLevelTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    padicCompletedLevelTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

theorem padicCompletedPrimitiveRootInteger_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.HasEval (padicCompletedPrimitiveRootInteger p n) := by
  apply WithIdeal.isTopologicallyNilpotent_of_mem
  exact padicCompletedPrimitiveRootInteger_mem_maximalIdeal p n

noncomputable def padicCompletedLevelWittCoefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedUnramifiedWittRing p →+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  (integerMap
      (padicCompletedUnramifiedCompleteDVF p).toDVF
      (padicCompletedLevelCompleteDVF p n).toDVF).comp
    (padicCompletedUnramifiedWittRingEquivValuationSubring p).toRingHom

@[simp]
theorem padicCompletedLevelWittCoefficientHom_apply
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : padicCompletedUnramifiedWittRing p) :
    ((padicCompletedLevelWittCoefficientHom p n a :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n)
          (algebraMap (padicCompletedUnramifiedWittRing p)
            (padicCompletedUnramifiedField p) a) := by
  rfl

theorem padicCompletedLevelWittCoefficientHom_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (padicCompletedLevelWittCoefficientHom p n) :=
  continuous_of_discreteTopology

noncomputable local instance
    padicCompletedLevelWittAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedWittRing p)
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  (padicCompletedLevelWittCoefficientHom p n).toAlgebra

noncomputable def padicCompletedLevelPowerSeriesEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    (padicCompletedUnramifiedWittRing p)⟦X⟧ →+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  PowerSeries.eval₂Hom
    (padicCompletedLevelWittCoefficientHom_continuous p n) hx

@[simp]
theorem padicCompletedLevelPowerSeriesEval_X
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedLevelPowerSeriesEval p n x hx PowerSeries.X = x := by
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

@[simp]
theorem padicCompletedLevelPowerSeriesEval_C
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : padicCompletedUnramifiedWittRing p) :
    padicCompletedLevelPowerSeriesEval p n x hx (PowerSeries.C a) =
      padicCompletedLevelWittCoefficientHom p n a := by
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

@[simp]
theorem padicCompletedLevelPowerSeriesEval_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (P : Polynomial (padicCompletedUnramifiedWittRing p)) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (P : PowerSeries (padicCompletedUnramifiedWittRing p)) =
      Polynomial.eval₂
        (padicCompletedLevelWittCoefficientHom p n) x P := by
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_coe]

theorem padicCompletedLevelPowerSeriesEval_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    Continuous (padicCompletedLevelPowerSeriesEval p n x hx) := by
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.continuous_eval₂
    (padicCompletedLevelWittCoefficientHom_continuous p n) hx

theorem padicCompletedLevelPowerSeriesEval_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hf : PowerSeries.HasSubst f) :
    PowerSeries.HasEval
      (padicCompletedLevelPowerSeriesEval p n x hx f) :=
  hf.hasEval.map
    (padicCompletedLevelPowerSeriesEval_continuous p n x hx)

theorem padicCompletedLevelPowerSeriesEval_subst
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a f : PowerSeries (padicCompletedUnramifiedWittRing p))
    (ha : PowerSeries.HasSubst a)
    (haEval : PowerSeries.HasEval
      (padicCompletedLevelPowerSeriesEval p n x hx a)) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (PowerSeries.subst a f) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedLevelPowerSeriesEval p n x hx a)
        haEval f := by
  let W := padicCompletedUnramifiedWittRing p
  let S := (padicCompletedLevelCompleteDVF p n).valuationSubring
  simp only [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap W S) x
      (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap W S)
      (PowerSeries.eval₂ (algebraMap W S) x a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst,
    Function.const_apply] using
      (MvPowerSeries.eval₂_subst
        (R := W) (S := W) (T := S)
        (a := fun _ : Unit ↦ a) ha.const
        (PowerSeries.hasEval hx) f)

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.ScalarEndomorphisms
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

noncomputable def padicCompletedMultiplicativeScalarEndomorphism
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (recursiveIntertwiner
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a))

private theorem padicMultiplicativeScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (a b : (padicLocalField p).valuationSubring) :
    recursiveIntertwiner
        (padicMultiplicativeLubinTateSeries_isUniformizer p)
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p)
        (fun _ : Unit => a * b) =
      PowerSeries.subst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => b))
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let E := padicMultiplicativeLubinTateSeries p
  let A :=
    recursiveIntertwiner hπ E E (fun _ : Unit => a)
  let B :=
    recursiveIntertwiner hπ E E (fun _ : Unit => b)
  have hAlinear :=
    recursiveIntertwiner_hasLinearTerm hπ E E
      (fun _ : Unit => a)
  have hBlinear :=
    recursiveIntertwiner_hasLinearTerm hπ E E
      (fun _ : Unit => b)
  have hcomp :=
    hAlinear.subst
      (G := fun _ : Unit => B)
      (M := fun _ : Unit => fun _ : Unit => b)
      (fun _ => hBlinear)
  have hcomp' :
      HasLinearTerm (PowerSeries.subst B A)
        (fun _ : Unit => a * b) := by
    simpa only [A, B, PowerSeries.subst_def, Finset.univ_unique,
      Finset.sum_singleton] using hcomp
  have hIntertwines :=
    (recursiveIntertwiner_intertwines hπ E E
      (fun _ : Unit => a)).powerSeries_subst
        hAlinear.hasSubst
        (recursiveIntertwiner_intertwines hπ E E
          (fun _ : Unit => b))
        hBlinear.hasSubst
  exact
    eq_of_hasLinearTerm_of_intertwines hπ E E
      (fun _ : Unit => a * b)
      (recursiveIntertwiner_hasLinearTerm hπ E E
        (fun _ : Unit => a * b))
      (recursiveIntertwiner_intertwines hπ E E
        (fun _ : Unit => a * b))
      hcomp' hIntertwines

noncomputable def padicCompletedChangedStandardScalarEndomorphism
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (standardLubinTateEndomorphism
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      a)

theorem powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    {R : Type*} [CommRing R]
    (H : PowerSeries R) (a : R)
    (hconstant : PowerSeries.constantCoeff H = 0)
    (hone : PowerSeries.coeff 1 H = a) :
    SameUniformizer.HasLinearTerm H (fun _ : Unit => a) := by
  rw [SameUniformizer.HasLinearTerm]
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hdegree : d.degree = d () :=
    by simp [Finsupp.degree_eq_sum]
  have hd' : d () < 2 := by
    simpa only [hdegree] using hd
  by_cases hd0 : d () = 0
  · have hdeq : d = 0 := by
      apply Finsupp.ext
      intro i
      cases i
      simp [hd0]
    subst d
    simp only [map_sub,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.constantCoeff_eq, hconstant,
      SameUniformizer.constantCoeff_linearForm,
      sub_self]
  · have hd1 : d () = 1 := by omega
    have hdeq : d = Finsupp.single () 1 := by
      apply Finsupp.ext
      intro i
      cases i
      simp [hd1]
    subst d
    change
      PowerSeries.coeff 1 H -
          MvPowerSeries.coeff (Finsupp.single () 1)
            (SameUniformizer.linearForm (fun _ : Unit => a)) =
        0
    rw [hone]
    classical
    simp [SameUniformizer.linearForm]

theorem
    padicCompletedMultiplicativeScalarEndomorphism_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.constantCoeff
        (padicCompletedMultiplicativeScalarEndomorphism p a) = 0 := by
  have hconstant :=
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (recursiveIntertwiner
            (padicMultiplicativeLubinTateSeries_isUniformizer p)
            (padicMultiplicativeLubinTateSeries p)
            (padicMultiplicativeLubinTateSeries p)
            (fun _ : Unit => a))) = 0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

@[simp]
theorem padicCompletedMultiplicativeScalarEndomorphism_coeff_one
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.coeff 1
        (padicCompletedMultiplicativeScalarEndomorphism p a) =
      padicValuationSubringToCompletedUnramifiedWittRing p a := by
  rw [padicCompletedMultiplicativeScalarEndomorphism,
    PowerSeries.coeff_map]
  congr 1
  exact
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).coeff_single ()

theorem
    padicCompletedChangedStandardScalarEndomorphism_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.constantCoeff
        (padicCompletedChangedStandardScalarEndomorphism p u a) = 0 := by
  have hconstant :=
    (standardLubinTateEndomorphism_hasLinearTerm
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      a).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (standardLubinTateEndomorphism
            (standardLubinTateChangedUniformizer_isUniformizer
              (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
            a)) = 0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

@[simp]
theorem
    padicCompletedChangedStandardScalarEndomorphism_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.coeff 1
        (padicCompletedChangedStandardScalarEndomorphism p u a) =
      padicValuationSubringToCompletedUnramifiedWittRing p a := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    PowerSeries.coeff_map,
    standardLubinTateEndomorphism_coeff_one]

private theorem padicMultiplicativeScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a))
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      PowerSeries.subst
        (padicMultiplicativeLubinTateSeries p).toPowerSeries
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  have h :=
    recursiveIntertwiner_intertwines
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)
  calc
    _ =
        MvPowerSeries.subst
          (fun i : Unit =>
            inVariable (padicMultiplicativeLubinTateSeries p) i)
          (recursiveIntertwiner
            (padicMultiplicativeLubinTateSeries_isUniformizer p)
            (padicMultiplicativeLubinTateSeries p)
            (padicMultiplicativeLubinTateSeries p)
            (fun _ : Unit => a)) :=
      h
    _ = _ := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact
        PowerSeries.X_subst
          (padicMultiplicativeLubinTateSeries p).toPowerSeries

private theorem padicChangedStandardScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (standardLubinTateEndomorphism
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
          a)
        (standardLubinTateSeries
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries =
      PowerSeries.subst
        (standardLubinTateSeries
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries
        (standardLubinTateEndomorphism
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
          a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have h :=
    standardLubinTateEndomorphism_intertwines hπ a
  calc
    _ =
        MvPowerSeries.subst
          (fun i : Unit => inVariable (standardLubinTateSeries hπ) i)
          (standardLubinTateEndomorphism hπ a) :=
      h
    _ = _ := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact PowerSeries.X_subst (standardLubinTateSeries hπ).toPowerSeries

theorem padicCompletedMultiplicativeScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (padicCompletedMultiplicativeSeries p) =
      PowerSeries.subst
        (padicCompletedMultiplicativeSeries p)
        (padicCompletedMultiplicativeScalarEndomorphism p a) := by
  have hscalar :
      PowerSeries.HasSubst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) :=
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).hasSubst
  have hseries :
      PowerSeries.HasSubst
        (padicMultiplicativeLubinTateSeries p).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (padicMultiplicativeLubinTateSeries p).constantCoeff_eq_zero
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicMultiplicativeScalarEndomorphism_commutes p a)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst hscalar,
    PowerSeries.map_subst hseries] at h
  change
    PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedMultiplicativeScalarEndomorphism,
    padicCompletedMultiplicativeSeries] using h

theorem padicCompletedChangedStandardScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedChangedStandardScalarEndomorphism p u a)
        (padicCompletedChangedStandardSeries p u) =
      PowerSeries.subst
        (padicCompletedChangedStandardSeries p u)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have hscalar :
      PowerSeries.HasSubst
        (standardLubinTateEndomorphism hπ a) :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).hasSubst
  have hseries :
      PowerSeries.HasSubst
        (standardLubinTateSeries hπ).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (standardLubinTateSeries hπ).constantCoeff_eq_zero
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicChangedStandardScalarEndomorphism_commutes p u a)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst hscalar,
    PowerSeries.map_subst hseries] at h
  change
    PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedChangedStandardScalarEndomorphism,
    padicCompletedChangedStandardSeries] using h

theorem padicCompletedMultiplicativeScalarEndomorphism_frobenius
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedMultiplicativeScalarEndomorphism p a) =
      padicCompletedMultiplicativeScalarEndomorphism p a := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedMultiplicativeScalarEndomorphism,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

theorem padicCompletedChangedStandardScalarEndomorphism_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedChangedStandardScalarEndomorphism p u a) =
      padicCompletedChangedStandardScalarEndomorphism p u a := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedChangedStandardScalarEndomorphism,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

theorem padicCompletedMultiplicativeSeries_frobenius
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.map WittVector.frobenius
        (padicCompletedMultiplicativeSeries p) =
      padicCompletedMultiplicativeSeries p := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedMultiplicativeSeries]

theorem padicCompletedChangedStandardSeries_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedChangedStandardSeries p u) =
      padicCompletedChangedStandardSeries p u := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedChangedStandardSeries,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

theorem
    padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    HasLinearTerm
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (fun _ : Unit =>
          padicValuationSubringToCompletedUnramifiedWittRing p a) :=
  powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    (padicCompletedMultiplicativeScalarEndomorphism p a)
    (padicValuationSubringToCompletedUnramifiedWittRing p a)
    (padicCompletedMultiplicativeScalarEndomorphism_constantCoeff p a)
    (padicCompletedMultiplicativeScalarEndomorphism_coeff_one p a)

theorem padicCompletedMultiplicativeScalarEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasSubst
      (padicCompletedMultiplicativeScalarEndomorphism p a) :=
  (padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p a).hasSubst

theorem padicCompletedMultiplicativeScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedMultiplicativeScalarEndomorphism p (a * b) =
      PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p b)
        (padicCompletedMultiplicativeScalarEndomorphism p a) := by
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicMultiplicativeScalarEndomorphism_mul p a b)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => b)).hasSubst] at h
  change
    PowerSeries.map _ _ =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedMultiplicativeScalarEndomorphism] using h

theorem
    padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    HasLinearTerm
        (padicCompletedChangedStandardScalarEndomorphism p u a)
        (fun _ : Unit =>
          padicValuationSubringToCompletedUnramifiedWittRing p a) :=
  powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    (padicCompletedChangedStandardScalarEndomorphism p u a)
    (padicValuationSubringToCompletedUnramifiedWittRing p a)
    (padicCompletedChangedStandardScalarEndomorphism_constantCoeff p u a)
    (padicCompletedChangedStandardScalarEndomorphism_coeff_one p u a)

theorem padicCompletedChangedStandardScalarEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasSubst
      (padicCompletedChangedStandardScalarEndomorphism p u a) :=
  (padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm
    p u a).hasSubst

theorem padicCompletedChangedStandardScalarEndomorphism_uniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedChangedStandardScalarEndomorphism p u
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) =
      padicCompletedChangedStandardSeries p u := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    padicCompletedChangedStandardSeries,
    SameUniformizer.standardLubinTateEndomorphism_uniformizer]

theorem padicCompletedChangedStandardScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedChangedStandardScalarEndomorphism p u (a * b) =
      PowerSeries.subst
        (padicCompletedChangedStandardScalarEndomorphism p u b)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (standardLubinTateEndomorphism_mul hπ a b)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst
    (standardLubinTateEndomorphism_hasLinearTerm hπ b).hasSubst] at h
  change
    PowerSeries.map _ _ =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedChangedStandardScalarEndomorphism] using h

@[simp]
theorem padicCompletedChangedStandardScalarEndomorphism_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedChangedStandardScalarEndomorphism p u 1 =
      PowerSeries.X := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    standardLubinTateEndomorphism_one, PowerSeries.map_X]

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveIrreducible
section
noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

theorem padicCompletedUnramifiedIntegerMap_isUniformizer
    (p : ℕ) [Fact p.Prime] :
    let π :=
      padicIntEquivValuationSubring p (p : ℤ_[p])
    (padicCompletedUnramifiedCompleteDVF p).valuation.IsUniformizer
      ((padicCompletedUnramifiedIntegerMap p π :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
          padicCompletedUnramifiedField p) := by
  let F := padicLocalField p
  let base := F.toCompleteDVF
  let target := padicCompletedUnramifiedCompleteDVF p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  have hπ : base.valuation.IsUniformizer (π : ℚ_[p]) := by
    simpa only [F, base, π] using
      padicMultiplicativeLubinTateSeries_isUniformizer p
  obtain ⟨ϖ, hϖ⟩ := target.exists_uniformizer
  apply hϖ.of_associated
  rw [← Ideal.span_singleton_eq_span_singleton]
  calc
    Ideal.span ({ϖ} : Set target.valuationSubring) =
        target.maximalIdeal :=
      (target.maximalIdeal_eq_span_uniformizer hϖ).symm
    _ =
        Ideal.map (padicCompletedUnramifiedIntegerMap p)
          base.maximalIdeal := by
      simpa only [F, base, target] using
        (padicCompletedUnramifiedIntegerMap_map_maximalIdeal p).symm
    _ =
        Ideal.map (padicCompletedUnramifiedIntegerMap p)
          (Ideal.span
            ({π} : Set (padicLocalField p).valuationSubring)) := by
      exact congrArg (Ideal.map (padicCompletedUnramifiedIntegerMap p))
        (base.maximalIdeal_eq_span_uniformizer hπ)
    _ = Ideal.span ({πE} : Set target.valuationSubring) := by
      rw [Ideal.map_span, Set.image_singleton]

theorem padicCompletedPrimitivePolynomialInteger_natDegree
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).natDegree =
      (p - 1) * p ^ n := by
  exact ((padicCompletedPrimitivePolynomialInteger_monic p n).natDegree_map
    (algebraMap
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring
      (padicCompletedUnramifiedField p))).symm.trans
    ((congrArg Polynomial.natDegree
      (padicCompletedPrimitivePolynomialInteger_map p n)).trans
      (padicCompletedPrimitivePolynomial_natDegree p n))

theorem padicCompletedPrimitivePolynomialInteger_isEisensteinAt
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).IsEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  have hmonic :
      (padicCompletedPrimitivePolynomialInteger p n).Monic :=
    padicCompletedPrimitivePolynomialInteger_monic p n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
    ?_ ?_
  · intro i hi
    exact
      (padicCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
        p n).mem hi
  · have hπE :
        target.valuation.IsUniformizer
          (πE : padicCompletedUnramifiedField p) := by
      simpa only [target, π, πE] using
        padicCompletedUnramifiedIntegerMap_isUniformizer p
    have hnotMem :
        πE ∉ target.maximalIdeal ^ 2 :=
      target.uniformizer_not_mem_maximalIdeal_sq hπE
    change ((standardLubinTatePrimitivePolynomial (padicLocalField p) π n).map
      (padicCompletedUnramifiedIntegerMap p)).coeff 0 ∉ target.maximalIdeal ^ 2
    rw [Polynomial.coeff_map, standardLubinTatePrimitivePolynomial_coeff_zero]
    exact hnotMem

theorem padicCompletedPrimitivePolynomialInteger_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitivePolynomialInteger p n) := by
  apply
    (padicCompletedPrimitivePolynomialInteger_isEisensteinAt p n).irreducible
      (IsLocalRing.maximalIdeal.isMaximal
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring).isPrime
      (padicCompletedPrimitivePolynomialInteger_monic p n).isPrimitive
  rw [padicCompletedPrimitivePolynomialInteger_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (Nat.pow_pos (Fact.out : p.Prime).pos)

theorem padicCompletedPrimitivePolynomial_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitivePolynomial p n) := by
  have hmap :
      Irreducible
        ((padicCompletedPrimitivePolynomialInteger p n).map
          (algebraMap
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedUnramifiedField p))) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
      (padicCompletedPrimitivePolynomialInteger_monic p n)).mp
      (padicCompletedPrimitivePolynomialInteger_irreducible p n)
  rwa [padicCompletedPrimitivePolynomialInteger_map] at hmap

end LubinTate

end
end

