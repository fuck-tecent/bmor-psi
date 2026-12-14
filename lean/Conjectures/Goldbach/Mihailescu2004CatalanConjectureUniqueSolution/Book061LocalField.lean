import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book055LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book056LubinTate

-- ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicQp
section
noncomputable section

universe u v

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero

variable {K : Type u} [Field K]

abbrev mrangeValueGroup (F : LocalField.{u, v} K) : Type v :=
  MonoidHom.mrange
    F.toCompleteDVF.valuation.toMonoidWithZeroHom

abbrev ratSubfield (_F : LocalField.{u, v} K) [CharZero K] : Subfield K :=
  (algebraMap ℚ K).fieldRange

theorem ratSubfield_eq_bot (F : LocalField.{u, v} K) [CharZero K] :
    F.ratSubfield = (⊥ : Subfield K) := by
  simpa [ratSubfield] using (Subfield.bot_eq_of_charZero (K := K)).symm

theorem ratCast_mem_ratSubfield
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.ratSubfield := by
  simp [ratSubfield]

noncomputable def qpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] : Subfield K := by
  letI : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  exact F.ratSubfield.topologicalClosure

theorem qpadicClosureSubfield_coe
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    (F.qpadicClosureSubfield : Set K) =
      closure (F.ratSubfield : Set K) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  rfl

theorem ratSubfield_le_qpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    F.ratSubfield ≤ F.qpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  simpa [qpadicClosureSubfield] using
    (Subfield.le_topologicalClosure F.ratSubfield)

theorem ratCast_mem_qpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.qpadicClosureSubfield :=
  F.ratSubfield_le_qpadicClosureSubfield (F.ratCast_mem_ratSubfield q)

theorem qpadicClosureSubfield_isClosed
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    IsClosed (F.qpadicClosureSubfield : Set K) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  simpa [qpadicClosureSubfield] using
    (Subfield.isClosed_topologicalClosure F.ratSubfield)

theorem ratSubfield_denseRange_in_qpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    DenseRange
      (Set.inclusion
        (show (F.ratSubfield : Set K) ⊆
          (F.qpadicClosureSubfield : Set K) from
          F.ratSubfield_le_qpadicClosureSubfield)) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  refine (denseRange_inclusion_iff
    (show (F.ratSubfield : Set K) ⊆
      (F.qpadicClosureSubfield : Set K) from
      F.ratSubfield_le_qpadicClosureSubfield)).2 ?_
  intro x hx
  exact hx

theorem qpadicClosureSubfield_le_of_ratSubfield_le
    (F : LocalField.{u, v} K) [CharZero K] {E : Subfield K}
    (hEclosed :
      letI : Valued K F.mrangeValueGroup :=
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
      IsClosed (E : Set K))
    (hRat : F.ratSubfield ≤ E) :
    F.qpadicClosureSubfield ≤ E := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  simpa [qpadicClosureSubfield] using
    (Subfield.topologicalClosure_minimal F.ratSubfield hRat hEclosed)

theorem qpadicClosureSubfield_completeSpace
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    CompleteSpace F.qpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have : CompleteSpace K :=
    F.mrangeRestrict_completeSpace
  exact
    (F.qpadicClosureSubfield_isClosed).completeSpace_coe

noncomputable def ratCastToQpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    ℚ →+* F.qpadicClosureSubfield :=
  (Rat.castHom K).codRestrict F.qpadicClosureSubfield
    (fun q => F.ratCast_mem_qpadicClosureSubfield q)

@[simp]
theorem ratCastToQpadicClosureSubfield_apply
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    ((F.ratCastToQpadicClosureSubfield q :
      F.qpadicClosureSubfield) : K) = q :=
  rfl

noncomputable def ratCastWithValToQpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    WithVal (Rat.padicValuation F.residueCharacteristic) →+*
      F.qpadicClosureSubfield :=
  (F.ratCastToQpadicClosureSubfield).comp
    (WithVal.equiv
      (Rat.padicValuation F.residueCharacteristic)).toRingHom

@[simp]
theorem ratCastWithValToQpadicClosureSubfield_apply
    (F : LocalField.{u, v} K) [CharZero K]
    (q : WithVal (Rat.padicValuation F.residueCharacteristic)) :
    ((F.ratCastWithValToQpadicClosureSubfield q :
      F.qpadicClosureSubfield) : K) =
      ((WithVal.equiv
        (Rat.padicValuation F.residueCharacteristic) q : ℚ) : K) :=
  rfl

theorem mrangeRestrict_valuation_ratCast_le_one_iff_padicValuation_le_one
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF (q : K) ≤ 1 ↔
      Rat.padicValuation F.residueCharacteristic q ≤ 1 := by
  rw [← Subtype.coe_le_coe]
  simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
    F.valuation_ratCast_le_one_iff_padicValuation_le_one q

theorem ratCast_preimage_mrangeRestrict_valuationSubring_eq_padicValuationSubring
    (F : LocalField.{u, v} K) [CharZero K] :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF).valuationSubring.comap (Rat.castHom K) =
      (Rat.padicValuation F.residueCharacteristic).valuationSubring := by
  ext q
  rw [ValuationSubring.mem_comap]
  change LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((Rat.castHom K) q) ≤ 1 ↔
    Rat.padicValuation F.residueCharacteristic q ≤ 1
  simpa using
    F.mrangeRestrict_valuation_ratCast_le_one_iff_padicValuation_le_one q

theorem ratCast_mrangeRestrict_valuation_isEquiv_padicValuation
    (F : LocalField.{u, v} K) [CharZero K] :
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF).comap (Rat.castHom K)).IsEquiv
      (Rat.padicValuation F.residueCharacteristic) := by
  refine (Valuation.isEquiv_iff_valuationSubring
    (v₁ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF).comap (Rat.castHom K))
    (v₂ := Rat.padicValuation F.residueCharacteristic)).2 ?_
  ext q
  change LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((Rat.castHom K) q) ≤ 1 ↔
    Rat.padicValuation F.residueCharacteristic q ≤ 1
  simpa using
    F.mrangeRestrict_valuation_ratCast_le_one_iff_padicValuation_le_one q

theorem mrangeRestrict_exists_residueCharacteristic_pow_lt_unit
    (F : LocalField.{u, v} K) [CharZero K]
    (gamma : F.mrangeValueGroupˣ) :
    ∃ N : ℕ,
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF
        (((F.residueCharacteristic ^ N : ℕ) : K)) < gamma := by
  have hp_pos :
      0 < LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF (F.residueCharacteristic : K) := by
    rw [← Subtype.coe_lt_coe]
    simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
      (F.toCompleteDVF.valuation.pos_iff).2
        F.natCast_residueCharacteristic_ne_zero_of_charZero
  let delta : F.mrangeValueGroupˣ :=
    Units.mk0
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF (F.residueCharacteristic : K))
      hp_pos.ne'
  have hdelta_lt_one : delta < (1 : F.mrangeValueGroupˣ) := by
    rw [← Units.val_lt_val]
    change
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF (F.residueCharacteristic : K) <
        (1 : F.mrangeValueGroup)
    rw [← Subtype.coe_lt_coe]
    simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
      F.valuation_natCast_residueCharacteristic_lt_one
  have : IsCyclic F.mrangeValueGroupˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_units_isCyclic F.toCompleteDVF
  have : MulArchimedean F.mrangeValueGroupˣ :=
    WithZeroValuation.isCyclic_mulArchimedean F.mrangeValueGroupˣ
  have hdelta_inv : (1 : F.mrangeValueGroupˣ) < delta⁻¹ :=
    one_lt_inv'.2 hdelta_lt_one
  obtain ⟨N, hN⟩ := exists_lt_pow hdelta_inv gamma⁻¹
  refine ⟨N, ?_⟩
  have hpow_lt_units : delta ^ N < gamma := by
    have hinv : (delta⁻¹ ^ N)⁻¹ < (gamma⁻¹)⁻¹ := inv_lt_inv' hN
    simpa [inv_pow] using hinv
  have hpow_lt :
      ((delta ^ N : F.mrangeValueGroupˣ) : F.mrangeValueGroup) <
        (gamma : F.mrangeValueGroup) := by
    exact Units.val_lt_val.2 hpow_lt_units
  simpa [delta, Valuation.map_pow, Nat.cast_pow] using
    hpow_lt

theorem ratCastWithValToK_uniformContinuous
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    UniformContinuous
      ((Rat.castHom K).comp
        (WithVal.equiv
          (Rat.padicValuation F.residueCharacteristic)).toRingHom) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let f : WithVal (Rat.padicValuation F.residueCharacteristic) → K :=
    ((Rat.castHom K).comp
      (WithVal.equiv
        (Rat.padicValuation F.residueCharacteristic)).toRingHom)
  let vq := Rat.padicValuation F.residueCharacteristic
  let vWith : Valuation (WithVal vq) ℤᵐ⁰ := Valued.v
  let w : Valuation K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
      F.toCompleteDVF
  change UniformContinuous f
  refine
    ((Valued.hasBasis_uniformity
        (WithVal (Rat.padicValuation F.residueCharacteristic))
        ℤᵐ⁰).uniformContinuous_iff
        (Valued.hasBasis_uniformity K F.mrangeValueGroup)).2 ?_
  intro gamma _
  let gamma' : F.mrangeValueGroupˣ :=
    Units.map
      MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom gamma
  obtain ⟨N, hN⟩ :=
    F.mrangeRestrict_exists_residueCharacteristic_pow_lt_unit gamma'
  let pNQ : ℚ := ((F.residueCharacteristic ^ N : ℕ) : ℚ)
  have hpN_nat_ne : F.residueCharacteristic ^ N ≠ 0 :=
    pow_ne_zero N F.residueCharacteristic_ne_zero
  have hpNQ_ne : pNQ ≠ 0 := by
    simpa [pNQ] using
      (Nat.cast_ne_zero.mpr hpN_nat_ne :
        ((F.residueCharacteristic ^ N : ℕ) : ℚ) ≠ 0)
  let pNW : WithVal vq := (WithVal.equiv vq).symm pNQ
  have hpNW_ne : vWith pNW ≠ 0 := by
    change vq pNQ ≠ 0
    exact (vq.pos_iff.2 hpNQ_ne).ne'
  have hpNW_restrict_ne : vWith.restrict pNW ≠ 0 := by
    simpa using hpNW_ne
  let delta :
      (MonoidWithZeroHom.ValueGroup₀ (.ofClass vWith))ˣ :=
    Units.mk0 (vWith.restrict pNW) hpNW_restrict_ne
  refine ⟨delta, trivial, ?_⟩
  intro x y hxy
  let xq : ℚ :=
    WithVal.equiv (Rat.padicValuation F.residueCharacteristic) x
  let yq : ℚ :=
    WithVal.equiv (Rat.padicValuation F.residueCharacteristic) y
  have hpadic :
      Rat.padicValuation F.residueCharacteristic (yq - xq) <
        Rat.padicValuation F.residueCharacteristic pNQ := by
    change vq (yq - xq) < vq pNQ
    change vWith.restrict (y - x) < vWith.restrict pNW at hxy
    have hvWith : vWith (y - x) < vWith pNW :=
      (Valuation.restrict_lt_iff vWith).1 hxy
    change vq (yq - xq) < vq pNQ at hvWith
    exact hvWith
  have hcomap :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((yq - xq : ℚ) : K) <
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((pNQ : ℚ) : K) := by
    have hEquiv :=
      F.ratCast_mrangeRestrict_valuation_isEquiv_padicValuation
    have hlt :=
      (hEquiv.lt_iff_lt (x := yq - xq) (y := pNQ)).2 hpadic
    simpa [pNQ] using hlt
  have hfsub :
      f y - f x = ((yq - xq : ℚ) : K) := by
    simp [f, xq, yq]
  change (Valued.v : Valuation K F.mrangeValueGroup).restrict (f y - f x) < gamma
  rw [Valuation.restrict_lt_iff_lt_embedding]
  change w (f y - f x) < (gamma' : F.mrangeValueGroup)
  calc
    w (f y - f x) = w ((yq - xq : ℚ) : K) := by
          rw [hfsub]
    _ < w ((pNQ : ℚ) : K) := hcomap
    _ = w (((F.residueCharacteristic ^ N : ℕ) : K)) := by
          congr 1
          simp [pNQ]
    _ < gamma' := hN

theorem ratCastWithValToK_isUniformInducing
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    IsUniformInducing
      ((Rat.castHom K).comp
        (WithVal.equiv
          (Rat.padicValuation F.residueCharacteristic)).toRingHom) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let f : WithVal (Rat.padicValuation F.residueCharacteristic) → K :=
    ((Rat.castHom K).comp
      (WithVal.equiv
        (Rat.padicValuation F.residueCharacteristic)).toRingHom)
  let vq := Rat.padicValuation F.residueCharacteristic
  let vWith : Valuation (WithVal vq) ℤᵐ⁰ := Valued.v
  let w : Valuation K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
      F.toCompleteDVF
  change IsUniformInducing f
  refine
    ((Valued.hasBasis_uniformity
        (WithVal (Rat.padicValuation F.residueCharacteristic))
        ℤᵐ⁰).isUniformInducing_iff
        (Valued.hasBasis_uniformity K F.mrangeValueGroup)).2 ?_
  constructor
  · exact
      ((Valued.hasBasis_uniformity
          (WithVal (Rat.padicValuation F.residueCharacteristic))
          ℤᵐ⁰).uniformContinuous_iff
          (Valued.hasBasis_uniformity K F.mrangeValueGroup)).1
        F.ratCastWithValToK_uniformContinuous
  · intro delta _
    obtain ⟨q, hq⟩ :=
      Rat.surjective_padicValuation F.residueCharacteristic
        (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := vWith.toMonoidWithZeroHom) delta.1)
    have hq_ne : q ≠ 0 := by
      intro hzero
      have hdelta_zero :
          MonoidWithZeroHom.ValueGroup₀.embedding
              (f := vWith.toMonoidWithZeroHom) delta.1 = 0 := by
        simpa [hzero] using hq.symm
      exact
        (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero delta)
          hdelta_zero
    have hqK_ne : ((q : ℚ) : K) ≠ 0 := by
      exact Rat.cast_ne_zero.mpr hq_ne
    have hvalue_ne :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((q : ℚ) : K) ≠ 0 := by
      rw [← Subtype.coe_ne_coe]
      simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
        ((F.toCompleteDVF.valuation.pos_iff).2 hqK_ne).ne'
    have hrestrict_ne : w.restrict ((q : ℚ) : K) ≠ 0 := by
      simpa using hvalue_ne
    let gamma :
        (MonoidWithZeroHom.ValueGroup₀ (.ofClass w))ˣ :=
      Units.mk0 (w.restrict ((q : ℚ) : K)) hrestrict_ne
    refine ⟨gamma, trivial, ?_⟩
    intro x y hxy
    let xq : ℚ :=
      WithVal.equiv (Rat.padicValuation F.residueCharacteristic) x
    let yq : ℚ :=
      WithVal.equiv (Rat.padicValuation F.residueCharacteristic) y
    have hfsub :
        f y - f x = ((yq - xq : ℚ) : K) := by
      simp [f, xq, yq]
    have hcomap :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((yq - xq : ℚ) : K) <
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF ((q : ℚ) : K) := by
      change w.restrict (f y - f x) < w.restrict ((q : ℚ) : K) at hxy
      rw [hfsub] at hxy
      exact (Valuation.restrict_lt_iff w).1 hxy
    have hpadic :
        Rat.padicValuation F.residueCharacteristic (yq - xq) <
          Rat.padicValuation F.residueCharacteristic q := by
      have hEquiv :=
        F.ratCast_mrangeRestrict_valuation_isEquiv_padicValuation
      exact (hEquiv.lt_iff_lt (x := yq - xq) (y := q)).1 hcomap
    change vWith.restrict (y - x) < delta
    rw [Valuation.restrict_lt_iff_lt_embedding]
    change
      vq (yq - xq) <
        MonoidWithZeroHom.ValueGroup₀.embedding
          (f := vWith.toMonoidWithZeroHom) delta.1
    simpa [hq] using hpadic

theorem ratCastWithValToQpadicClosureSubfield_uniformContinuous
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    UniformContinuous F.ratCastWithValToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  exact
    F.ratCastWithValToK_uniformContinuous.subtype_mk
      (fun q => F.ratCast_mem_qpadicClosureSubfield
        ((WithVal.equiv
          (Rat.padicValuation F.residueCharacteristic) q : ℚ)))

theorem ratCastWithValToQpadicClosureSubfield_isUniformInducing
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    IsUniformInducing F.ratCastWithValToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  have hK :
      IsUniformInducing
        (((↑) : F.qpadicClosureSubfield → K) ∘
          F.ratCastWithValToQpadicClosureSubfield) := by
    simpa [Function.comp_def, ratCastWithValToQpadicClosureSubfield,
      ratCastToQpadicClosureSubfield] using
      F.ratCastWithValToK_isUniformInducing
  exact
    (isUniformInducing_val
      (F.qpadicClosureSubfield : Set K)).of_comp_iff.1 hK

theorem ratCastWithValToQpadicClosureSubfield_denseRange
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    DenseRange F.ratCastWithValToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let i : ↥(F.ratSubfield : Set K) → F.qpadicClosureSubfield :=
    Set.inclusion
      (show (F.ratSubfield : Set K) ⊆
        (F.qpadicClosureSubfield : Set K) from
        F.ratSubfield_le_qpadicClosureSubfield)
  let j : WithVal (Rat.padicValuation F.residueCharacteristic) →
      ↥(F.ratSubfield : Set K) :=
    fun q =>
      ⟨((WithVal.equiv
        (Rat.padicValuation F.residueCharacteristic) q : ℚ) : K),
        F.ratCast_mem_ratSubfield
          ((WithVal.equiv
            (Rat.padicValuation F.residueCharacteristic) q : ℚ))⟩
  have hi : DenseRange i := by
    simpa only [i] using
      F.ratSubfield_denseRange_in_qpadicClosureSubfield
  have hj : Function.Surjective j := by
    intro z
    rcases z.2 with ⟨q, hq⟩
    refine ⟨(WithVal.equiv
      (Rat.padicValuation F.residueCharacteristic)).symm q, ?_⟩
    ext
    simpa [j, ratSubfield] using hq
  have hcomp : DenseRange (i ∘ j) :=
    hi.comp hj.denseRange (continuous_inclusion _)
  have hfun : i ∘ j = F.ratCastWithValToQpadicClosureSubfield := by
    funext q
    apply Subtype.ext
    rfl
  rw [hfun] at hcomp
  exact hcomp

theorem ratCastToQpadicClosureSubfield_denseRange
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    DenseRange F.ratCastToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  apply DenseRange.of_comp
    (g := WithVal.equiv
      (Rat.padicValuation F.residueCharacteristic))
  simpa [Function.comp_def, ratCastWithValToQpadicClosureSubfield]
    using F.ratCastWithValToQpadicClosureSubfield_denseRange

noncomputable def qpadicCompletionToQpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    (Rat.padicValuation F.residueCharacteristic).Completion →+*
      F.qpadicClosureSubfield := by
  letI : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  letI : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  haveI : CompleteSpace F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_completeSpace
  exact
    UniformSpace.Completion.extensionHom
      F.ratCastWithValToQpadicClosureSubfield
      F.ratCastWithValToQpadicClosureSubfield_uniformContinuous.continuous

theorem qpadicCompletionToQpadicClosureSubfield_coe
    (F : LocalField.{u, v} K) [CharZero K]
    (q : WithVal (Rat.padicValuation F.residueCharacteristic)) :
    F.qpadicCompletionToQpadicClosureSubfield q =
      F.ratCastWithValToQpadicClosureSubfield q := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have : CompleteSpace F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_completeSpace
  exact
    UniformSpace.Completion.extensionHom_coe
      F.ratCastWithValToQpadicClosureSubfield
      F.ratCastWithValToQpadicClosureSubfield_uniformContinuous.continuous q

theorem qpadicCompletionToQpadicClosureSubfield_isUniformInducing
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    IsUniformInducing F.qpadicCompletionToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have : CompleteSpace F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_completeSpace
  simpa [qpadicCompletionToQpadicClosureSubfield,
    UniformSpace.Completion.extensionHom] using
    UniformSpace.Completion.isUniformInducing_extension
      (f := F.ratCastWithValToQpadicClosureSubfield)
      F.ratCastWithValToQpadicClosureSubfield_isUniformInducing

theorem qpadicCompletionToQpadicClosureSubfield_denseRange
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    DenseRange F.qpadicCompletionToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  apply DenseRange.of_comp
    (g := fun q : WithVal (Rat.padicValuation F.residueCharacteristic) =>
      (q : (Rat.padicValuation F.residueCharacteristic).Completion))
  simpa [Function.comp_def,
    F.qpadicCompletionToQpadicClosureSubfield_coe] using
    F.ratCastWithValToQpadicClosureSubfield_denseRange

noncomputable def qpadicNumbersToQpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    ℚ_[F.residueCharacteristic] →+* F.qpadicClosureSubfield :=
  F.qpadicCompletionToQpadicClosureSubfield.comp
    (Padic.withValRingEquiv
      (p := F.residueCharacteristic)).symm.toRingHom

theorem qpadicNumbersToQpadicClosureSubfield_ratCast
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.qpadicNumbersToQpadicClosureSubfield
        (q : ℚ_[F.residueCharacteristic]) =
      F.ratCastToQpadicClosureSubfield q := by
  let vq := Rat.padicValuation F.residueCharacteristic
  let e := Padic.withValRingEquiv (p := F.residueCharacteristic)
  have hcast :
      e (((WithVal.equiv vq).symm q : WithVal vq) :
          vq.Completion) =
        (q : ℚ_[F.residueCharacteristic]) := by
    rw [Padic.coe_withValRingEquiv]
    simpa [vq, Function.comp_def] using
      (UniformSpace.Completion.extension_coe
        (f := ((Rat.castHom ℚ_[F.residueCharacteristic]).comp
          (WithVal.equiv (Rat.padicValuation F.residueCharacteristic)).toRingHom :
            WithVal (Rat.padicValuation F.residueCharacteristic) →
              ℚ_[F.residueCharacteristic]))
        (Padic.isUniformInducing_cast_withVal
          (p := F.residueCharacteristic)).uniformContinuous
        ((WithVal.equiv (Rat.padicValuation F.residueCharacteristic)).symm q))
  have hsymm :
      e.symm (q : ℚ_[F.residueCharacteristic]) =
        (((WithVal.equiv vq).symm q : WithVal vq) :
          vq.Completion) := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact hcast.symm
  calc
    F.qpadicNumbersToQpadicClosureSubfield
        (q : ℚ_[F.residueCharacteristic])
        = F.qpadicCompletionToQpadicClosureSubfield
            (e.symm (q : ℚ_[F.residueCharacteristic])) := rfl
    _ = F.qpadicCompletionToQpadicClosureSubfield
          (((WithVal.equiv vq).symm q : WithVal vq) :
            vq.Completion) := by
          rw [hsymm]
    _ = F.ratCastWithValToQpadicClosureSubfield
          ((WithVal.equiv vq).symm q) := by
          simpa [vq] using
            F.qpadicCompletionToQpadicClosureSubfield_coe
              ((WithVal.equiv vq).symm q)
    _ = F.ratCastToQpadicClosureSubfield q := by
          ext
          simp [ratCastWithValToQpadicClosureSubfield, vq]

theorem qpadicNumbersToQpadicClosureSubfield_isUniformInducing
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    IsUniformInducing F.qpadicNumbersToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have hcomp :
      IsUniformInducing
        (F.qpadicCompletionToQpadicClosureSubfield ∘
          (Padic.withValUniformEquiv
            (p := F.residueCharacteristic)).symm) :=
    F.qpadicCompletionToQpadicClosureSubfield_isUniformInducing.comp
      (Padic.withValUniformEquiv
        (p := F.residueCharacteristic)).symm.isUniformInducing
  have hinv :
      ⇑(Padic.withValUniformEquiv
          (p := F.residueCharacteristic)).symm =
        ⇑(Padic.withValRingEquiv
          (p := F.residueCharacteristic)).symm := by
    funext x
    exact congrArg
      (fun e :
          (Rat.padicValuation F.residueCharacteristic).Completion ≃
            ℚ_[F.residueCharacteristic] => e.symm x)
      Padic.toEquiv_withValUniformEquiv_eq_toEquiv_withValRingEquiv
  change
    IsUniformInducing
      (F.qpadicCompletionToQpadicClosureSubfield ∘
        ⇑(Padic.withValRingEquiv
          (p := F.residueCharacteristic)).symm)
  rw [← hinv]
  exact hcomp

theorem qpadicNumbersToQpadicClosureSubfield_isClosed_range
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    IsClosed (Set.range F.qpadicNumbersToQpadicClosureSubfield) := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have hEmbedding :
      IsUniformEmbedding F.qpadicNumbersToQpadicClosureSubfield :=
    ⟨F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing,
      RingHom.injective _⟩
  exact hEmbedding.isClosedEmbedding.isClosed_range

theorem qpadicNumbersToQpadicClosureSubfield_denseRange
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    DenseRange F.qpadicNumbersToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  apply DenseRange.of_comp
    (g := ((↑) : ℚ → ℚ_[F.residueCharacteristic]))
  have hfun :
      F.qpadicNumbersToQpadicClosureSubfield ∘
          ((↑) : ℚ → ℚ_[F.residueCharacteristic]) =
        F.ratCastToQpadicClosureSubfield := by
    funext q
    exact F.qpadicNumbersToQpadicClosureSubfield_ratCast q
  rw [hfun]
  exact F.ratCastToQpadicClosureSubfield_denseRange

theorem qpadicNumbersToQpadicClosureSubfield_surjective
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    Function.Surjective F.qpadicNumbersToQpadicClosureSubfield := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  rw [← Set.range_eq_univ]
  have hdense := F.qpadicNumbersToQpadicClosureSubfield_denseRange
  have hclosed := F.qpadicNumbersToQpadicClosureSubfield_isClosed_range
  exact hclosed.closure_eq.symm.trans hdense.closure_range

noncomputable def qpadicNumbersEquivQpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    ℚ_[F.residueCharacteristic] ≃+* F.qpadicClosureSubfield :=
  RingEquiv.ofBijective F.qpadicNumbersToQpadicClosureSubfield
    ⟨RingHom.injective _,
      F.qpadicNumbersToQpadicClosureSubfield_surjective⟩

theorem qpadicNumbersEquivQpadicClosureSubfield_apply
    (F : LocalField.{u, v} K) [CharZero K]
    (x : ℚ_[F.residueCharacteristic]) :
    F.qpadicNumbersEquivQpadicClosureSubfield x =
      F.qpadicNumbersToQpadicClosureSubfield x :=
  rfl

theorem qpadicNumbersEquivQpadicClosureSubfield_ratCast
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.qpadicNumbersEquivQpadicClosureSubfield
        (q : ℚ_[F.residueCharacteristic]) =
      F.ratCastToQpadicClosureSubfield q := by
  simp

noncomputable abbrev qpadicClosureSubfield_nontriviallyNormedField
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    NontriviallyNormedField F.qpadicClosureSubfield := by
  letI : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  haveI :
      (Valued.v : Valuation K F.mrangeValueGroup).RankOne := by
    change
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
        F.toCompleteDVF).RankOne
    exact
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_rankOne
        F.toCompleteDVF
  letI : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let pSub : F.qpadicClosureSubfield :=
    F.ratCastToQpadicClosureSubfield (F.residueCharacteristic : ℚ)
  have hpSub_coe :
      (pSub : K) = (F.residueCharacteristic : K) := by
    simp [pSub]
  refine NontriviallyNormedField.ofNormNeOne ?_
  refine ⟨pSub, ?_, ?_⟩
  · intro hp
    have hpK : (pSub : K) = 0 := by
      simpa using congrArg Subtype.val hp
    rw [hpSub_coe] at hpK
    exact F.natCast_residueCharacteristic_ne_zero_of_charZero hpK
  · have hpVal_lt_one :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF
          (F.residueCharacteristic : K) < 1 := by
      rw [← Subtype.coe_lt_coe]
      simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
        F.valuation_natCast_residueCharacteristic_lt_one
    have hpNorm_lt_one_K :
        ‖(F.residueCharacteristic : K)‖ < 1 := by
      simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued] using
        (Valued.toNormedField.norm_lt_one_iff
          (x := (F.residueCharacteristic : K))).2 hpVal_lt_one
    have hpNorm_lt_one : ‖pSub‖ < 1 := by
      change ‖(pSub : K)‖ < 1
      simpa [hpSub_coe] using hpNorm_lt_one_K
    exact ne_of_lt hpNorm_lt_one

noncomputable abbrev qpadicClosureSubfield_normedAlgebra
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    letI : NontriviallyNormedField F.qpadicClosureSubfield :=
      F.qpadicClosureSubfield_nontriviallyNormedField
    NormedAlgebra F.qpadicClosureSubfield K := by
  letI : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  letI : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  letI : NontriviallyNormedField F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_nontriviallyNormedField
  exact
    { (inferInstance : Algebra F.qpadicClosureSubfield K) with
      norm_smul_le := fun a x => by
        change ‖(a : K) * x‖ ≤ ‖(a : K)‖ * ‖x‖
        exact norm_mul_le (a : K) x }

theorem finiteDimensional_over_qpadicClosureSubfield
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Valued K F.mrangeValueGroup :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
    letI : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    letI : NontriviallyNormedField F.qpadicClosureSubfield :=
      F.qpadicClosureSubfield_nontriviallyNormedField
    letI : NormedAlgebra F.qpadicClosureSubfield K :=
      F.qpadicClosureSubfield_normedAlgebra
    FiniteDimensional F.qpadicClosureSubfield K := by
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let : NontriviallyNormedField F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_nontriviallyNormedField
  let : NormedAlgebra F.qpadicClosureSubfield K :=
    F.qpadicClosureSubfield_normedAlgebra
  have : ProperSpace K :=
    F.mrangeRestrict_properSpace
  have : CompleteSpace F.qpadicClosureSubfield :=
    (F.qpadicClosureSubfield_isClosed : IsClosed
      (F.qpadicClosureSubfield : Set K)).completeSpace_coe
  exact
    FiniteDimensional.of_locallyCompactSpace F.qpadicClosureSubfield

noncomputable abbrev qpadicNumbersAlgebra
    (F : LocalField.{u, v} K) [CharZero K] :
    Algebra ℚ_[F.residueCharacteristic] K :=
  RingHom.toAlgebra
    (F.qpadicClosureSubfield.subtype.comp
      (F.qpadicNumbersEquivQpadicClosureSubfield :
        ℚ_[F.residueCharacteristic] →+* F.qpadicClosureSubfield))

theorem qpadicNumbersAlgebra_algebraMap
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Algebra ℚ_[F.residueCharacteristic] K :=
      F.qpadicNumbersAlgebra
    algebraMap ℚ_[F.residueCharacteristic] K =
      F.qpadicClosureSubfield.subtype.comp
        (F.qpadicNumbersEquivQpadicClosureSubfield :
          ℚ_[F.residueCharacteristic] →+* F.qpadicClosureSubfield) := by
  rfl

theorem qpadicNumbersAlgebra_algebraMap_apply
    (F : LocalField.{u, v} K) [CharZero K]
    (x : ℚ_[F.residueCharacteristic]) :
    letI : Algebra ℚ_[F.residueCharacteristic] K :=
      F.qpadicNumbersAlgebra
    algebraMap ℚ_[F.residueCharacteristic] K x =
      (F.qpadicNumbersEquivQpadicClosureSubfield x : K) := by
  rfl

theorem finiteDimensional_over_qpadicNumbers
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Algebra ℚ_[F.residueCharacteristic] K :=
      F.qpadicNumbersAlgebra
    FiniteDimensional ℚ_[F.residueCharacteristic] K := by
  let : Algebra ℚ_[F.residueCharacteristic] K :=
    F.qpadicNumbersAlgebra
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let : NontriviallyNormedField F.qpadicClosureSubfield :=
    F.qpadicClosureSubfield_nontriviallyNormedField
  let : NormedAlgebra F.qpadicClosureSubfield K :=
    F.qpadicClosureSubfield_normedAlgebra
  have : FiniteDimensional F.qpadicClosureSubfield K :=
    F.finiteDimensional_over_qpadicClosureSubfield
  have hcompat :
      (algebraMap F.qpadicClosureSubfield K).comp
          (F.qpadicNumbersEquivQpadicClosureSubfield :
            ℚ_[F.residueCharacteristic] →+* F.qpadicClosureSubfield) =
        (RingEquiv.refl K).toRingHom.comp
          (algebraMap ℚ_[F.residueCharacteristic] K) := by
    ext x
    rfl
  have hrank :
      Module.rank ℚ_[F.residueCharacteristic] K =
        Module.rank F.qpadicClosureSubfield K := by
    simpa using
      (Algebra.rank_eq_of_equiv_equiv
        F.qpadicNumbersEquivQpadicClosureSubfield
        (RingEquiv.refl K) hcompat)
  exact
    FiniteDimensional.of_rank_eq_nat
      (n := Module.finrank F.qpadicClosureSubfield K) <| by
        simpa [Module.finrank_eq_rank'] using hrank

theorem mixedCharacteristic_exists_qpadic_finiteExtension
    (F : LocalField.{u, v} K) [CharZero K] :
    ∃ p : ℕ, p = F.residueCharacteristic ∧
      ∃ hp : Nat.Prime p,
        letI : Fact p.Prime := ⟨hp⟩
        ∃ hAlg : Algebra ℚ_[p] K,
          letI : Algebra ℚ_[p] K := hAlg
          FiniteDimensional ℚ_[p] K := by
  refine
    ⟨F.residueCharacteristic, rfl, F.residueCharacteristic_prime, ?_⟩
  exact
    ⟨F.qpadicNumbersAlgebra, F.finiteDimensional_over_qpadicNumbers⟩

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.CompletedEvaluation
section
noncomputable section

open Filter
open scoped PowerSeries
open scoped PowerSeries.WithPiTopology

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open SameUniformizer

variable {K : Type u} [Field K]

noncomputable local instance (priority := 50)
    standardLubinTateLevelCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace F.valuationSubring :=
  ⊥

noncomputable local instance
    standardLubinTateLevelTargetWithIdeal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

noncomputable local instance
    standardLubinTateLevelTargetCompleteSpace
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    standardLubinTateLevelTargetT2Space
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

noncomputable def standardLubinTateLevelCoefficientHom
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.valuationSubring →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  integerMap F.toCompleteDVF.toDVF
    (standardLubinTateLevelCompleteDVF hπ n).toDVF

@[simp]
theorem standardLubinTateLevelCoefficientHom_apply
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    (standardLubinTateLevelCoefficientHom hπ n a).1 =
        algebraMap K (standardLubinTateLevelField hπ n) (a : K) := by
  exact integerMap_apply F.toCompleteDVF.toDVF
    (standardLubinTateLevelCompleteDVF hπ n).toDVF a

theorem standardLubinTatePrimitivePointInteger_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointInteger hπ n) := by
  apply WithIdeal.isTopologicallyNilpotent_of_mem
  exact
    (standardLubinTateLevelCompleteDVF hπ n).uniformizer_mem_maximalIdeal
      (standardLubinTatePrimitivePoint_isUniformizer hπ n)

noncomputable def standardLubinTateLevelPowerSeriesEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    F.valuationSubring⟦X⟧ →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  PowerSeries.eval₂Hom
    (φ := standardLubinTateLevelCoefficientHom hπ n)
    continuous_of_discreteTopology hx

@[simp]
theorem standardLubinTateLevelPowerSeriesEval_X
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx PowerSeries.X = x := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

@[simp]
theorem standardLubinTateLevelPowerSeriesEval_C
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (PowerSeries.C a) =
      standardLubinTateLevelCoefficientHom hπ n a := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

@[simp]
theorem standardLubinTateLevelPowerSeriesEval_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (P : Polynomial F.valuationSubring) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (P : PowerSeries F.valuationSubring) =
      Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) x P := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_coe]

theorem standardLubinTateLevelPowerSeriesEval_continuous
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    Continuous
      (standardLubinTateLevelPowerSeriesEval hπ n x hx) := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.continuous_eval₂
    (φ := standardLubinTateLevelCoefficientHom hπ n)
    continuous_of_discreteTopology hx

theorem standardLubinTateLevelPowerSeriesEval_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries F.valuationSubring)
    (hf : PowerSeries.HasSubst f) :
    PowerSeries.HasEval
      (standardLubinTateLevelPowerSeriesEval hπ n x hx f) := by
  exact hf.hasEval.map
    (standardLubinTateLevelPowerSeriesEval_continuous hπ n x hx)

theorem standardLubinTateLevelPowerSeriesEval_subst
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a f : PowerSeries F.valuationSubring)
    (ha : PowerSeries.HasSubst a)
    (haEval : PowerSeries.HasEval
      (standardLubinTateLevelPowerSeriesEval hπ n x hx a)) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (PowerSeries.subst a f) =
      standardLubinTateLevelPowerSeriesEval hπ n
        (standardLubinTateLevelPowerSeriesEval hπ n x hx a)
        haEval f := by
  let R := F.valuationSubring
  let S :=
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
  simp only [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap R S) x
      (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap R S)
      (PowerSeries.eval₂ (algebraMap R S) x a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst,
    Function.const_apply] using
      (MvPowerSeries.eval₂_subst
        (R := R) (S := R) (T := S)
        (a := fun _ : Unit ↦ a) ha.const
        (PowerSeries.hasEval hx) f)

noncomputable def standardLubinTatePrimitivePointEvaluation
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.valuationSubring⟦X⟧ →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateLevelPowerSeriesEval hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

noncomputable def standardLubinTateEndomorphismEvalAt
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateLevelPowerSeriesEval hπ n x hx
    (standardLubinTateEndomorphism hπ a)

theorem standardLubinTateEndomorphismEvalAt_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    PowerSeries.HasEval
      (standardLubinTateEndomorphismEvalAt hπ n x hx a) := by
  exact standardLubinTateLevelPowerSeriesEval_hasEval hπ n x hx
    (standardLubinTateEndomorphism hπ a)
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).hasSubst

noncomputable def standardLubinTateEndomorphismValue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateEndomorphismEvalAt hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a

theorem standardLubinTateEndomorphismValue_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    PowerSeries.HasEval
      (standardLubinTateEndomorphismValue hπ n a) :=
  standardLubinTateEndomorphismEvalAt_hasEval hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a

@[simp]
theorem standardLubinTateEndomorphismEvalAt_one
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateEndomorphismEvalAt hπ n x hx 1 = x := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_one,
    standardLubinTateLevelPowerSeriesEval_X]

@[simp]
theorem standardLubinTateEndomorphismEvalAt_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateEndomorphismEvalAt hπ n x hx 0 = 0 := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_zero, map_zero]

theorem standardLubinTateEndomorphismEvalAt_mul
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (a * b) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTateEndomorphismEvalAt hπ n x hx b)
        (standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx b) a := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_mul]
  exact standardLubinTateLevelPowerSeriesEval_subst hπ n x hx
    (standardLubinTateEndomorphism hπ b)
    (standardLubinTateEndomorphism hπ a)
    (standardLubinTateEndomorphism_hasLinearTerm hπ b).hasSubst
    (standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx b)

theorem standardLubinTateEndomorphismValue_mul
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n (a * b) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTateEndomorphismValue hπ n b)
        (standardLubinTateEndomorphismValue_hasEval hπ n b) a :=
  standardLubinTateEndomorphismEvalAt_mul hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a b

@[simp]
theorem standardLubinTateEndomorphismValue_one
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateEndomorphismValue hπ n 1 =
      standardLubinTatePrimitivePointInteger hπ n :=
  standardLubinTateEndomorphismEvalAt_one hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

@[simp]
theorem standardLubinTateEndomorphismValue_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateEndomorphismValue hπ n 0 = 0 :=
  standardLubinTateEndomorphismEvalAt_zero hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

end LubinTate

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.Core
section
noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

@[simp] theorem principalUnitPadic_natCast_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
    (n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x =
      Additive.ofMul (x ^ n) := by
  calc
    (n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x =
        n • Additive.ofMul x :=
      Nat.cast_smul_eq_nsmul ℤ_[F.residueCharacteristic] n (Additive.ofMul x)
    _ = Additive.ofMul (x ^ n) := rfl

@[simp] theorem principalUnitPadic_nsmul_eq_pow
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
    Additive.toMul
        ((n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x) = x ^ n := by
  exact congrArg Additive.toMul
    (principalUnitPadic_natCast_smul F n x)

theorem principalUnitPadic_smul_mem_higher
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (a : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)
    (hx : (x : F.valuationSubringˣ) ∈
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r) :
    ((Additive.toMul (a • Additive.ofMul x) :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
      F.valuationSubringˣ) ∈
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r := by
  let n := r - 1
  have hn : n + 1 = r := Nat.sub_add_cancel hr
  let y : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1 :=
    Additive.toMul (a • Additive.ofMul x)
  have hxq :
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
        1 (n + 1) x = 1 := by
    exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
      F.toCompleteDVF).principalUnitSubquotient_mk_eq_one_iff x).2
      (by
        change (x : F.valuationSubringˣ) ∈
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) (n + 1)
        rw [hn]
        exact hx)
  have hcoord :
      Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF y)) =
        a • Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF x)) := by
    have h := congrArg
      (fun z : Additive
          (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
        Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (Additive.toMul z)))
      (principalUnitAddEquivInverseLimitCarrier_map_smul
        F a (Additive.ofMul x))
    exact h
  have hyq :
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
        1 (n + 1) y = 1 := by
    apply Additive.ofMul.injective
    calc
      Additive.ofMul
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
            1 (n + 1) y) =
          a • Additive.ofMul
            ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
              1 (n + 1) x) := by
        simpa only [principalUnitMulEquivInverseLimitCarrier_apply] using hcoord
      _ = a • Additive.ofMul (1 :
          Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by rw [hxq]
      _ = 0 := by
        rw [show Additive.ofMul
          (1 : Internal.principalUnitQuotientCarrier F.toCompleteDVF n) = 0 from rfl]
        exact (principalUnitQuotientCarrierPadicModule F n).smul_zero a
      _ = Additive.ofMul (1 :
          Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := rfl
  change (y : F.valuationSubringˣ) ∈
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r
  rw [← hn]
  exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
    F.toCompleteDVF).principalUnitSubquotient_mk_eq_one_iff y).1 hyq

theorem principalUnitPadic_residueCharacteristic_mul_smul_mem_succ
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (b : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)
    (hx : (x : F.valuationSubringˣ) ∈
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r) :
    ((Additive.toMul
        (((F.residueCharacteristic : ℤ_[F.residueCharacteristic]) * b) •
          Additive.ofMul x) :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
      F.valuationSubringˣ) ∈
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) (r + 1) := by
  have hscalar :
      ((F.residueCharacteristic : ℤ_[F.residueCharacteristic]) * b) •
          Additive.ofMul x =
        b • Additive.ofMul (x ^ F.residueCharacteristic) := by
    rw [mul_comm, mul_smul, principalUnitPadic_natCast_smul]
  rw [hscalar]
  apply principalUnitPadic_smul_mem_higher F
    (Nat.succ_le_succ (Nat.zero_le r)) b (x ^ F.residueCharacteristic)
  exact higherPrincipalUnitGroup.pow_mem_succ_of_residue_ringChar_eq
    F.toCompleteDVF
    (residueCharacteristic_prime_and_card_eq_pow_residueDegree F).1 hr rfl hx

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveAction
section
noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance (priority := 50)
    primitiveActionCoefficientUniformSpace
    (F : LocalField.{u, v} K) : UniformSpace F.valuationSubring :=
  ⊥

noncomputable local instance
    primitiveActionTargetWithIdeal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

noncomputable local instance
    primitiveActionTargetCompleteSpace
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    primitiveActionTargetT2Space
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

namespace SameUniformizer

variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

theorem standardLubinTateSeries_hasLinearTerm
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    HasLinearTerm (standardLubinTateSeries hπ).toPowerSeries
      (fun _ : Unit => π) := by
  have hlinear :
      (standardLubinTateSeries hπ).toPowerSeries -
          linearForm (fun _ : Unit => π) =
        (PowerSeries.X : PowerSeries F.valuationSubring) ^
          Nat.card F.residueField := by
    simp [LubinTateSeries.standardLubinTateSeries_toPowerSeries,
      standardLubinTatePowerSeries, linearForm]
    rw [PowerSeries.C_apply, PowerSeries.X_apply]
    ring
  rw [HasLinearTerm, hlinear, ← PowerSeries.order_eq_order,
    PowerSeries.order_X_pow]
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

theorem standardLubinTateEndomorphism_uniformizer
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    standardLubinTateEndomorphism hπ π =
      (standardLubinTateSeries hπ).toPowerSeries := by
  apply
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardLubinTateSeries hπ) (standardLubinTateSeries hπ)
      (fun _ : Unit => π)
      (standardLubinTateEndomorphism_hasLinearTerm hπ π)
      (standardLubinTateEndomorphism_intertwines hπ π)
      (standardLubinTateSeries_hasLinearTerm hπ)
  rw [Intertwines]
  change
    MvPowerSeries.subst
        (fun _ : Unit =>
          (standardLubinTateSeries hπ).toPowerSeries)
        (standardLubinTateSeries hπ).toPowerSeries =
      MvPowerSeries.subst
        (fun i : Unit =>
          inVariable (standardLubinTateSeries hπ) i)
        (standardLubinTateSeries hπ).toPowerSeries
  congr 1
  funext i
  cases i
  exact
    (PowerSeries.X_subst
      (standardLubinTateSeries hπ).toPowerSeries).symm

end SameUniformizer

section AnalyticAction

variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

noncomputable local instance
    standardLubinTatePrimitiveActionCoefficientUniformSpace :
    UniformSpace F.valuationSubring :=
  ⊥

private noncomputable local instance
    standardLubinTatePrimitiveActionTargetWithIdeal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

private noncomputable local instance
    standardLubinTatePrimitiveActionTargetCompleteSpace
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

private noncomputable local instance
    standardLubinTatePrimitiveActionTargetT2Space
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private noncomputable local instance
    standardLubinTatePrimitiveActionAlgebra
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (standardLubinTateLevelCoefficientHom hπ n).toAlgebra

noncomputable def standardLubinTateFormalAdd
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  MvPowerSeries.eval₂
    (standardLubinTateLevelCoefficientHom hπ n) ![x, y]
    (SameUniformizer.standardFormalGroupPowerSeries hπ)

theorem standardLubinTateEndomorphismEvalAt_add
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (a + b) =
      standardLubinTateFormalAdd hπ n
        (standardLubinTateEndomorphismEvalAt hπ n x hx a)
        (standardLubinTateEndomorphismEvalAt hπ n x hx b) := by
  let ea := SameUniformizer.standardLubinTateEndomorphism hπ a
  let eb := SameUniformizer.standardLubinTateEndomorphism hπ b
  have hea0 : PowerSeries.constantCoeff ea = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ a).constantCoeff_eq_zero
  have heb0 : PowerSeries.constantCoeff eb = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ b).constantCoeff_eq_zero
  have hab :
      MvPowerSeries.HasSubst (![ea, eb] :
        Fin 2 → PowerSeries F.valuationSubring) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun i => by
        fin_cases i
        · exact hea0
        · exact heb0)
  rw [standardLubinTateEndomorphismEvalAt,
    SameUniformizer.standardLubinTateEndomorphism_add]
  simp only [standardLubinTateFormalAdd,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  have hcoeff :
      algebraMap F.valuationSubring
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =
        standardLubinTateLevelCoefficientHom hπ n := by
    rfl
  have hsubst :=
    MvPowerSeries.eval₂_subst
      (R := F.valuationSubring) (S := F.valuationSubring)
      (T :=
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
      (a := (![ea, eb] :
        Fin 2 → PowerSeries F.valuationSubring))
      hab (b := fun _ : Unit => x) (PowerSeries.hasEval hx)
      (SameUniformizer.standardFormalGroupPowerSeries hπ)
  rw [hcoeff] at hsubst
  have hvalues :
      (fun s : Fin 2 =>
        MvPowerSeries.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (fun _ : Unit => x) (![ea, eb] s)) =
        ![
          MvPowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n)
            (fun _ : Unit => x) ea,
          MvPowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n)
            (fun _ : Unit => x) eb] := by
    funext s
    fin_cases s <;> rfl
  rw [hvalues] at hsubst
  simpa only [ea, eb, standardLubinTateEndomorphismEvalAt,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂,
    Function.const_apply] using hsubst

theorem standardLubinTateEndomorphismValue_add
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n (a + b) =
      standardLubinTateFormalAdd hπ n
        (standardLubinTateEndomorphismValue hπ n a)
        (standardLubinTateEndomorphismValue hπ n b) :=
  standardLubinTateEndomorphismEvalAt_add hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a b

theorem standardLubinTateEndomorphismEvalAt_eq_of_point_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx a =
      standardLubinTateEndomorphismEvalAt hπ n y hy a := by
  subst y
  rfl

theorem standardLubinTateEndomorphismEvalAt_zero_point
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n 0
        PowerSeries.HasEval.zero a = 0 := by
  have h :=
    standardLubinTateEndomorphismEvalAt_mul hπ n 0
      PowerSeries.HasEval.zero a 0
  simpa using h.symm

theorem standardLubinTateEndomorphismEvalAt_unit_injective
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ)
    {x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      standardLubinTateEndomorphismEvalAt hπ n x hx
          (u : F.valuationSubring) =
        standardLubinTateEndomorphismEvalAt hπ n y hy
          (u : F.valuationSubring)) :
    x = y := by
  let ux :=
    standardLubinTateEndomorphismEvalAt hπ n x hx
      (u : F.valuationSubring)
  let uy :=
    standardLubinTateEndomorphismEvalAt hπ n y hy
      (u : F.valuationSubring)
  let hux : PowerSeries.HasEval ux :=
    standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx
      (u : F.valuationSubring)
  let huy : PowerSeries.HasEval uy :=
    standardLubinTateEndomorphismEvalAt_hasEval hπ n y hy
      (u : F.valuationSubring)
  calc
    x =
        standardLubinTateEndomorphismEvalAt hπ n x hx
          (((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
            (u : F.valuationSubring)) := by simp
    _ =
        standardLubinTateEndomorphismEvalAt hπ n ux hux
          ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) :=
      standardLubinTateEndomorphismEvalAt_mul hπ n x hx
        ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring)
        (u : F.valuationSubring)
    _ =
        standardLubinTateEndomorphismEvalAt hπ n uy huy
          ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) := by
      apply
        standardLubinTateEndomorphismEvalAt_eq_of_point_eq
          hπ n ux uy hux huy
      exact hxy
    _ =
        standardLubinTateEndomorphismEvalAt hπ n y hy
          (((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
            (u : F.valuationSubring)) :=
      (standardLubinTateEndomorphismEvalAt_mul hπ n y hy
        ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring)
        (u : F.valuationSubring)).symm
    _ = y := by simp

theorem standardLubinTateEndomorphismEvalAt_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (r : ℕ) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (π ^ r) =
      Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) x
        (standardLubinTatePolynomialIterate F π r) := by
  induction r with
  | zero =>
      simp [standardLubinTatePolynomialIterate_zero]
  | succ r ih =>
      rw [pow_succ',
        standardLubinTateEndomorphismEvalAt_mul]
      rw [standardLubinTateEndomorphismEvalAt,
        SameUniformizer.standardLubinTateEndomorphism_uniformizer,
        ← standardLubinTatePolynomial_toPowerSeries_eq_series hπ,
        standardLubinTateLevelPowerSeriesEval_coe, ih,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.eval₂_comp]

noncomputable def standardLubinTatePrimitivePointIntegerAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateEndomorphismValue hπ n
    (u : F.valuationSubring)

theorem standardLubinTatePrimitivePointIntegerAction_hasEval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointIntegerAction hπ n u) :=
  standardLubinTateEndomorphismValue_hasEval hπ n
    (u : F.valuationSubring)

@[simp]
theorem standardLubinTatePrimitivePointIntegerAction_one
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitivePointIntegerAction hπ n 1 =
      standardLubinTatePrimitivePointInteger hπ n := by
  simp [standardLubinTatePrimitivePointIntegerAction]

theorem standardLubinTatePrimitivePointIntegerAction_mul
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n (u * w) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n w)
        (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n w)
        (u : F.valuationSubring) := by
  simpa [standardLubinTatePrimitivePointIntegerAction] using
    standardLubinTateEndomorphismValue_mul hπ n
      (u : F.valuationSubring) (w : F.valuationSubring)

theorem standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n a = 0 ↔
      a ∈ F.toCompleteDVF.maximalIdeal ^ (n + 1) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let hlambda := standardLubinTatePrimitivePointInteger_hasEval hπ n
  constructor
  · intro haZero
    by_cases ha : a = 0
    · subst a
      exact (F.toCompleteDVF.maximalIdeal ^ (n + 1)).zero_mem
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨r, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπirr
    let z :=
      standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
        (π ^ r)
    let hz : PowerSeries.HasEval z :=
      standardLubinTateEndomorphismEvalAt_hasEval hπ n
        lambda hlambda (π ^ r)
    have huzero :
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) = 0 := by
      calc
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) =
            standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) * π ^ r) := by
          exact
            (standardLubinTateEndomorphismEvalAt_mul hπ n
              lambda hlambda (u : F.valuationSubring) (π ^ r)).symm
        _ = standardLubinTateEndomorphismValue hπ n a := by
          rw [hu]
        _ = 0 := haZero
    have hzZero : z = 0 := by
      apply
        standardLubinTateEndomorphismEvalAt_unit_injective
          hπ n u hz PowerSeries.HasEval.zero
      rw [huzero,
        standardLubinTateEndomorphismEvalAt_zero_point]
    have hnr : n + 1 ≤ r := by
      by_contra hnot
      have hrn : r ≤ n := by omega
      have hne :=
        standardLubinTatePrimitivePointInteger_iterate_ne_zero_of_le
          hπ n hrn
      apply hne
      change
        Polynomial.eval₂
            (standardLubinTateLevelCoefficientHom hπ n) lambda
            (standardLubinTatePolynomialIterate F π r) = 0
      calc
        _ =
            standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
              (π ^ r) :=
          (standardLubinTateEndomorphismEvalAt_uniformizer_pow
            hπ n lambda hlambda r).symm
        _ = 0 := by simpa [z] using hzZero
    rw [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [hu]
    rcases pow_dvd_pow π hnr with ⟨c, hc⟩
    refine ⟨(u : F.valuationSubring) * c, ?_⟩
    rw [hc]
    ring
  · intro ha
    rw [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨d, hd⟩
    have ha' : a = d * π ^ (n + 1) := by
      rw [hd, mul_comm]
    have hkill :
        standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)) =
          0 := by
      rw [standardLubinTateEndomorphismValue,
        standardLubinTateEndomorphismEvalAt_uniformizer_pow]
      simpa [standardLubinTateLevelCoefficientHom] using
        standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero
          hπ n
    calc
      standardLubinTateEndomorphismValue hπ n a =
          standardLubinTateEndomorphismValue hπ n
            (d * π ^ (n + 1)) := by rw [ha']
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTateEndomorphismValue hπ n
              (π ^ (n + 1)))
            (standardLubinTateEndomorphismValue_hasEval hπ n
              (π ^ (n + 1))) d :=
        standardLubinTateEndomorphismValue_mul hπ n d
          (π ^ (n + 1))
      _ =
          standardLubinTateEndomorphismEvalAt hπ n 0
            PowerSeries.HasEval.zero d := by
        apply
          standardLubinTateEndomorphismEvalAt_eq_of_point_eq
            hπ n
        exact hkill
      _ = 0 :=
        standardLubinTateEndomorphismEvalAt_zero_point hπ n d

theorem
    standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointInteger hπ n ↔
      u ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
  constructor
  · intro hu
    apply
      (standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
        hπ n ((u : F.valuationSubring) - 1)).mp
    have huone :
        standardLubinTateEndomorphismValue hπ n
            (u : F.valuationSubring) =
          standardLubinTateEndomorphismValue hπ n 1 := by
      calc
        standardLubinTateEndomorphismValue hπ n
            (u : F.valuationSubring) =
            standardLubinTatePrimitivePointIntegerAction hπ n u :=
          rfl
        _ = standardLubinTatePrimitivePointInteger hπ n := hu
        _ = standardLubinTateEndomorphismValue hπ n 1 :=
          (standardLubinTateEndomorphismValue_one hπ n).symm
    calc
      standardLubinTateEndomorphismValue hπ n
          ((u : F.valuationSubring) - 1) =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n
              (u : F.valuationSubring))
            (standardLubinTateEndomorphismValue hπ n (-1)) := by
              simpa [sub_eq_add_neg] using
                standardLubinTateEndomorphismValue_add hπ n
                  (u : F.valuationSubring) (-1)
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n (-1)) := by
              rw [huone]
      _ = standardLubinTateEndomorphismValue hπ n (1 + (-1)) :=
        (standardLubinTateEndomorphismValue_add hπ n 1 (-1)).symm
      _ = 0 := by simp
  · intro hu
    have hzero :
        standardLubinTateEndomorphismValue hπ n
            ((u : F.valuationSubring) - 1) = 0 :=
      (standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
        hπ n ((u : F.valuationSubring) - 1)).2 hu
    change
      standardLubinTateEndomorphismValue hπ n
          (u : F.valuationSubring) =
        standardLubinTatePrimitivePointInteger hπ n
    calc
      standardLubinTateEndomorphismValue hπ n
          (u : F.valuationSubring) =
          standardLubinTateEndomorphismValue hπ n
            (1 + ((u : F.valuationSubring) - 1)) := by
              congr 1
              ring
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) - 1)) :=
        standardLubinTateEndomorphismValue_add hπ n 1
          ((u : F.valuationSubring) - 1)
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n 0) := by
              rw [hzero, standardLubinTateEndomorphismValue_zero]
      _ = standardLubinTateEndomorphismValue hπ n (1 + 0) :=
        (standardLubinTateEndomorphismValue_add hπ n 1 0).symm
      _ = standardLubinTatePrimitivePointInteger hπ n := by simp

theorem
    standardLubinTatePrimitivePointIntegerAction_eq_iff_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w ↔
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  constructor
  · intro huw
    apply
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n (u / w)).mp
    calc
      standardLubinTatePrimitivePointIntegerAction hπ n (u / w) =
          standardLubinTatePrimitivePointIntegerAction hπ n
            (w⁻¹ * u) := by
              congr 1
              simp [div_eq_mul_inv, mul_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n u)
            (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u)
            ((w⁻¹ : F.valuationSubringˣ) : F.valuationSubring) :=
        standardLubinTatePrimitivePointIntegerAction_mul hπ n w⁻¹ u
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n w)
            (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n w)
            ((w⁻¹ : F.valuationSubringˣ) : F.valuationSubring) := by
              apply
                standardLubinTateEndomorphismEvalAt_eq_of_point_eq
                  hπ n
              exact huw
      _ =
          standardLubinTatePrimitivePointIntegerAction hπ n (w⁻¹ * w) :=
        (standardLubinTatePrimitivePointIntegerAction_mul
          hπ n w⁻¹ w).symm
      _ = standardLubinTatePrimitivePointInteger hπ n := by simp
  · intro huw
    have hfixed :=
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n (u / w)).2 huw
    calc
      standardLubinTatePrimitivePointIntegerAction hπ n u =
          standardLubinTatePrimitivePointIntegerAction hπ n
            (w * (u / w)) := by
              congr 1
              simp [div_eq_mul_inv, mul_left_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n (u / w))
            (standardLubinTatePrimitivePointIntegerAction_hasEval
              hπ n (u / w))
            (w : F.valuationSubring) :=
        standardLubinTatePrimitivePointIntegerAction_mul hπ n w (u / w)
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointInteger hπ n)
            (standardLubinTatePrimitivePointInteger_hasEval hπ n)
            (w : F.valuationSubring) := by
              apply
                standardLubinTateEndomorphismEvalAt_eq_of_point_eq
                  hπ n
              exact hfixed
      _ = standardLubinTatePrimitivePointIntegerAction hπ n w := rfl

noncomputable def standardLubinTatePrimitiveLevelAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    standardLubinTateLevelField hπ n :=
  (standardLubinTatePrimitivePointIntegerAction hπ n u).val

noncomputable def standardLubinTateLevelIntegerToSeparableClosure
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      SeparableClosure K :=
  (standardLubinTateLevelField hπ n).val.toRingHom.comp
    (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring.subtype

theorem standardLubinTateLevelIntegerToSeparableClosure_injective
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Function.Injective
      (standardLubinTateLevelIntegerToSeparableClosure hπ n) := by
  intro x y hxy
  change
    (standardLubinTateLevelField hπ n).val
        x.val =
      (standardLubinTateLevelField hπ n).val
        y.val at hxy
  apply Subtype.ext
  exact (standardLubinTateLevelField hπ n).val.injective hxy

theorem standardLubinTateLevelIntegerToSeparableClosure_comp_coefficientHom
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelIntegerToSeparableClosure hπ n).comp
        (standardLubinTateLevelCoefficientHom hπ n) =
      (algebraMap K (SeparableClosure K)).comp
        (algebraMap F.valuationSubring K) := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  change
    ((standardLubinTateLevelField hπ n).val
      ((standardLubinTateLevelCoefficientHom hπ n) a :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring).val) =
      algebraMap K (SeparableClosure K)
        (algebraMap F.valuationSubring K a)
  rw [standardLubinTateLevelCoefficientHom_apply]
  exact (standardLubinTateLevelField hπ n).val.commutes
    (algebraMap F.valuationSubring K a)

noncomputable def standardLubinTatePrimitiveRootAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    SeparableClosure K :=
  standardLubinTateLevelIntegerToSeparableClosure hπ n
    (standardLubinTatePrimitivePointIntegerAction hπ n u)

@[simp]
theorem standardLubinTatePrimitiveLevelAction_coe
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    ((standardLubinTatePrimitiveLevelAction hπ n u :
        standardLubinTateLevelField hπ n) : SeparableClosure K) =
      standardLubinTatePrimitiveRootAction hπ n u :=
  rfl

@[simp]
theorem standardLubinTatePrimitiveRootAction_one
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitiveRootAction hπ n 1 =
      chosenStandardLubinTatePrimitiveRoot hπ n := by
  change
    standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n 1) =
      chosenStandardLubinTatePrimitiveRoot hπ n
  rw [standardLubinTatePrimitivePointIntegerAction_one]
  change
    ((standardLubinTatePrimitivePointInteger hπ n).val : SeparableClosure K) =
      chosenStandardLubinTatePrimitiveRoot hπ n
  rw [standardLubinTatePrimitivePointInteger_coe]
  exact standardLubinTateLevelGenerator_coe hπ n

theorem standardLubinTatePrimitiveRootAction_eq_iff_integerAction_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitiveRootAction hπ n u =
        standardLubinTatePrimitiveRootAction hπ n w ↔
      standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w := by
  change
    standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n u) =
      standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n w) ↔
      standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w
  constructor
  · intro h
    exact
      (standardLubinTateLevelIntegerToSeparableClosure_injective hπ n) h
  · exact congrArg (standardLubinTateLevelIntegerToSeparableClosure hπ n)

theorem
    standardLubinTatePrimitiveRootAction_eq_iff_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitiveRootAction hπ n u =
        standardLubinTatePrimitiveRootAction hπ n w ↔
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  rw [standardLubinTatePrimitiveRootAction_eq_iff_integerAction_eq,
    standardLubinTatePrimitivePointIntegerAction_eq_iff_div_mem_higherPrincipalUnitGroup]

theorem
    standardLubinTatePrimitiveRootAction_eq_of_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    {u w : F.valuationSubringˣ}
    (huw :
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1)) :
    standardLubinTatePrimitiveRootAction hπ n u =
      standardLubinTatePrimitiveRootAction hπ n w :=
  (standardLubinTatePrimitiveRootAction_eq_iff_div_mem_higherPrincipalUnitGroup
    hπ n u w).2 huw

theorem standardLubinTatePrimitiveRootAction_isRoot
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (standardLubinTatePrimitiveRootAction hπ n u) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let hlambda : PowerSeries.HasEval lambda :=
    standardLubinTatePrimitivePointInteger_hasEval hπ n
  let y := standardLubinTatePrimitivePointIntegerAction hπ n u
  let hy : PowerSeries.HasEval y :=
    standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u
  have hkillLambda :
      standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)) = 0 := by
    rw [standardLubinTateEndomorphismValue,
      standardLubinTateEndomorphismEvalAt_uniformizer_pow]
    simpa [standardLubinTateLevelCoefficientHom] using
      standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero hπ n
  have hySucc :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePolynomialIterate F π (n + 1)) = 0 := by
    rw [← standardLubinTateEndomorphismEvalAt_uniformizer_pow
      hπ n y hy (n + 1)]
    calc
      standardLubinTateEndomorphismEvalAt hπ n y hy
          (π ^ (n + 1)) =
          standardLubinTateEndomorphismValue hπ n
            (π ^ (n + 1) * (u : F.valuationSubring)) := by
        simpa [y, standardLubinTatePrimitivePointIntegerAction] using
          (standardLubinTateEndomorphismValue_mul hπ n
            (π ^ (n + 1)) (u : F.valuationSubring)).symm
      _ =
          standardLubinTateEndomorphismValue hπ n
            ((u : F.valuationSubring) * π ^ (n + 1)) := by
        rw [mul_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)))
            (standardLubinTateEndomorphismValue_hasEval hπ n
              (π ^ (n + 1)))
            (u : F.valuationSubring) :=
        standardLubinTateEndomorphismValue_mul hπ n
          (u : F.valuationSubring) (π ^ (n + 1))
      _ =
          standardLubinTateEndomorphismEvalAt hπ n 0
            PowerSeries.HasEval.zero (u : F.valuationSubring) := by
        apply
          standardLubinTateEndomorphismEvalAt_eq_of_point_eq
            hπ n
        exact hkillLambda
      _ = 0 :=
        standardLubinTateEndomorphismEvalAt_zero_point hπ n
          (u : F.valuationSubring)
  have hyN :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePolynomialIterate F π n) ≠ 0 := by
    intro hyNZero
    have hyEvalZero :
        standardLubinTateEndomorphismEvalAt hπ n y hy (π ^ n) = 0 := by
      rw [standardLubinTateEndomorphismEvalAt_uniformizer_pow]
      exact hyNZero
    let z := standardLubinTateEndomorphismValue hπ n (π ^ n)
    let hz : PowerSeries.HasEval z :=
      standardLubinTateEndomorphismValue_hasEval hπ n (π ^ n)
    have huzero :
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) = 0 := by
      calc
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) =
            standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) * π ^ n) := by
          simpa [z] using
            (standardLubinTateEndomorphismValue_mul hπ n
              (u : F.valuationSubring) (π ^ n)).symm
        _ =
            standardLubinTateEndomorphismValue hπ n
              (π ^ n * (u : F.valuationSubring)) := by
          rw [mul_comm]
        _ =
            standardLubinTateEndomorphismEvalAt hπ n y hy (π ^ n) := by
          simpa [y, standardLubinTatePrimitivePointIntegerAction] using
            standardLubinTateEndomorphismValue_mul hπ n
              (π ^ n) (u : F.valuationSubring)
        _ = 0 := hyEvalZero
    have hzZero : z = 0 := by
      apply
        standardLubinTateEndomorphismEvalAt_unit_injective
          hπ n u hz PowerSeries.HasEval.zero
      rw [huzero,
        standardLubinTateEndomorphismEvalAt_zero_point]
    have hne :=
      standardLubinTatePrimitivePointInteger_iterate_ne_zero_of_le
        hπ n (show n ≤ n from le_rfl)
    apply hne
    change
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) lambda
          (standardLubinTatePolynomialIterate F π n) = 0
    calc
      _ =
          standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
            (π ^ n) :=
        (standardLubinTateEndomorphismEvalAt_uniformizer_pow
          hπ n lambda hlambda n).symm
      _ = standardLubinTateEndomorphismValue hπ n (π ^ n) := rfl
      _ = 0 := by simpa [z] using hzZero
  have hfactor :=
    congrArg
      (Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) y)
      (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [hySucc, Polynomial.eval₂_mul] at hfactor
  have hprimitive :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePrimitivePolynomial F π n) = 0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left hyN
  have hprimitiveMap :=
    congrArg (standardLubinTateLevelIntegerToSeparableClosure hπ n)
      hprimitive
  rw [map_zero, Polynomial.hom_eval₂,
    standardLubinTateLevelIntegerToSeparableClosure_comp_coefficientHom]
      at hprimitiveMap
  simpa [Polynomial.IsRoot,
    standardLubinTatePrimitivePolynomialOverField,
    standardLubinTatePrimitiveRootAction,
    Polynomial.eval_map, Polynomial.eval₂_map, y] using hprimitiveMap

end AnalyticAction

end LubinTate

end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
section
noncomputable section

namespace LocalFieldTheory

open scoped NNReal ValuativeRel

noncomputable abbrev localFieldNontriviallyNormedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : NontriviallyNormedField K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  exact Valued.toNontriviallyNormedField
    (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

theorem localFieldIsUltrametricDist
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField K :=
      localFieldNontriviallyNormedField K
    IsUltrametricDist K := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  infer_instance

noncomputable abbrev finiteExtensionSpectralNormedField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : NontriviallyNormedField L := by
  letI : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  letI : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact spectralNorm.nontriviallyNormedField K L

theorem finiteExtensionSpectralCompleteSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    CompleteSpace L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact spectralNorm.completeSpace K L

theorem finiteExtensionSpectralLocallyCompactSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    LocallyCompactSpace L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (V : Type) [nV : NontriviallyNormedField V]
        [spaceKV : NormedSpace K V] [FiniteDimensional K V] =>
      LocallyCompactSpace.of_finiteDimensional_of_complete K V)
      L (nV := finiteExtensionSpectralNormedField K L)
      (spaceKV := spectralNorm.normedSpace K L)

theorem finiteExtensionSpectralIsUltrametricDist
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    IsUltrametricDist L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (F : Type) [nF : NormedField F]
        (h : IsNonarchimedean (norm : F → ℝ)) =>
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm h)
      L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (isNonarchimedean_spectralNorm (K := K) (L := L))

noncomputable abbrev finiteExtensionSpectralValuativeRel
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    ValuativeRel L := by
  letI hUltra := finiteExtensionSpectralIsUltrametricDist K L
  exact ValuativeRel.ofValuation
    (NormedField.valuation (K := L)
      (hK := (finiteExtensionSpectralNormedField K L).toNormedField))

theorem finiteExtensionSpectralIsNonarchimedeanLocalField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    IsNonarchimedeanLocalField L := by
  exact
    (fun (F : Type) [nF : NontriviallyNormedField F] [hUltra : IsUltrametricDist F]
        [hCompact : LocallyCompactSpace F] =>
      letI : Valued F ℝ≥0 := NormedField.toValued
      let vL : Valuation F ℝ≥0 := Valued.v
      letI : ValuativeRel F := ValuativeRel.ofValuation vL
      letI : vL.Compatible := Valuation.Compatible.ofValuation vL
      letI : ValuativeRel.IsNontrivial F :=
        (ValuativeRel.isNontrivial_iff_isNontrivial vL).2
          (inferInstanceAs (NormedField.valuation (K := F)).IsNontrivial)
      letI : IsValuativeTopology F :=
        isValuativeTopology_of_valued_ofValuation F ℝ≥0
      show IsNonarchimedeanLocalField F from
        { toIsValuativeTopology := inferInstance
          toLocallyCompactSpace := hCompact
          toIsNontrivial := inferInstance })
      L (nF := finiteExtensionSpectralNormedField K L)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (hCompact := finiteExtensionSpectralLocallyCompactSpace K L)

theorem finiteExtensionSpectralValuation_hasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L) := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  have hL :=
    (fun (F : Type) [nF : NormedField F] [hUltra : IsUltrametricDist F]
        (y : F) =>
      let v : Valuation F ℝ≥0 := NormedField.valuation (K := F)
      letI : ValuativeRel F := ValuativeRel.ofValuation v
      letI : v.Compatible := Valuation.Compatible.ofValuation v
      (Valuation.vle_one_iff (ValuativeRel.valuation F) (x := y)).symm.trans
        (Valuation.vle_one_iff v (x := y)))
      L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (algebraMap K L x)
  refine hL.trans ?_
  change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [spectralNorm_extends (K := K) (L := L) x]
  exact Valued.toNormedField.norm_le_one_iff
    (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

noncomputable abbrev finiteExtensionSpectralNormedAlgebra
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    NormedAlgebra E L := by
  letI : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  letI : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (F : Type) [nF : NormedField F] [aKF : NormedAlgebra K F]
        [Algebra F L] [IsScalarTower K F L] =>
      spectralNorm.normedAlgebra' (K := K) F L)
      E (nF := (finiteExtensionSpectralNormedField K E).toNormedField)
      (aKF := spectralNorm.normedAlgebra K E)

theorem finiteExtensionSpectralValuation_hasExtension_of_tower
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel E :=
      finiteExtensionSpectralValuativeRel K E
    letI : ValuativeRel L :=
      finiteExtensionSpectralValuativeRel K L
    Valuation.HasExtension (ValuativeRel.valuation E)
      (ValuativeRel.valuation L) := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  have hCompare :=
    (fun (F : Type) [nF : NormedField F] [hUltra : IsUltrametricDist F]
        (y : F) =>
      let v : Valuation F ℝ≥0 := NormedField.valuation (K := F)
      letI : ValuativeRel F := ValuativeRel.ofValuation v
      letI : v.Compatible := Valuation.Compatible.ofValuation v
      (Valuation.vle_one_iff (ValuativeRel.valuation F) (x := y)).symm.trans
        (Valuation.vle_one_iff v (x := y)))
  have hL :=
    hCompare L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (algebraMap E L x)
  have hE :=
    hCompare E (nF := (finiteExtensionSpectralNormedField K E).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K E) x
  refine hL.trans (Iff.trans ?_ hE.symm)
  change spectralNorm K L (algebraMap E L x) ≤ 1 ↔
    spectralNorm K E x ≤ 1
  rw [(spectralNorm.eq_of_tower (K := K) (E := E) (L := L) x).symm]

end LocalFieldTheory
end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
section
noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

noncomputable def localIntegerValuation :
    Valuation K (WithZero (Multiplicative ℤ)) :=
  Valuation.map
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
    (ValuativeRel.valuation K)

@[simp]
theorem localIntegerValuation_apply (x : K) :
    localIntegerValuation K x =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x) :=
  rfl

theorem localCompleteDVF_valuation_eq :
    (localCompleteDVF K).valuation = ValuativeRel.valuation K := by
  unfold localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

theorem integerRing_moduleFinite_of_finite_separable
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    Module.Finite
      (ValuativeRel.valuation K).integer
      (ValuativeRel.valuation L).integer := by
  let :
      (localCompleteDVF K).valuation.HasExtension
        (localCompleteDVF L).valuation :=
    localCompleteDVFValuation_hasExtension K L
  let :
      IsScalarTower (localCompleteDVF K).valuationSubring
        (localCompleteDVF L).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  let :
      Module.Finite (localCompleteDVF K).valuationSubring
        (localCompleteDVF L).valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      (localCompleteDVF K) (localCompleteDVF L)
  have hK :
      (ValuativeRel.valuation K).integer =
        ((localCompleteDVF K).valuation.valuationSubring).toSubring := by
    ext x
    change
      (ValuativeRel.valuation K) x ≤ 1 ↔
        (localCompleteDVF K).valuation x ≤ 1
    rw [localCompleteDVF_valuation_eq]
    rfl
  have hL :
      (ValuativeRel.valuation L).integer =
        ((localCompleteDVF L).valuation.valuationSubring).toSubring := by
    ext x
    change
      (ValuativeRel.valuation L) x ≤ 1 ↔
        (localCompleteDVF L).valuation x ≤ 1
    rw [localCompleteDVF_valuation_eq]
    rfl
  let eK :
      (localCompleteDVF K).valuationSubring ≃+*
        (ValuativeRel.valuation K).integer :=
    RingEquiv.subringCongr hK.symm
  let eL :
      (localCompleteDVF L).valuationSubring ≃+*
        (ValuativeRel.valuation L).integer :=
    RingEquiv.subringCongr hL.symm
  refine Module.Finite.of_equiv_equiv eK eL ?_
  ext x
  rfl

theorem localIntegerValuation_valuationSubring_eq :
    (localIntegerValuation K).valuationSubring =
      (localCompleteDVF K).valuation.valuationSubring := by
  rw [localCompleteDVF_valuation_eq]
  ext x
  change
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
  simpa only [map_one] using
    (map_le_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (a := ValuativeRel.valuation K x) (b := 1))

theorem localIntegerValuation_surjective :
    Function.Surjective (localIntegerValuation K) := by
  intro gamma
  obtain ⟨x, hx⟩ :=
    ValuativeRel.valuation_surjective
      ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm gamma)
  refine ⟨x, ?_⟩
  simp [localIntegerValuation, hx]

noncomputable def localIntegerValuationSubringEquiv :
    (localIntegerValuation K).valuationSubring ≃+*
      (localCompleteDVF K).valuationSubring where
  toFun := fun x => ⟨x, by
    change (localCompleteDVF K).valuation (x : K) ≤ 1
    rw [localCompleteDVF_valuation_eq]
    have hx :
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
            (ValuativeRel.valuation K (x : K)) ≤
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K 1 := by
      have hxmem := x.property
      change localIntegerValuation K (x : K) ≤ 1 at hxmem
      rw [localIntegerValuation_apply] at hxmem
      simpa only [map_one] using hxmem
    exact
      (map_le_map_iff
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).mp hx⟩
  invFun := fun x => ⟨x, by
    have hx : ValuativeRel.valuation K (x : K) ≤ 1 := by
      have hxmem := x.property
      change (localCompleteDVF K).valuation (x : K) ≤ 1 at hxmem
      rw [localCompleteDVF_valuation_eq] at hxmem
      exact hxmem
    change
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K (x : K)) ≤ 1
    simpa only [localIntegerValuation, Valuation.map_apply,
      map_one] using
      (map_le_map_iff
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).mpr hx⟩
  left_inv := fun x => by ext; rfl
  right_inv := fun x => by ext; rfl
  map_mul' := fun x y => by ext; rfl
  map_add' := fun x y => by ext; rfl

@[simp]
theorem localIntegerValuationSubringEquiv_apply_coe
    (x : (localIntegerValuation K).valuationSubring) :
    ((localIntegerValuationSubringEquiv K x :
      (localCompleteDVF K).valuationSubring) : K) = x := by
  rfl

theorem localIntegerValuationSubringEquiv_mem_maximalIdeal_iff
    (x : (localIntegerValuation K).valuationSubring) :
    localIntegerValuationSubringEquiv K x ∈
        IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal
        (localIntegerValuation K).valuationSubring := by
  rw [Valuation.mem_maximalIdeal_iff,
    Valuation.mem_maximalIdeal_iff]
  change
    ValuativeRel.valuation K (x : K) < 1 ↔
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K (x : K)) < 1
  simpa only [map_one] using
    (map_lt_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (a := ValuativeRel.valuation K (x : K)) (b := 1)).symm

@[simp]
theorem localIntegerValuationSubringEquiv_map_maximalIdeal :
    (IsLocalRing.maximalIdeal
        (localIntegerValuation K).valuationSubring).map
      (localIntegerValuationSubringEquiv K :
        (localIntegerValuation K).valuationSubring →+*
          (localCompleteDVF K).valuationSubring) =
      IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring := by
  let e := localIntegerValuationSubringEquiv K
  ext y
  rw [Ideal.mem_map_iff_of_surjective (e :
    (localIntegerValuation K).valuationSubring →+*
      (localCompleteDVF K).valuationSubring) e.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact
      (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K x).2 hx
  · intro hy
    refine ⟨e.symm y, ?_, by simp [e]⟩
    exact
      (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K
        (e.symm y)).1 (by simpa [e] using hy)

noncomputable instance localIntegerValuation_isCompleteDiscrete :
    ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (localIntegerValuation K) where
  isRankOneDiscrete := by
    let v := localIntegerValuation K
    have : v.IsNontrivial := by
      obtain ⟨x, hx⟩ :=
        localIntegerValuation_surjective K (WithZero.exp (-1 : ℤ))
      refine ⟨⟨x, ?_, ?_⟩⟩
      · rw [hx]
        simp
      · rw [hx]
        change WithZero.exp (-1 : ℤ) ≠ WithZero.exp (0 : ℤ)
        simp
    have : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
      Subgroup.isCyclic_of_le
        (show MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ ⊤ from le_top)
    exact Valuation.IsRankOneDiscrete.mk' v
  isAdicComplete := by
    let e := localIntegerValuationSubringEquiv K
    let : IsAdicComplete
        (IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring)
        (localCompleteDVF K).valuationSubring :=
      (localCompleteDVF K).isAdicComplete
    have hcomplete :
        IsAdicComplete
          ((IsLocalRing.maximalIdeal
            (localCompleteDVF K).valuationSubring).map
              (e.symm : (localCompleteDVF K).valuationSubring →+*
                (localIntegerValuation K).valuationSubring))
          (localIntegerValuation K).valuationSubring :=
      ValuationTheory.DiscreteValuationField.isAdicComplete_map_ringEquiv
        (I := IsLocalRing.maximalIdeal
          (localCompleteDVF K).valuationSubring) e.symm
    have hmap :
        (IsLocalRing.maximalIdeal
          (localCompleteDVF K).valuationSubring).map
            (e.symm : (localCompleteDVF K).valuationSubring →+*
              (localIntegerValuation K).valuationSubring) =
          IsLocalRing.maximalIdeal
            (localIntegerValuation K).valuationSubring := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective
        (e.symm : (localCompleteDVF K).valuationSubring →+*
          (localIntegerValuation K).valuationSubring) e.symm.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact
          (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K
            (e.symm y)).1 (by simpa [e] using hy)
      · intro hx
        refine ⟨e x, ?_, by simp [e]⟩
        exact
          (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K x).2 hx
    simpa [hmap] using hcomplete

noncomputable instance localIntegerValuation_residueFinite :
    Finite
      (IsLocalRing.ResidueField
        (localIntegerValuation K).valuationSubring) := by
  have hfinite : Finite (localCompleteDVF K).residueField := by
    change Finite 𝓀[K]
    infer_instance
  let e := localIntegerValuationSubringEquiv K
  exact Finite.of_equiv (localCompleteDVF K).residueField
    (IsLocalRing.ResidueField.mapEquiv e).symm.toEquiv

end LocalFieldTheory

end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameters
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF

variable {K : Type u} [Field K]

def standardLubinTateUnitParameter
    (F : LocalField.{u, v} K) (n : ℕ) : Type u :=
  F.valuationSubringˣ ⧸
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)

instance standardLubinTateUnitParameter_commGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    CommGroup (standardLubinTateUnitParameter F n) := by
  change CommGroup
    (F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))
  infer_instance

def standardLubinTateUnitParameterClass
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.valuationSubringˣ →* standardLubinTateUnitParameter F n :=
  QuotientGroup.mk'
    (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))

noncomputable instance standardLubinTateUnitParameter_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (standardLubinTateUnitParameter F n) := by
  change Finite
    (F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))
  exact
    higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
      F.toCompleteDVF (n + 1)

noncomputable def standardLubinTateUnitParameterChosenRepresentative
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : standardLubinTateUnitParameter F n) :
    F.valuationSubringˣ :=
  Classical.choose
    (QuotientGroup.mk'_surjective
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a)

@[simp]
theorem standardLubinTateUnitParameterChosenRepresentative_spec
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterClass F n
        (standardLubinTateUnitParameterChosenRepresentative F n a) = a :=
  Classical.choose_spec
    (QuotientGroup.mk'_surjective
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a)

theorem standardLubinTateUnitParameterClass_eq_iff_div_mem
    (F : LocalField.{u, v} K) (n : ℕ)
    (a b : F.valuationSubringˣ) :
    standardLubinTateUnitParameterClass F n a =
        standardLubinTateUnitParameterClass F n b ↔
      a / b ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) := by
  change
    QuotientGroup.mk'
        (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a =
      QuotientGroup.mk'
        (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) b ↔
      _
  exact QuotientGroup.eq_iff_div_mem

theorem standardLubinTateUnitParameter_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (standardLubinTateUnitParameter F n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  let D := F.toCompleteDVF
  let U := CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration D
  let Q :=
    F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup D (n + 1)
  let H : Subgroup Q :=
    U.principalUnitSubgroupClassInQuotient 1 (n + 1)
  have hlevel : 1 ≤ n + 1 := by omega
  obtain ⟨π, hπ⟩ := F.exists_uniformizer
  have hquotient :
      Nat.card (Q ⧸ H) = Nat.card F.residueField - 1 := by
    calc
      Nat.card (Q ⧸ H) =
          Nat.card
            (F.valuationSubringˣ ⧸
              CompleteDVF.higherPrincipalUnitGroup D 1) := by
        exact Nat.card_congr
          (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe
            hlevel).toEquiv
      _ = Nat.card F.residueFieldˣ := by
        exact Nat.card_congr
          (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits D).toEquiv
      _ = Nat.card F.residueField - 1 := Nat.card_units F.residueField
  have hsubquotient :
      Nat.card H = Nat.card F.residueField ^ n := by
    calc
      Nat.card H =
          Nat.card (U.principalUnitSubquotient 1 (n + 1)) := by
        exact
          (Nat.card_congr
            (U.principalUnitSubquotientEquivClassInQuotientOfLe
              hlevel).toEquiv).symm
      _ =
          Nat.card
            (CompleteDVF.higherPrincipalUnitGroup D 1 ⧸
              (CompleteDVF.higherPrincipalUnitGroup D (n + 1)).subgroupOf
                (CompleteDVF.higherPrincipalUnitGroup D 1)) := by
        exact Nat.card_congr
          (U.principalUnitSubquotientConcreteEquiv 1 (n + 1)).toEquiv
      _ = Nat.card F.residueField ^ n := by
        simpa [D] using
          (higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
            D hπ hlevel)
  change Nat.card Q =
    (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H,
    hquotient, hsubquotient]

noncomputable def standardLubinTateUnitParameterRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    SeparableClosure K :=
  standardLubinTatePrimitiveRootAction hπ n
    (standardLubinTateUnitParameterChosenRepresentative F n a)

theorem standardLubinTateUnitParameterRoot_eq_action_of_class_eq
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n)
    (u : F.valuationSubringˣ)
    (hu : standardLubinTateUnitParameterClass F n u = a) :
    standardLubinTateUnitParameterRoot F hπ n a =
      standardLubinTatePrimitiveRootAction hπ n u := by
  apply
    standardLubinTatePrimitiveRootAction_eq_of_div_mem_higherPrincipalUnitGroup
      hπ n
  exact
    (standardLubinTateUnitParameterClass_eq_iff_div_mem F n
      (standardLubinTateUnitParameterChosenRepresentative F n a) u).mp
        ((standardLubinTateUnitParameterChosenRepresentative_spec F n a).trans
          hu.symm)

@[simp]
theorem standardLubinTateUnitParameterRoot_class
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (u : F.valuationSubringˣ) :
    standardLubinTateUnitParameterRoot F hπ n
        (standardLubinTateUnitParameterClass F n u) =
      standardLubinTatePrimitiveRootAction hπ n u :=
  standardLubinTateUnitParameterRoot_eq_action_of_class_eq
    F hπ n _ u rfl

theorem standardLubinTateUnitParameterRoot_isRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (standardLubinTateUnitParameterRoot F hπ n a) := by
  simpa [standardLubinTateUnitParameterRoot] using
    standardLubinTatePrimitiveRootAction_isRoot hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)

end LubinTate

end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
section
noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

universe u

def fieldPrincipalUnits
    (K : Type u) [Field K] [ValuativeRel K] (n : ℕ) : Subgroup Kˣ :=
  (principalUnits K n).map (integerUnitsToFieldUnits K)

def uniformizerPrincipalSubgroup
    (K : Type u) [Field K] [ValuativeRel K]
    (ϖ : Kˣ) (d n : ℕ) : Subgroup Kˣ :=
  Subgroup.zpowers (ϖ ^ d) ⊔ fieldPrincipalUnits K n

theorem exists_fieldPrincipalUnits_le_of_isOpen
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) (hH : IsOpen (H : Set Kˣ)) :
    ∃ n : ℕ, 1 ≤ n ∧ fieldPrincipalUnits K n ≤ H := by
  rcases Units.isEmbedding_val₀.isOpen_iff.mp hH with
    ⟨V : Set K, hVopen, hV⟩
  have hOneV : (1 : K) ∈ V := by
    have hOneH : (1 : Kˣ) ∈ H := H.one_mem
    have hOnePre : (1 : Kˣ) ∈ Units.val ⁻¹' V := hV.symm ▸ hOneH
    exact hOnePre
  let s : Set 𝒪[K] := {a | (((a : 𝒪[K]) : K) + 1) ∈ V}
  have hs : s ∈ nhds (0 : 𝒪[K]) := by
    have hsOpen : IsOpen s := by
      exact hVopen.preimage (continuous_subtype_val.add continuous_const)
    apply hsOpen.mem_nhds
    simpa [s] using hOneV
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_subset_nhds_zero K s hs
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  rintro x ⟨u, hu, rfl⟩
  have huPowSucc :
      (((u : 𝒪[K]ˣ) : 𝒪[K]) - 1) ∈
        (𝓂[K] ^ (N + 1) : Ideal 𝒪[K]) :=
    (mem_principalUnits_iff K u (N + 1)).1 hu
  have huPow :
      (((u : 𝒪[K]ˣ) : 𝒪[K]) - 1) ∈
        (𝓂[K] ^ N : Ideal 𝒪[K]) :=
    Ideal.pow_le_pow_right (Nat.le_succ N) huPowSucc
  have huV : (((u : 𝒪[K]ˣ) : 𝒪[K]) : K) ∈ V := by
    have hus := hN huPow
    change (((((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 : 𝒪[K]) : K) + 1) ∈ V at hus
    simpa using hus
  have huPre : integerUnitsToFieldUnits K u ∈ Units.val ⁻¹' V := huV
  have huH : integerUnitsToFieldUnits K u ∈ (H : Set Kˣ) := by
    rw [← hV]
    exact huPre
  exact huH

theorem exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex] (hH : IsOpen (H : Set Kˣ)) :
    ∃ (ϖ : Kˣ) (d n : ℕ),
      v K (Additive.ofMul ϖ) = 1 ∧
      0 < d ∧ 1 ≤ n ∧
      uniformizerPrincipalSubgroup K ϖ d n ≤ H := by
  obtain ⟨ϖ, hϖ⟩ := v_uniformiser K
  obtain ⟨n, hn, hUn⟩ :=
    exists_fieldPrincipalUnits_le_of_isOpen K H hH
  have hd : 0 < H.index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨ϖ, H.index, n, hϖ, hd, hn, ?_⟩
  apply sup_le
  · exact (Subgroup.zpowers_le).2 (H.pow_index_mem ϖ)
  · exact hUn

end LocalFieldTheory

end
end

