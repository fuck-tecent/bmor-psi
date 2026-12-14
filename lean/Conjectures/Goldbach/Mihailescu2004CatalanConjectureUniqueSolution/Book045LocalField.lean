import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book038LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book039LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book040LocalClassFieldTheory

-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Main
section
namespace LocalClassFieldTheory
open CyclicCohomology

open LocalFieldTheory

noncomputable section

open scoped ValuativeRel
open IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]

theorem exists_localIntegerUnitsHerbrandDefinedAndEqOne
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ hU : HerbrandQuotientDefined (Gal(L / K)) 𝒪[L]ˣ g,
      @herbrandQuotient (Gal(L / K)) 𝒪[L]ˣ _ _ _
        (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
        g hU.1 hU.2 = 1 := by
  rcases exists_chosenNormalBasisPrincipalUnitSubgroup
      (K := K) (L := L) with ⟨cV, hcV⟩
  rcases exists_chosenNormalBasisPrincipalUnit_herbrand_subsingleton
      (K := K) (L := L) g hg with ⟨cH, hcH⟩
  rcases exists_integerUnits_herbrandQuotient_eq_one_of_large_chosenNormalBasisLevel
      (K := K) (L := L) with ⟨cU, hcU⟩
  let n : Nat := max cV (max cH cU)
  have hcVn : cV ≤ n := le_max_left cV (max cH cU)
  have hrest : max cH cU ≤ n := le_max_right cV (max cH cU)
  have hcHn : cH ≤ n := le_trans (le_max_left cH cU) hrest
  have hcUn : cU ≤ n := le_trans (le_max_right cH cU) hrest
  rcases hcV n hcVn with ⟨V, hV, _hVprincipal⟩
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L n V hV
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := chosenNormalBasisIntegerUnitsQuotMulDistribMulAction K L n V hV
  have hcoh := hcH n hcHn V hV
  rcases hcU n hcUn V hV g hg hcoh.1 hcoh.2 with ⟨hU, hUone⟩
  exact ⟨hU, hUone⟩

private theorem localIntegerUnitsHerbrandDefined
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    HerbrandQuotientDefined (Gal(L / K)) 𝒪[L]ˣ g :=
  Classical.choose (exists_localIntegerUnitsHerbrandDefinedAndEqOne K L g hg)

private theorem localIntegerUnitsHerbrandQuotient_eq_one
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    @herbrandQuotient (Gal(L / K)) 𝒪[L]ˣ _ _ _
      (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L) g
      (localIntegerUnitsHerbrandDefined K L g hg).1
      (localIntegerUnitsHerbrandDefined K L g hg).2 = 1 :=
  Classical.choose_spec (exists_localIntegerUnitsHerbrandDefinedAndEqOne K L g hg)

theorem localFieldUnitsTateH0FiniteOfGenerator
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    Finite (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) :=
  unitsTateH0FiniteOfIntegerUnitsHerbrand K L g hg
    (localIntegerUnitsHerbrandDefined K L g hg)

theorem localFieldUnits_tate_card_of_generator
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    letI := localFieldUnitsTateH0FiniteOfGenerator K L g hg
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) = Module.finrank K L ∧
      Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 := by
  exact fieldUnits_tate_card_of_integerUnits_herbrand_eq_one
    K L g hg (localIntegerUnitsHerbrandDefined K L g hg)
      (localIntegerUnitsHerbrandQuotient_eq_one K L g hg)

theorem localFieldUnitsTateH0FiniteOfIsCyclic
    [IsCyclic (Gal(L / K))] :
    Finite (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) := by
  obtain ⟨g, hg⟩ := (IsCyclic.exists_generator :
    ∃ g : Gal(L / K), ∀ sigma : Gal(L / K),
      sigma ∈ Subgroup.zpowers g)
  exact localFieldUnitsTateH0FiniteOfGenerator K L g hg

theorem localFieldUnits_tate_card_of_isCyclic [IsCyclic (Gal(L / K))] :
    letI := localFieldUnitsTateH0FiniteOfIsCyclic K L
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) = Module.finrank K L ∧
      Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 := by
  rcases (IsCyclic.exists_generator :
    ∃ g : Gal(L / K), ∀ sigma : Gal(L / K),
      sigma ∈ Subgroup.zpowers g) with ⟨g, hg⟩
  exact localFieldUnits_tate_card_of_generator K L g hg

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteExtensionClassFieldAxiom
section
namespace LocalClassFieldTheory

open LocalFieldTheory

open ValuationTheory

open CyclicCohomology

noncomputable section

open scoped NNReal ValuativeRel

structure UnitsTateCardinalityData
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] where

  finiteH0 : Finite (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0)

  cardH0 :
    letI := finiteH0
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) = Module.finrank K L

  cardHminusOne : Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1

theorem finiteExtensionUnits_tate_card_of_generator
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    UnitsTateCardinalityData K L := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation K (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

  let : NontriviallyNormedField L :=
    spectralNorm.nontriviallyNormedField K L
  let : NormedSpace K L := spectralNorm.normedSpace K L
  let : CompleteSpace L := spectralNorm.completeSpace K L
  let : LocallyCompactSpace L :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K L
  let : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  let : Valued L ℝ≥0 := NormedField.toValued
  let vL : Valuation L ℝ≥0 := Valued.v
  let : vL.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  let : vL.Compatible := Valuation.Compatible.ofValuation vL
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  let : IsValuativeTopology L :=
    isValuativeTopology_of_valued_ofValuation L ℝ≥0
  let : IsNonarchimedeanLocalField L :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  let : (ValuativeRel.valuation K).HasExtension
      (ValuativeRel.valuation L) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [← (ValuativeRel.valuation L).vle_one_iff, vL.vle_one_iff]
    change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [spectralNorm_extends]
    exact Valued.toNormedField.norm_le_one_iff

  let : Algebra.IsIntegral
      (ValuativeRel.valuation K).valuationSubring
      (ValuativeRel.valuation L).valuationSubring := by
    change Algebra.IsIntegral 𝒪[K] 𝒪[L]
    refine ⟨?_⟩
    intro y
    apply IsIntegral.tower_bot
      (R := 𝒪[K]) (A := 𝒪[L]) (B := L)
      (Subring.subtype_injective (ValuativeRel.valuation L).integer)
    have hyv : vL (y : L) ≤ 1 := by
      apply (vL.vle_one_iff).1
      apply ((ValuativeRel.valuation L).vle_one_iff).2
      exact y.property
    have hynorm : ‖(y : L)‖ ≤ 1 := by
      have hynormNN : ‖(y : L)‖₊ ≤ 1 := by
        simpa [vL, NormedField.valuation_apply] using hyv
      exact_mod_cast hynormNN
    change spectralNorm K L (y : L) ≤ 1 at hynorm
    have hcoeffNorm :
        ∀ n : ℕ, ‖(minpoly K (y : L)).coeff n‖ ≤ 1 :=
      (spectralValue_le_one_iff
        (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))).1
        (by simpa [spectralNorm] using hynorm)
    have hcoeff :
        (↑(minpoly K (y : L)).coeffs : Set K) ⊆
          (ValuativeRel.valuation K).integer := by
      intro c hc
      obtain ⟨n, _hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact ((ValuativeRel.valuation K).mem_integer_iff _).2
        (Valued.toNormedField.norm_le_one_iff.mp (hcoeffNorm n))
    let p : Polynomial 𝒪[K] :=
      (minpoly K (y : L)).toSubring
        (ValuativeRel.valuation K).integer hcoeff
    refine ⟨p, ?_, ?_⟩
    · exact (Polynomial.monic_toSubring
        (minpoly K (y : L)) (ValuativeRel.valuation K).integer hcoeff).2
          (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))
    · have hmaproot :
          Polynomial.aeval (y : L)
            (p.map (algebraMap 𝒪[K] K)) = 0 := by
        dsimp only [p]
        rw [show algebraMap 𝒪[K] K =
          (ValuativeRel.valuation K).integer.subtype from rfl,
          Polynomial.map_toSubring]
        exact minpoly.aeval K (y : L)
      rwa [Polynomial.aeval_map_algebraMap K (y : L) p] at hmaproot
  let hIntegralClosure : IsIntegralClosure
      (ValuativeRel.valuation L).valuationSubring
      (ValuativeRel.valuation K).valuationSubring L :=
    DiscreteValuationField.Valuation.valuationSubring_isIntegralClosure_of_isIntegral
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)
  let : IsIntegralClosure 𝒪[L] 𝒪[K] L := by
    change IsIntegralClosure
      (ValuativeRel.valuation L).valuationSubring
      (ValuativeRel.valuation K).valuationSubring L
    exact hIntegralClosure
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    integerRing_moduleFinite_of_isIntegralClosure K L

  let : Finite (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) :=
    localFieldUnitsTateH0FiniteOfGenerator K L g hg
  have hcard := localFieldUnits_tate_card_of_generator K L g hg
  exact
    { finiteH0 := inferInstance
      cardH0 := hcard.1
      cardHminusOne := hcard.2 }

theorem finiteTowerUnits_tate_card_of_generator
    (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [FiniteDimensional k K]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (g : Gal(L / K))
    (hg : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    UnitsTateCardinalityData K L := by
  let : UniformSpace k := IsTopologicalAddGroup.rightUniformSpace k
  let : IsUniformAddGroup k := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation k (ValuativeRel.ValueGroupWithZero k)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := k) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField k :=
    Valued.toNontriviallyNormedField
      (L := k) (Γ₀ := ValuativeRel.ValueGroupWithZero k)

  let : NontriviallyNormedField K :=
    spectralNorm.nontriviallyNormedField k K
  let : NormedSpace k K := spectralNorm.normedSpace k K
  let : CompleteSpace K := spectralNorm.completeSpace k K
  let : LocallyCompactSpace K :=
    LocallyCompactSpace.of_finiteDimensional_of_complete k K
  let : IsUltrametricDist K :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := k) (L := K) (x - y) (y - z)⟩
  let : Valued K ℝ≥0 := NormedField.toValued
  let vK : Valuation K ℝ≥0 := Valued.v
  let : vK.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := K)).IsNontrivial)
  let : ValuativeRel K := ValuativeRel.ofValuation vK
  let : vK.Compatible := Valuation.Compatible.ofValuation vK
  let : ValuativeRel.IsNontrivial K :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vK).2 inferInstance
  let : IsValuativeTopology K :=
    isValuativeTopology_of_valued_ofValuation K ℝ≥0
  let : IsNonarchimedeanLocalField K :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  exact finiteExtensionUnits_tate_card_of_generator K L g hg

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.RangeRestrictedTopology
section
noncomputable section

universe u v

open Filter WithZero
open scoped NNReal Valued Filter WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace CompleteDVF

variable {K : Type u} [Field K]

noncomputable abbrev mrangeRestrictValued
    (F : CompleteDVF.{u, v} K) :
    Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
  Valued.mk' (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F)

noncomputable abbrev mrangeRestrictValued_rankOne
    (F : CompleteDVF.{u, v} K) :
    (@Valued.v K _
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) _
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)).RankOne := by
  change
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).RankOne
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_rankOne F

noncomputable abbrev mrangeRestrict_nontriviallyNormedField
    (F : CompleteDVF.{u, v} K) :
    NontriviallyNormedField K :=
  Valued.toNontriviallyNormedField
    (L := K)
    (Γ₀ := MonoidHom.mrange F.valuation.toMonoidWithZeroHom)
    (val := LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    (hv := mrangeRestrictValued_rankOne F)

theorem mrangeRestrict_exists_uniformizer_pow_lt_unit
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (gamma :
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom)ˣ) :
    ∃ N : ℕ,
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (((π ^ N : F.valuationSubring) : K)) < gamma := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  have hπ_ne :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (π : K) ≠ (0 : Γ) := by
    intro hzero
    exact hπ.val_ne_zero (by
      simpa [Γ, CompleteDVF.mrangeRestrict] using
        congrArg (fun z : Γ => (z : F.ValueGroup)) hzero)
  let delta : Γˣ := Units.mk0 ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (π : K)) hπ_ne
  have hdelta_lt_one : delta < (1 : Γˣ) := by
    rw [← Units.val_lt_val]
    change (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (π : K) < (1 : Γ)
    rw [← Subtype.coe_lt_coe]
    simpa [Γ, CompleteDVF.mrangeRestrict] using hπ.val_lt_one
  have : IsCyclic Γˣ := by
    simpa [Γ] using (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_units_isCyclic F)
  have : MulArchimedean Γˣ :=
    WithZeroValuation.isCyclic_mulArchimedean Γˣ
  have hdelta_inv : (1 : Γˣ) < delta⁻¹ :=
    one_lt_inv'.2 hdelta_lt_one
  obtain ⟨N, hN⟩ := exists_lt_pow hdelta_inv gamma⁻¹
  refine ⟨N, ?_⟩
  have hpow_lt : delta ^ N < gamma := by
    have hN' : gamma⁻¹ < (delta ^ N)⁻¹ := by
      simpa [inv_pow] using hN
    exact lt_of_inv_lt_inv hN'
  simpa [delta, Γ, Valuation.map_pow] using
    (show (((LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (π : K)) ^ N : Γ) < gamma from
      (Units.val_lt_val.2 hpow_lt))

theorem mem_subfield_of_mrangeRestrict_isClosed_of_forall_valuationSubring_smodEq
    (F : CompleteDVF.{u, v} K) (E : Subfield K)
    (hEclosed :
      letI :
          Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
      IsClosed (E : Set K))
    (b : F.valuationSubring)
    (happrox :
      ∀ N : ℕ,
        ∃ z : E,
          ∃ hz : (z : K) ∈ F.valuation.valuationSubring,
            (⟨(z : K), hz⟩ : F.valuationSubring) ≡ b
              [SMOD
                ((F.maximalIdeal ^ N) •
                  (⊤ : Submodule F.valuationSubring F.valuationSubring))]) :
    (b : K) ∈ E := by
  let :
      Valued K (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have hbClosure : (b : K) ∈ closure (E : Set K) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [Valued.mem_nhds] at hU
    rcases hU with ⟨gamma, hgamma⟩
    rcases F.exists_uniformizer with ⟨π, hπ⟩
    let gamma' :
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom)ˣ :=
      Units.map
        MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom gamma
    obtain ⟨N, hN⟩ :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_exists_uniformizer_pow_lt_unit F)
        hπ gamma'
    obtain ⟨z, hz, hzcongr⟩ := happrox N
    let zInt : F.valuationSubring := ⟨(z : K), hz⟩
    have hdiff_mem :
        zInt - b ∈ F.maximalIdeal ^ N := by
      have hsub := SModEq.sub_mem.mp hzcongr
      simpa [smul_eq_mul, Ideal.mul_top] using hsub
    have hdiff_le :
        F.valuation ((zInt - b : F.valuationSubring) : K) ≤
          F.valuation (((π ^ N : F.valuationSubring) : K)) := by
      exact
        (ValuationTheory.DiscreteValuationField.Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
          (val := F.valuation) hπ N (x := zInt - b)).1 hdiff_mem
    refine ⟨(z : K), ?_, z.2⟩
    apply hgamma
    have hdiff_le' :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) ((z : K) - (b : K)) ≤
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F) (((π ^ N : F.valuationSubring) : K)) := by
      rw [← Subtype.coe_le_coe]
      simpa [zInt] using hdiff_le
    change
      (Valued.v :
        Valuation K
          (MonoidHom.mrange
            F.valuation.toMonoidWithZeroHom)).restrict
          ((z : K) - (b : K)) < gamma
    rw [Valuation.restrict_lt_iff_lt_embedding]
    rw [← Subtype.coe_lt_coe]
    have hlt := lt_of_le_of_lt hdiff_le' hN
    rw [← Subtype.coe_lt_coe] at hlt
    change
      F.valuation ((z : K) - (b : K)) <
        ((MonoidWithZeroHom.ValueGroup₀.embedding
            (f := ((Valued.v :
                Valuation K
                  (MonoidHom.mrange
                    F.valuation.toMonoidWithZeroHom)) :
                K →*₀ MonoidHom.mrange F.valuation.toMonoidWithZeroHom))
            (↑gamma) :
          MonoidHom.mrange F.valuation.toMonoidWithZeroHom) : F.ValueGroup)
    simpa [gamma'] using hlt
  simpa [hEclosed.closure_eq] using hbClosure

def mrangeRestrictCompleteDVF (F : CompleteDVF.{u, v} K) :
    CompleteDVF.{u, v} K := by
  let vK : Valuation K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F)
  letI : vK.IsRankOneDiscrete := by
    simpa [vK] using (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isRankOneDiscrete F)
  letI :
      IsAdicComplete (IsLocalRing.maximalIdeal vK.valuationSubring)
        vK.valuationSubring := by
    simpa [vK] using (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isAdicComplete F)
  letI : ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete vK :=
    { isRankOneDiscrete := inferInstance
      isAdicComplete := inferInstance }
  exact
    { ValueGroup := MonoidHom.mrange F.valuation.toMonoidWithZeroHom
      valuation := vK }

theorem mrangeRestrict_integer_isAdic
    (F : CompleteDVF.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
    IsAdic (𝓂[K]) := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let : NontriviallyNormedField K :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
  have : IsCyclic Γˣ := by
    simpa [Γ] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_units_isCyclic F)
  let : MulArchimedean Γ :=
    WithZeroValuation.units_isCyclic_mulArchimedean Γ
  have : (Valued.v : Valuation K Γ).IsRankOneDiscrete := by
    change
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).IsRankOneDiscrete
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isRankOneDiscrete F)
  exact ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdic

theorem mrangeRestrict_integer_completeSpace
    (F : CompleteDVF.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
    CompleteSpace 𝒪[K] := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have : (Valued.v : Valuation K Γ).IsRankOneDiscrete := by
    change
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).IsRankOneDiscrete
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isRankOneDiscrete F)
  have : (Valued.v : Valuation K Γ).RankOne := by
    change
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).RankOne
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_rankOne F)
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K)
      (Γ₀ := MonoidHom.mrange
        F.valuation.toMonoidWithZeroHom)
  have : IsUltrametricDist K := by infer_instance
  have : IsDiscreteValuationRing 𝒪[K] := by
    change IsDiscreteValuationRing (Valued.v : Valuation K Γ).valuationSubring
    infer_instance
  have hadic : IsAdic (𝓂[K]) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_integer_isAdic F)
  have hcomplete : IsAdicComplete (𝓂[K]) 𝒪[K] := by
    change
      IsAdicComplete
        (IsLocalRing.maximalIdeal (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).valuationSubring)
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).valuationSubring
    exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isAdicComplete F)
  exact (hadic.isAdicComplete_iff.mp hcomplete).1

theorem mrangeRestrict_integer_compactSpace_of_residueField_finite
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
    CompactSpace 𝒪[K] := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have :
      (Valued.v :
        Valuation K
          (MonoidHom.mrange
            F.valuation.toMonoidWithZeroHom)).IsRankOneDiscrete :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_isRankOneDiscrete F)
  have :
      (Valued.v :
        Valuation K
          (MonoidHom.mrange
            F.valuation.toMonoidWithZeroHom)).RankOne :=
    mrangeRestrictValued_rankOne F
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K)
      (Γ₀ := MonoidHom.mrange
        F.valuation.toMonoidWithZeroHom)
  have : IsUltrametricDist K := by infer_instance
  have : IsDiscreteValuationRing 𝒪[K] := by
    change
      IsDiscreteValuationRing
        (Valued.v :
          Valuation K
            (MonoidHom.mrange
              F.valuation.toMonoidWithZeroHom)).valuationSubring
    infer_instance
  have : Finite 𝓀[K] := by
    change
      Finite
        (IsLocalRing.ResidueField (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F).valuationSubring)
    exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_residueField_finite F)
  have hcomplete : CompleteSpace 𝒪[K] :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_integer_completeSpace F)
  exact
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := K)
      (Γ₀ := MonoidHom.mrange F.valuation.toMonoidWithZeroHom)).2
      ⟨hcomplete, inferInstance, inferInstance⟩

theorem mrangeRestrict_properSpace_of_residueField_finite
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
    ProperSpace K := by
  let : Valued K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have :
      (Valued.v :
        Valuation K
          (MonoidHom.mrange
            F.valuation.toMonoidWithZeroHom)).RankOne :=
    mrangeRestrictValued_rankOne F
  let : NontriviallyNormedField K :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
  have hcompact : CompactSpace 𝒪[K] :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_integer_compactSpace_of_residueField_finite F)
  unfold mrangeRestrict_nontriviallyNormedField
  unfold Valued.toNontriviallyNormedField
  change @ProperSpace K
    (Valued.toNormedField K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom)
      (val := LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
      (hv := mrangeRestrictValued_rankOne F)).toPseudoMetricSpace
  exact
    (@Valued.integer.properSpace_iff_compactSpace_integer
      K
      (MonoidHom.mrange F.valuation.toMonoidWithZeroHom)
      inferInstance inferInstance
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
      (mrangeRestrictValued_rankOne F)).2 hcompact

theorem mrangeRestrict_completeSpace_of_residueField_finite
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
    CompleteSpace K := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  let : NontriviallyNormedField K :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F)
  have : ProperSpace K :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_properSpace_of_residueField_finite F)
  exact complete_of_proper

end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.SeriesValuationEstimates
section
noncomputable section

universe u

open Filter WithZero
open scoped NNReal Filter WithZero

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_pos_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : (((n.factorial : ℕ) : K) ≠ 0))
    (hnval :
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < (ofWithZeroValuation v).val x)
    (hn : n ≠ 0) :
    0 <
      (ofWithZeroValuation v).val
        (x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) hnK) := by
  have hterm :=
    ofWithZeroValuation_val_pow_div_natCast_factorial
      (v := v) (p := p) (n := n) x hnK hnval
  have hxge : (2 : ℤ) ≤ (ofWithZeroValuation v).val x := by
    omega
  have hnnonneg : (0 : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast Nat.zero_le n
  have hlin :
      (n : ℤ) * 2 ≤
        (n : ℤ) * (ofWithZeroValuation v).val x :=
    mul_le_mul_of_nonneg_left hxge hnnonneg
  have hden :
      (padicValNat p n.factorial : ℤ) ≤ (n : ℤ) := by
    rw [Nat.padicValNat_def]
    exact_mod_cast multiplicity_factorial_le p n
  have hnpos : (0 : ℤ) < (n : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  rw [hterm]
  linarith

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_real_lower_bound
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (x : Kˣ)
    (hnK : (((n.factorial : ℕ) : K) ≠ 0))
    (hnval :
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    {c : ℝ} (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    (n : ℝ) * c - (padicValNat p n.factorial : ℝ) ≤
      ((ofWithZeroValuation v).val
        (x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) hnK) : ℝ) := by
  have hterm :=
    ofWithZeroValuation_val_pow_div_natCast_factorial
      (v := v) (p := p) (n := n) x hnK hnval
  have hlin :
      (n : ℝ) * c ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  calc
    (n : ℝ) * c - (padicValNat p n.factorial : ℝ) ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (padicValNat p n.factorial : ℝ) := by
      linarith
    _ =
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) hnK) : ℝ) := by
      rw [hterm]
      norm_num [Int.cast_sub, Int.cast_mul]

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_scaled_real_lower_bound
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (e : ℕ) (x : Kˣ)
    (hnK : (((n.factorial : ℕ) : K) ≠ 0))
    (hnval :
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    {c : ℝ} (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    (n : ℝ) * c - (e : ℝ) * (padicValNat p n.factorial : ℝ) ≤
      ((ofWithZeroValuation v).val
        (x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) hnK) : ℝ) := by
  have hterm :=
    ofWithZeroValuation_val_pow_div_natCast_factorial_scaled
      (v := v) (p := p) (n := n) e x hnK hnval
  have hlin :
      (n : ℝ) * c ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  calc
    (n : ℝ) * c - (e : ℝ) * (padicValNat p n.factorial : ℝ) ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (e : ℝ) * (padicValNat p n.factorial : ℝ) := by
      linarith
    _ =
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) hnK) : ℝ) := by
      rw [hterm]
      norm_num [Int.cast_sub, Int.cast_mul]

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_tendsto_atTop
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    {c : ℝ} (hcOne : 1 < c)
    (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hsource :
      Tendsto
        (fun n : ℕ =>
          (n : ℝ) * c - (padicValNat p n.factorial : ℝ))
        atTop atTop :=
    tendsto_nat_mul_const_sub_padicValNat_factorial_atTop
      (p := p) hcOne
  have hle :
      (fun n : ℕ =>
        (n : ℝ) * c - (padicValNat p n.factorial : ℝ)) ≤ᶠ[atTop]
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ)) := by
    exact Eventually.of_forall fun n =>
      ofWithZeroValuation_val_pow_div_natCast_factorial_real_lower_bound
        (v := v) (p := p) (n := n) x (hnK n) (hnval n) hc
  exact tendsto_atTop_mono' atTop hle hsource

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_scaled_tendsto_atTop
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    {c : ℝ}
    (hcThreshold : (e : ℝ) / ((p : ℝ) - 1) < c)
    (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hsource :
      Tendsto
        (fun n : ℕ =>
          (n : ℝ) * c -
            (e : ℝ) * (padicValNat p n.factorial : ℝ))
        atTop atTop :=
    tendsto_nat_mul_const_sub_const_mul_padicValNat_factorial_atTop
      (p := p) (c := c) (C := (e : ℝ)) (Nat.cast_nonneg e)
      hcThreshold
  have hle :
      (fun n : ℕ =>
        (n : ℝ) * c -
          (e : ℝ) * (padicValNat p n.factorial : ℝ)) ≤ᶠ[atTop]
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ)) := by
    exact Eventually.of_forall fun n =>
      ofWithZeroValuation_val_pow_div_natCast_factorial_scaled_real_lower_bound
        (v := v) (p := p) (n := n) e x (hnK n) (hnval n) hc
  exact tendsto_atTop_mono' atTop hle hsource

theorem ofWithZeroValuation_val_pow_div_natCast_real_lower_bound
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} [Fact p.Prime] (x : Kˣ) (hnK : (n : K) ≠ 0)
    (hnval : v (n : K) = WithZero.exp (-(padicValNat p n : ℤ)))
    {c : ℝ} (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    (n : ℝ) * c - Real.logb p n ≤
      ((ofWithZeroValuation v).val
        (x ^ n / Units.mk0 (n : K) hnK) : ℝ) := by
  have hterm :=
    ofWithZeroValuation_val_pow_div_natCast
      (v := v) (p := p) (n := n) x hnK hnval
  have hlin :
      (n : ℝ) * c ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  have hden :
      (padicValNat p n : ℝ) ≤ Real.logb p n :=
    padicValNat_le_real_logb (p := p) n
  have hmain :
      (n : ℝ) * c - Real.logb p n ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (padicValNat p n : ℝ) := by
    linarith
  calc
    (n : ℝ) * c - Real.logb p n ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (padicValNat p n : ℝ) := hmain
    _ =
        ((ofWithZeroValuation v).val
          (x ^ n / Units.mk0 (n : K) hnK) : ℝ) := by
      rw [hterm]
      norm_num [Int.cast_sub, Int.cast_mul]

theorem ofWithZeroValuation_val_pow_div_natCast_scaled_real_lower_bound
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : (n : K) ≠ 0)
    (hnval :
      v (n : K) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n : ℤ))))
    {c : ℝ} (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    (n : ℝ) * c - (e : ℝ) * Real.logb (p : ℝ) (n : ℝ) ≤
      ((ofWithZeroValuation v).val
        (x ^ n / Units.mk0 (n : K) hnK) : ℝ) := by
  have hterm :=
    ofWithZeroValuation_val_pow_div_natCast_scaled
      (v := v) (p := p) (n := n) e x hnK hnval
  have hlin :
      (n : ℝ) * c ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  have hden_base :
      (padicValNat p n : ℝ) ≤ Real.logb (p : ℝ) (n : ℝ) :=
    padicValNat_le_real_logb (p := p) n
  have hden :
      (e : ℝ) * (padicValNat p n : ℝ) ≤
        (e : ℝ) * Real.logb (p : ℝ) (n : ℝ) :=
    mul_le_mul_of_nonneg_left hden_base (Nat.cast_nonneg e)
  have hmain :
      (n : ℝ) * c - (e : ℝ) * Real.logb (p : ℝ) (n : ℝ) ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (e : ℝ) * (padicValNat p n : ℝ) := by
    linarith
  calc
    (n : ℝ) * c - (e : ℝ) * Real.logb (p : ℝ) (n : ℝ) ≤
        (n : ℝ) * ((ofWithZeroValuation v).val x : ℝ) -
          (e : ℝ) * (padicValNat p n : ℝ) := hmain
    _ =
        ((ofWithZeroValuation v).val
          (x ^ n / Units.mk0 (n : K) hnK) : ℝ) := by
      rw [hterm]
      norm_num [Int.cast_sub, Int.cast_mul]

theorem ofWithZeroValuation_val_pow_succ_div_natCast_tendsto_atTop
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    {c : ℝ} (hcpos : 0 < c)
    (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hsource :
      Tendsto
        (fun n : ℕ =>
          ((n + 1 : ℕ) : ℝ) * c - Real.logb p (n + 1))
        atTop atTop :=
    tendsto_nat_succ_mul_const_sub_logb_atTop (p := p) hcpos
  have hle :
      (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * c - Real.logb p (n + 1)) ≤ᶠ[atTop]
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ)) := by
    exact Eventually.of_forall fun n => by
      simpa [Nat.cast_add, Nat.cast_one] using
        ofWithZeroValuation_val_pow_div_natCast_real_lower_bound
          (v := v) (p := p) (n := n + 1) x (hnK n) (hnval n) hc
  exact tendsto_atTop_mono' atTop hle hsource

theorem ofWithZeroValuation_val_pow_succ_div_natCast_scaled_tendsto_atTop
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    {c : ℝ} (hcpos : 0 < c)
    (hc : c ≤ ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hsource :
      Tendsto
        (fun n : ℕ =>
          ((n + 1 : ℕ) : ℝ) * c -
            (e : ℝ) * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ))
        atTop atTop :=
    tendsto_nat_succ_mul_const_sub_const_mul_logb_atTop
      (p := p) (c := c) (C := (e : ℝ)) hcpos
  have hle :
      (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * c -
          (e : ℝ) * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) ≤ᶠ[atTop]
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ)) := by
    exact Eventually.of_forall fun n => by
      simpa [Nat.cast_add, Nat.cast_one] using
        ofWithZeroValuation_val_pow_div_natCast_scaled_real_lower_bound
          (v := v) (p := p) (e := e) (n := n + 1) x
          (hnK n) (hnval n) hc
  exact tendsto_atTop_mono' atTop hle hsource

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.AbstractFixedFieldUnits
section
namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology KummerTheory

open LocalFieldTheory

open ClassFormation

noncomputable section

open CategoryTheory

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

def abstractFixedFieldUnitsEquivGaloisFixed
    (H : ClosedSubgroup (Gal(Ω / k))) :
    Additive (abstractFixedField k Ω H)ˣ ≃+
      ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) H where
  toFun x := ⟨intermediateFieldUnitsToGaloisAmbient k Ω
      (abstractFixedField k Ω H) x, by
    intro σ
    apply Additive.ext
    apply Units.ext
    exact (IntermediateField.mem_fixedField_iff H.toSubgroup
      ((Additive.toMul x : (abstractFixedField k Ω H)ˣ) : Ω)).1
        (Additive.toMul x : (abstractFixedField k Ω H)ˣ).1.property σ.1 σ.2⟩
  invFun a := by
    have ha : ((Additive.toMul a.1 : Ωˣ) : Ω) ∈
        abstractFixedField k Ω H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hfixed := a.2 ⟨σ, hσ⟩
      exact congrArg
        (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) hfixed
    let y₀ : abstractFixedField k Ω H :=
      ⟨((Additive.toMul a.1 : Ωˣ) : Ω), ha⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have h' : ((Additive.toMul a.1 : Ωˣ) : Ω) = 0 :=
        congrArg (abstractFixedField k Ω H).val h
      exact (Additive.toMul a.1 : Ωˣ).ne_zero h'
    exact Additive.ofMul (Units.mk0 y₀ hy₀)
  left_inv x := by
    apply Additive.ext
    apply Units.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    apply Additive.ext
    apply Units.ext
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    rfl

omit [IsGalois k Ω] in

@[simp]
theorem abstractFixedFieldUnitsEquivGaloisFixed_coe
    (H : ClosedSubgroup (Gal(Ω / k)))
    (x : Additive (abstractFixedField k Ω H)ˣ) :
    ((abstractFixedFieldUnitsEquivGaloisFixed k Ω H x).1 :
        Additive Ωˣ) =
      intermediateFieldUnitsToGaloisAmbient k Ω
        (abstractFixedField k Ω H) x :=
  rfl

def abstractRelativeFixedFieldUnitsEquivGaloisFixed
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    Additive (abstractRelativeFixedField k Ω hLK)ˣ ≃+
      ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) L := by
  change Additive (abstractFixedField k Ω L)ˣ ≃+ _
  exact abstractFixedFieldUnitsEquivGaloisFixed k Ω L

omit [IsGalois k Ω] in

@[simp]
theorem abstractRelativeFixedFieldUnitsEquivGaloisFixed_coe
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (x : Additive (abstractRelativeFixedField k Ω hLK)ˣ) :
    ((abstractRelativeFixedFieldUnitsEquivGaloisFixed
        k Ω K L hLK x).1 : Additive Ωˣ) =
      intermediateFieldUnitsToGaloisAmbient k Ω
        (abstractFixedField k Ω L) x :=
  rfl

def abstractExtensionFixedRepresentationUnitsEquiv
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    (extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
        K L hLK hnormal).V ≃+
      Additive (abstractRelativeFixedField k Ω hLK)ˣ :=
  (extensionFixedRepresentationEquiv (galoisAmbientUnitsRep k Ω)
      K L hLK hnormal).trans
    (abstractRelativeFixedFieldUnitsEquivGaloisFixed
      k Ω K L hLK).symm

omit [IsGalois k Ω] in

@[simp]
theorem abstractRelativeUnitsEquiv_extensionUnitsEquiv
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (x : (extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
      K L hLK hnormal).V) :
    abstractRelativeFixedFieldUnitsEquivGaloisFixed k Ω K L hLK
        (abstractExtensionFixedRepresentationUnitsEquiv
          k Ω K L hLK hnormal x) =
      extensionFixedRepresentationEquiv
        (galoisAmbientUnitsRep k Ω) K L hLK hnormal x := by
  exact (abstractRelativeFixedFieldUnitsEquivGaloisFixed
    k Ω K L hLK).apply_symm_apply
      (extensionFixedRepresentationEquiv
        (galoisAmbientUnitsRep k Ω) K L hLK hnormal x)

theorem abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (σ : K.toSubgroup)
    (x : abstractRelativeFixedField k Ω hLK) :
    letI := hnormal
    σ.1 (x : Ω) =
      (((abstractExtensionQuotientEquivGaloisGroup
          k Ω K L hLK hnormal
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)) x :
        abstractRelativeFixedField k Ω hLK) : Ω) := by
  let := hnormal
  let : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  let H : ClosedSubgroup (Gal(Ω / abstractFixedField k Ω K)) :=
    closedFixingSubgroup (abstractFixedField k Ω K) Ω
      (abstractRelativeFixedField k Ω hLK)
  let : H.toSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  have hq :
      abstractExtensionQuotientEquivAmbient k Ω K L hLK hnormal
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ) =
        QuotientGroup.mk'
          (abstractRelativeFixedField k Ω hLK).fixingSubgroup
          (abstractSubgroupEquivGaloisGroup k Ω K σ) := by
    rfl
  rw [abstractExtensionQuotientEquivGaloisGroup, MulEquiv.trans_apply, hq,
    MulEquiv.trans_apply]
  change σ.1 (x : Ω) =
    ((((IntermediateField.equivOfEq
      (InfiniteGalois.fixedField_fixingSubgroup
        (abstractRelativeFixedField k Ω hLK))).autCongr
      (InfiniteGalois.normalAutEquivQuotient
        (closedFixingSubgroup (abstractFixedField k Ω K) Ω
          (abstractRelativeFixedField k Ω hLK))
        ((abstractSubgroupEquivGaloisGroup k Ω K σ :
            Gal(Ω / abstractFixedField k Ω K)) :
          Gal(Ω / abstractFixedField k Ω K) ⧸
            (abstractRelativeFixedField k Ω hLK).fixingSubgroup))) x :
      abstractRelativeFixedField k Ω hLK) : Ω)
  rw [InfiniteGalois.normalAutEquivQuotient_apply,
    AlgEquiv.autCongr_apply]
  simp only [AlgEquiv.trans_apply, IntermediateField.equivOfEq_symm,
    IntermediateField.equivOfEq_apply]
  change σ.1 (x : Ω) =
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField H.toSubgroup)
      (abstractSubgroupEquivGaloisGroup k Ω K σ))
      ⟨(x : Ω), _⟩ : IntermediateField.fixedField H.toSubgroup) : Ω)
  rw [AlgEquiv.restrictNormalHom_apply]
  rfl

theorem relativeCosetAction_abstractRelativeFixedFieldUnit_val
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (x : Additive (abstractRelativeFixedField k Ω hLK)ˣ)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    letI := hnormal
    ((Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep k Ω)
        K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK x) q) : Ωˣ) : Ω) =
      (((Additive.toMul
        ((Rep.ofAlgebraAutOnUnits (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK)).ρ
            (abstractExtensionQuotientEquivGaloisGroup
              k Ω K L hLK hnormal q) x) :
          (abstractRelativeFixedField k Ω hLK)ˣ) :
        abstractRelativeFixedField k Ω hLK) : Ω) := by
  let := hnormal
  refine Quotient.inductionOn' q ?_
  intro σ
  rw [relativeCosetAction_mk]
  change σ.1 ((Additive.toMul x :
      (abstractRelativeFixedField k Ω hLK)ˣ) : Ω) = _
  exact abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
    k Ω K L hLK hnormal σ
      (Additive.toMul x : (abstractRelativeFixedField k Ω hLK)ˣ)

theorem abstractExtensionFixedRepresentationUnitsEquiv_action
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (x : (extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
      K L hLK hnormal).V) :
    letI := hnormal
    abstractExtensionFixedRepresentationUnitsEquiv k Ω K L hLK hnormal
        ((extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
          K L hLK hnormal).ρ q x) =
      (Rep.ofAlgebraAutOnUnits (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK)).ρ
          (abstractExtensionQuotientEquivGaloisGroup
            k Ω K L hLK hnormal q)
          (abstractExtensionFixedRepresentationUnitsEquiv
            k Ω K L hLK hnormal x) := by
  let := hnormal
  let eFixed := abstractRelativeFixedFieldUnitsEquivGaloisFixed
    k Ω K L hLK
  apply eFixed.injective
  rw [abstractRelativeUnitsEquiv_extensionUnitsEquiv]
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  have haction := extensionFixedRepresentation_action_coe
    (galoisAmbientUnitsRep k Ω) K L hLK hnormal q x
  change
    ((Additive.toMul
      ((extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
        K L hLK hnormal).ρ q x).1 : Ωˣ) : Ω) = _
  rw [haction]
  rw [← abstractRelativeUnitsEquiv_extensionUnitsEquiv
    k Ω K L hLK hnormal x]
  exact relativeCosetAction_abstractRelativeFixedFieldUnit_val
    k Ω K L hLK hnormal
      (abstractExtensionFixedRepresentationUnitsEquiv
        k Ω K L hLK hnormal x) q

def abstractExtensionFixedRepresentationIsoUnitsRes
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := hnormal
    extensionFixedRepresentation (galoisAmbientUnitsRep k Ω)
        K L hLK hnormal ≅
      Rep.res
        (abstractExtensionQuotientEquivGaloisGroup
          k Ω K L hLK hnormal).toMonoidHom
        (Rep.ofAlgebraAutOnUnits (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK)) := by
  letI := hnormal
  let e := abstractExtensionFixedRepresentationUnitsEquiv
    k Ω K L hLK hnormal
  refine Rep.mkIso (Representation.Equiv.mk e.toIntLinearEquiv ?_)
  intro q
  apply LinearMap.ext
  intro x
  exact abstractExtensionFixedRepresentationUnitsEquiv_action
    k Ω K L hLK hnormal q x

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SeparableFixedFieldNorm
section
namespace LocalClassFieldTheory
open RamificationTheory KummerTheory

open LocalFieldTheory

open ClassFormation CyclicCohomology

noncomputable section

open scoped BigOperators

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  [IsGalois K Ω] [IsSepClosed Ω]

section CosetsAndEmbeddings

variable (E : IntermediateField K Ω)

def baseFixingCosetToAlgHom :
    ((closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) →
      (E →ₐ[K] Ω) := fun q =>
  Quotient.liftOn' q
    (fun σ => σ.1.toAlgHom.comp E.val)
    (by
      intro σ τ hστ
      have hmem : σ⁻¹ * τ ∈
          extensionSubgroup
            (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
            (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E) :=
        QuotientGroup.leftRel_apply.mp hστ
      let η : (closedFixingSubgroup K Ω E).toSubgroup :=
        ⟨(σ⁻¹ * τ).1, hmem⟩
      have hτ : τ = σ * Subgroup.inclusion
          (fixingSubgroupLeBase K Ω E) η := by
        apply Subtype.ext
        change τ.1 = σ.1 * η.1
        simp [η]
      apply AlgHom.ext
      intro x
      have hηfix :=
        (IntermediateField.mem_fixingSubgroup_iff E η.1).mp η.2
      have hηx : η.1 (x : Ω) = (x : Ω) := hηfix x x.2
      have hτ' := congrArg Subtype.val hτ
      change τ.1 = σ.1 * η.1 at hτ'
      change σ.1 (x : Ω) = τ.1 (x : Ω)
      calc
        σ.1 (x : Ω) = σ.1 (η.1 (x : Ω)) :=
          congrArg σ.1 hηx.symm
        _ = (σ.1 * η.1) (x : Ω) := rfl
        _ = τ.1 (x : Ω) := by rw [hτ'])

omit [IsSepClosed Ω] in

@[simp]
theorem baseFixingCosetToAlgHom_mk
    (σ : (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup) :
    baseFixingCosetToAlgHom K Ω E (QuotientGroup.mk σ) =
      σ.1.toAlgHom.comp E.val :=
  rfl

theorem baseFixingCosetToAlgHom_surjective
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    Function.Surjective (baseFixingCosetToAlgHom K Ω E) := by
  intro f
  let : Algebra.IsSeparable E Ω :=
    Algebra.isSeparable_tower_top_of_isSeparable K E Ω
  obtain ⟨φ, hφ⟩ :=
    (IsSepClosed.surjective_domRestrict_of_isSeparable
      (K := K) (L := E) (M := Ω) (E := Ω)) f
  let σ : Ω ≃ₐ[K] Ω :=
    AlgEquiv.ofBijective φ
      (Normal.toIsAlgebraic.algHom_bijective₂
        φ (AlgHom.id K Ω)).1
  have hσ : σ ∈ (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup := by
    change σ ∈ (⊥ : IntermediateField K Ω).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  let σbase : (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup := ⟨σ, hσ⟩
  refine ⟨QuotientGroup.mk σbase, ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun ψ : E →ₐ[K] Ω => ψ x) hφ
  change φ (x : Ω) = f x
  change φ (x : Ω) = f x at hx
  exact hx

omit [IsSepClosed Ω] in
theorem baseFixingCosetToAlgHom_injective :
    Function.Injective (baseFixingCosetToAlgHom K Ω E) := by
  intro q r hqr
  rw [← Quotient.out_eq q, ← Quotient.out_eq r] at hqr ⊢
  apply Quotient.sound'
  apply QuotientGroup.leftRel_apply.mpr
  apply (mem_extensionSubgroup_iff
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
    (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
    ((Quotient.out q)⁻¹ * Quotient.out r)).2
  change (Quotient.out q).1⁻¹ * (Quotient.out r).1 ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : E := ⟨x, hx⟩
  have hy := congrArg (fun ψ : E →ₐ[K] Ω => ψ y) hqr
  change (Quotient.out q).1 (y : Ω) =
    (Quotient.out r).1 (y : Ω) at hy
  change (Quotient.out q).1⁻¹ ((Quotient.out r).1 x) = x
  rw [← hy]
  simp [y]

def baseFixingCosetEquivAlgHom
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ((closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) ≃
      (E →ₐ[K] Ω) :=
  Equiv.ofBijective (baseFixingCosetToAlgHom K Ω E)
    ⟨baseFixingCosetToAlgHom_injective K Ω E,
      baseFixingCosetToAlgHom_surjective K Ω E⟩

noncomputable instance baseFixingExtensionQuotient_finite_of_isSeparable
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    Finite
      ((closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) :=
  (baseFixingCosetEquivAlgHom K Ω E).finite_iff.mpr inferInstance

end CosetsAndEmbeddings

section NormAsProduct

noncomputable local instance finiteSeparableAlgHomFintype
    {k F T : Type} [Field k] [Field F] [Field T]
    [Algebra k F] [Algebra k T]
    [FiniteDimensional k F] [Algebra.IsSeparable k F] :
    Fintype (F →ₐ[k] T) :=
  PowerBasis.AlgHom.fintype (Field.powerBasisOfFiniteOfSeparable k F)

variable (E : IntermediateField K Ω)
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

omit [IsSepClosed Ω] [FiniteDimensional K E] [Algebra.IsSeparable K E] in

theorem relativeCosetAction_intermediateFieldUnit_val_of_isSeparable
    (x : Eˣ)
    (q : (closedFixingSubgroup K Ω
        (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)) :
    ((Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) q) : Ωˣ) : Ω) =
      baseFixingCosetToAlgHom K Ω E q (x : E) := by
  refine Quotient.inductionOn' q ?_
  intro σ
  rfl

theorem relativeNorm_intermediateFieldUnit_val_of_isSeparable (x : Eˣ) :
    ((Additive.toMul
      ((relativeNorm (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x))).1 : Additive Ωˣ) : Ωˣ) : Ω) =
      algebraMap K Ω (Algebra.norm K (x : E)) := by
  let Q := (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup ⧸
    extensionSubgroup
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
  let := Fintype.ofFinite Q
  change
    ((Additive.toMul
      (relativeNormValue (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x))) : Ωˣ) : Ω) = _
  rw [relativeNormValue]
  change
    (↑(Additive.toMul (∑ q : Q,
      relativeCosetAction (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) q) : Ωˣ) : Ω) = _

  change (Units.coeHom Ω) (∏ q : Q,
    Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) q)) = _
  rw [map_prod]
  change
    (∏ q : Q,
      ((Additive.toMul
        (relativeCosetAction (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
          (intermediateFieldUnitsEquivGaloisFixed K Ω E
            (Additive.ofMul x)) q) : Ωˣ) : Ω)) = _
  calc
    _ = ∏ σ : E →ₐ[K] Ω, σ (x : E) := by
      exact Fintype.prod_equiv
        (baseFixingCosetEquivAlgHom K Ω E)
        (fun q : Q =>
          ((Additive.toMul
            (relativeCosetAction (galoisAmbientUnitsRep K Ω)
              (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
              (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
              (intermediateFieldUnitsEquivGaloisFixed K Ω E
                (Additive.ofMul x)) q) : Ωˣ) : Ω))
        (fun σ : E →ₐ[K] Ω => σ (x : E))
        (relativeCosetAction_intermediateFieldUnit_val_of_isSeparable
          K Ω E x)
    _ = algebraMap K Ω (Algebra.norm K (x : E)) :=
      (algebraMap_norm_eq_prod_embeddings_of_isSepClosed
        K Ω E (x : E)).symm

theorem relativeNorm_intermediateFieldUnit_of_isSeparable (x : Eˣ) :
    relativeNorm (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) =
      baseUnitsEquivGaloisAmbientFixed K Ω
        (Additive.ofMul (normUnits K E x)) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  exact relativeNorm_intermediateFieldUnit_val_of_isSeparable K Ω E x

end NormAsProduct

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalNorm
section
open scoped NumberField RestrictedProduct NNReal WithZero
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace InfiniteIdeleGroup

theorem archimedeanNorm_principalIdele (x : Kˣ) :
    ((archimedeanNorm
        (IdeleGroup.principalIdele K x).1 : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|(Algebra.norm ℚ) (x : K)|, abs_nonneg _⟩ := by
  rw [archimedeanNorm_apply]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val,
    nnnormUnitHom_val]
  apply NNReal.eq
  simp only [NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]
  change (∏ w : InfinitePlace K,
      ‖((InfiniteIdeleGroup.component w
        (IdeleGroup.principalIdele K x).1 : w.Completionˣ) :
          w.Completion)‖ ^ w.mult) =
      |((Algebra.norm ℚ) (x : K) : ℝ)|
  simp_rw [show ∀ w : InfinitePlace K,
      ((InfiniteIdeleGroup.component w
        (IdeleGroup.principalIdele K x).1 : w.Completionˣ) :
          w.Completion) = (x : K) by
    intro w
    exact IdeleGroup.infiniteComponent_principalIdele x w]
  have hnorm (w : InfinitePlace K) :
      ‖((x : K) : w.Completion)‖ = w (x : K) := by
    change ‖(((WithAbs.equiv w.1).symm (x : K) :
      WithAbs w.1) : w.Completion)‖ = w (x : K)
    rw [InfinitePlace.Completion.norm_coe,
      (WithAbs.equiv w.1).apply_symm_apply]
  simp_rw [hnorm]
  have hproduct :=
    NumberField.prod_abs_eq_one (Units.ne_zero x)
  have hfinite :=
    FinitePlace.prod_eq_inv_abs_norm (Units.ne_zero x)
  rw [hfinite] at hproduct
  have hnorm_ne_zero :
      (Algebra.norm ℚ) (x : K) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (Units.ne_zero x)
  have habs_ne_zero :
      (|(Algebra.norm ℚ) (x : K)| : ℚ) ≠ 0 :=
    abs_ne_zero.mpr hnorm_ne_zero
  have hcast_ne_zero :
      ((|(Algebra.norm ℚ) (x : K)| : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast habs_ne_zero
  have hproduct' :
      (∏ w : InfinitePlace K, w (x : K) ^ w.mult) *
        ((|(Algebra.norm ℚ) (x : K)| : ℚ) : ℝ)⁻¹ = 1 := by
    simpa only [Rat.cast_inv] using hproduct
  have hresult :=
    (mul_inv_eq_one₀ hcast_ne_zero).mp hproduct'
  simpa only [Rat.cast_abs] using hresult

end InfiniteIdeleGroup

namespace FractionalIdealGroup

def absoluteNorm :
    FractionalIdealGroup K →* ℝ≥0ˣ where
  toFun I :=
    Units.mk0
      ⟨(FractionalIdeal.absNorm
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⟩
      (by
        intro h
        have hr := congrArg (fun z : ℝ≥0 => z.1) h
        change
          ((FractionalIdeal.absNorm
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) = 0 at hr
        have hq : FractionalIdeal.absNorm
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K) = 0 := by
          exact_mod_cast hr
        exact Units.ne_zero I
          (FractionalIdeal.absNorm_eq_zero_iff.mp hq))
  map_one' := by
    apply Units.ext
    apply NNReal.eq
    change
      ((FractionalIdeal.absNorm
        (1 : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) = 1
    rw [FractionalIdeal.absNorm_one]
    norm_num
  map_mul' I J := by
    apply Units.ext
    change
      (⟨(FractionalIdeal.absNorm
          ((I * J : FractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            ((I * J : FractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⟩ : ℝ≥0) =
      ⟨(FractionalIdeal.absNorm
          (I : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K))⟩ *
      ⟨(FractionalIdeal.absNorm
          (J : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (J : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K))⟩
    apply NNReal.eq
    change
      ((FractionalIdeal.absNorm
        ((I * J : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
        (I : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      ((FractionalIdeal.absNorm
        (J : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)
    norm_cast
    simpa only [Units.val_mul] using
      (map_mul FractionalIdeal.absNorm
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))

@[simp]
theorem absoluteNorm_prime (v : HeightOneSpectrum (𝓞 K)) :
    absoluteNorm (prime v) = FiniteIdeleGroup.primeNorm v := by
  apply Units.ext
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
      (v.asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      (v.asIdeal.absNorm : ℝ)
  rw [FractionalIdeal.coeIdeal_absNorm]
  norm_cast

theorem absoluteNorm_factorization
    (e : Multiplicative
      (HeightOneSpectrum (𝓞 K) →₀ ℤ)) :
    absoluteNorm (factorization e) =
      FiniteIdeleGroup.divisorNorm e := by
  change absoluteNorm
      (e.toAdd.prod fun v n => primePowerHom v
        (Multiplicative.ofAdd n)) =
    e.toAdd.prod fun v n =>
      FiniteIdeleGroup.primeNormPowerHom v
        (Multiplicative.ofAdd n)
  rw [map_finsuppProd]
  apply Finsupp.prod_congr
  intro v hv
  change absoluteNorm (prime v ^ e.toAdd v) =
    FiniteIdeleGroup.primeNorm v ^ e.toAdd v
  rw [map_zpow, absoluteNorm_prime]

theorem absoluteNorm_toPrincipalIdeal (x : Kˣ) :
    ((absoluteNorm
      (toPrincipalIdeal (𝓞 K) K x) : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|((Algebra.norm ℚ) (x : K) : ℝ)|, abs_nonneg _⟩ := by
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
      ((toPrincipalIdeal (𝓞 K) K x :
        FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      |((Algebra.norm ℚ) (x : K) : ℝ)|
  rw [coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton, Rat.cast_abs]

end FractionalIdealGroup

namespace FiniteIdeleGroup

theorem absoluteNorm_eq_fractionalIdealAbsoluteNorm
    (a : FiniteIdeleGroup K) :
    absoluteNorm a =
      FractionalIdealGroup.absoluteNorm (fractionalIdeal a) := by
  change divisorNorm (valuationVector a) =
    FractionalIdealGroup.absoluteNorm
      (FractionalIdealGroup.factorization (valuationVector a))
  exact (FractionalIdealGroup.absoluteNorm_factorization
    (valuationVector a)).symm

theorem absoluteNorm_principalIdele (x : Kˣ) :
    ((absoluteNorm
      (IdeleGroup.principalIdele K x).2 : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|((Algebra.norm ℚ) (x : K) : ℝ)|, abs_nonneg _⟩ := by
  rw [absoluteNorm_eq_fractionalIdealAbsoluteNorm]
  have h :
      fractionalIdeal (IdeleGroup.principalIdele K x).2 =
        toPrincipalIdeal (𝓞 K) K x :=
    IdeleGroup.fractionalIdeal_principalIdele x
  rw [h, FractionalIdealGroup.absoluteNorm_toPrincipalIdeal]

end FiniteIdeleGroup

namespace IdeleGroup

theorem finite_absoluteNorm_eq_archimedeanNorm_principalIdele
    (x : Kˣ) :
    FiniteIdeleGroup.absoluteNorm (principalIdele K x).2 =
      InfiniteIdeleGroup.archimedeanNorm
        (principalIdele K x).1 := by
  apply Units.ext
  exact (FiniteIdeleGroup.absoluteNorm_principalIdele x).trans
    (InfiniteIdeleGroup.archimedeanNorm_principalIdele x).symm

@[simp]
theorem absoluteNorm_principalIdele (x : Kˣ) :
    absoluteNorm (principalIdele K x) = 1 := by
  rw [absoluteNorm_apply,
    finite_absoluteNorm_eq_archimedeanNorm_principalIdele]
  exact mul_inv_cancel _

theorem principalSubgroup_le_normOneSubgroup :
    principalSubgroup K ≤ normOneSubgroup (K := K) := by
  rintro a ⟨x, rfl⟩
  exact absoluteNorm_principalIdele x

end IdeleGroup

namespace IdeleClassGroup

def absoluteNorm :
    IdeleClassGroup K →* ℝ≥0ˣ :=
  QuotientGroup.lift (IdeleGroup.principalSubgroup K)
    (IdeleGroup.absoluteNorm (K := K))
    (IdeleGroup.principalSubgroup_le_normOneSubgroup (K := K))

@[simp]
theorem absoluteNorm_mk (a : IdeleGroup K) :
    absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) =
        IdeleGroup.absoluteNorm a :=
  QuotientGroup.lift_mk _ _ _

def normOneSubgroup : Subgroup (IdeleClassGroup K) :=
  (absoluteNorm (K := K)).ker

theorem comap_normOneSubgroup :
    Subgroup.comap
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
      (normOneSubgroup (K := K)) =
        IdeleGroup.normOneSubgroup (K := K) := by
  ext a
  change absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) = 1 ↔
    IdeleGroup.absoluteNorm a = 1
  rw [absoluteNorm_mk]

@[simp]
theorem mk_mem_normOneSubgroup_iff (a : IdeleGroup K) :
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈
        normOneSubgroup (K := K) ↔
      a ∈ IdeleGroup.normOneSubgroup (K := K) := by
  change absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) = 1 ↔
    IdeleGroup.absoluteNorm a = 1
  rw [absoluteNorm_mk]

end IdeleClassGroup
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.UniformizerIntegerValuation
section
noncomputable section

universe u v

open WithZero
open scoped NNReal Valued WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace CompleteDVF

variable {K : Type u} [Field K]

noncomputable def fieldUnitValueUnit
    (F : CompleteDVF.{u, v} K) (x : Kˣ) : F.ValueGroupˣ :=
  Units.mk0 (F.valuation (x : K))
    ((Valuation.ne_zero_iff F.valuation).2 x.ne_zero)

@[simp]
theorem fieldUnitValueUnit_one (F : CompleteDVF.{u, v} K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) (1 : Kˣ) = 1 := by
  ext
  simp [fieldUnitValueUnit]

@[simp]
theorem fieldUnitValueUnit_mul
    (F : CompleteDVF.{u, v} K) (x y : Kˣ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) (x * y) =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x * (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) y := by
  ext
  simp [fieldUnitValueUnit]

noncomputable def uniformizerValueUnit
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    F.ValueGroupˣ :=
  Units.mk0 (F.valuation (π : K)) hπ.val_ne_zero

theorem exists_uniformizerValueUnit_zpow_eq_fieldUnitValueUnit
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    ∃ n : ℤ,
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ n = (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x := by
  have hxmem :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x ∈
        MonoidWithZeroHom.valueGroup
          (F.valuation : K →*₀ F.ValueGroup) := by
    exact
      MonoidWithZeroHom.mem_valueGroup
        (F.valuation : K →*₀ F.ValueGroup)
        (show (((LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x : F.ValueGroup)) ∈
            Set.range F.valuation from
          ⟨(x : K), by simp [fieldUnitValueUnit]⟩)
  rw [hπ.zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hxmem
  simpa [uniformizerValueUnit] using hxmem

theorem uniformizerValueUnit_zpow_inj
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {m n : ℤ} :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ m =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ n ↔
      m = n := by
  constructor
  · intro h
    have hvalue :
        F.valuation (π : K) ^ m =
          F.valuation (π : K) ^ n := by
      simpa [uniformizerValueUnit, Units.val_zpow_eq_zpow_val] using
        congrArg (fun γ : F.ValueGroupˣ => (γ : F.ValueGroup)) h
    exact
      (zpow_right_inj₀ hπ.val_pos (ne_of_lt hπ.val_lt_one)).1 hvalue
  · intro h
    rw [h]

noncomputable def uniformizerValueExponent
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) : ℤ :=
  Classical.choose
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.exists_uniformizerValueUnit_zpow_eq_fieldUnitValueUnit F) hπ x)

theorem uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x :=
  Classical.choose_spec
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.exists_uniformizerValueUnit_zpow_eq_fieldUnitValueUnit F) hπ x)

noncomputable def multiplicativeIntegerValuationOfUniformizer
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    MultiplicativeIntegerValuation Kˣ where
  val x := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x
  map_one := by
    apply ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_inj F) hπ).1
    rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
    simp
  map_mul x y := by
    apply ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_inj F) hπ).1
    calc
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ (x * y) =
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) (x * y) := by
        rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
      _ = (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) x * (LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit F) y := by
        rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.fieldUnitValueUnit_mul F)]
      _ =
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x *
            (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y := by
        rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F),
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
      _ =
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit F) hπ ^
            ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x +
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ y) := by
        rw [← zpow_add]

@[simp]
theorem multiplicativeIntegerValuationOfUniformizer_val
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (x : Kˣ) :
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ).val x =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x :=
  rfl

theorem multiplicativeIntegerValuationOfUniformizer_isUniformizer
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ).IsUniformizer
      (Units.mk0 (π : K) hπ.ne_zero) := by
  change (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ (Units.mk0 (π : K) hπ.ne_zero) = 1
  apply ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_inj F) hπ).1
  rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
  ext
  simp [fieldUnitValueUnit, uniformizerValueUnit]

theorem multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup
    (F : CompleteDVF.{u, v} K)
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K)) :
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer F) hπ).zeroSubgroup =
      F.valuation.valuationSubring.unitGroup := by
  ext x
  rw [LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.mem_zeroSubgroup_iff,
    Valuation.mem_unitGroup_iff]
  change (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent F) hπ x = 0 ↔
    F.valuation (x : K) = 1
  constructor
  · intro hx
    have hvalue :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F) hπ x
    rw [hx, zpow_zero] at hvalue
    have hvalue' :=
      congrArg (fun γ : F.ValueGroupˣ => (γ : F.ValueGroup)) hvalue
    simpa [fieldUnitValueUnit] using hvalue'.symm
  · intro hx
    apply ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_inj F) hπ).1
    rw [(LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueUnit_zpow_uniformizerValueExponent_eq_fieldUnitValueUnit F)]
    ext
    simp [fieldUnitValueUnit, hx]

end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.IntegerValuationUniformizer
section
noncomputable section

universe u

open WithZero
open scoped WithZero

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem ofWithZeroValuation_isUniformizer_of_valuation_eq_exp_neg
    (v : Valuation K (WithZero (Multiplicative ℤ))) (π : Kˣ)
    (hπ : v (π : K) = WithZero.exp (-1 : ℤ)) :
    (ofWithZeroValuation v).IsUniformizer π :=
  ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg v π hπ

theorem ofWithZeroValuation_hasUniformizer_of_exists_valuation_eq_exp_neg
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h : ∃ π : Kˣ, v (π : K) = WithZero.exp (-1 : ℤ)) :
    (ofWithZeroValuation v).HasUniformizer := by
  rcases h with ⟨π, hπ⟩
  exact ⟨π,
    ofWithZeroValuation_isUniformizer_of_valuation_eq_exp_neg v π hπ⟩

theorem exists_unit_valuation_eq_exp_neg_of_surjective
    (v : Valuation K (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v) :
    ∃ π : Kˣ, v (π : K) = WithZero.exp (-1 : ℤ) := by
  rcases hv (WithZero.exp (-1 : ℤ)) with ⟨π, hπ⟩
  have hπ_ne : π ≠ 0 := by
    intro hzero
    have hzero_val : v π = 0 := by
      simp [hzero]
    rw [hπ] at hzero_val
    exact WithZero.exp_ne_zero hzero_val
  exact ⟨Units.mk0 π hπ_ne, by simpa using hπ⟩

theorem ofWithZeroValuation_hasUniformizer_of_surjective
    (v : Valuation K (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v) :
    (ofWithZeroValuation v).HasUniformizer :=
  ofWithZeroValuation_hasUniformizer_of_exists_valuation_eq_exp_neg v
    (exists_unit_valuation_eq_exp_neg_of_surjective v hv)

theorem ofWithZeroValuation_val_surjective_of_surjective
    (v : Valuation K (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v) :
    Function.Surjective (ofWithZeroValuation v).val := by
  intro n
  rcases hv (WithZero.exp (-n)) with ⟨x, hx⟩
  have hx_ne : x ≠ 0 := by
    intro hzero
    have hzero_val : v x = 0 := by
      simp [hzero]
    rw [hx] at hzero_val
    exact WithZero.exp_ne_zero hzero_val
  exact ⟨Units.mk0 x hx_ne,
    ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg
      v (Units.mk0 x hx_ne) (by simpa using hx)⟩

theorem ofWithZeroValuation_zeroSubgroup_eq_unitGroup
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    (ofWithZeroValuation v).zeroSubgroup =
      v.valuationSubring.unitGroup := by
  ext x
  rw [LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.mem_zeroSubgroup_iff, Valuation.mem_unitGroup_iff]
  change -WithZero.log (v (x : K)) = 0 ↔ v (x : K) = 1
  have hx : v (x : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 x.ne_zero
  constructor
  · intro h
    have hlog : WithZero.log (v (x : K)) = 0 := by
      exact neg_eq_zero.mp h
    calc
      v (x : K) = WithZero.exp (WithZero.log (v (x : K))) := by
        rw [WithZero.exp_log hx]
      _ = 1 := by
        rw [hlog]
        simp
  · intro h
    rw [h]
    simp

variable {L : Type u} [Field L] [Algebra K L]

theorem baseUnitsMap_zeroSubgroup_ofWithZeroValuation
    (vK : Valuation K (WithZero (Multiplicative ℤ)))
    (vL : Valuation L (WithZero (Multiplicative ℤ))) [vK.HasExtension vL] :
    ∀ u : Kˣ, u ∈ (ofWithZeroValuation vK).zeroSubgroup →
      baseUnitsMap (K := K) (L := L) u ∈
        (ofWithZeroValuation vL).zeroSubgroup := by
  intro u hu
  rw [ofWithZeroValuation_zeroSubgroup_eq_unitGroup] at hu ⊢
  rw [Valuation.mem_unitGroup_iff] at hu ⊢
  simpa using
    (Valuation.HasExtension.val_map_eq_one_iff
      (vR := vK) (vA := vL) (u : K)).2 hu

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.LocalFieldRangeRestriction
section
noncomputable section

universe u v

open scoped Valued

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace LocalField

variable {K : Type u} [Field K]

def mrangeRestrict (F : LocalField.{u, v} K) :
    LocalField.{u, v} K := by
  let G : CompleteDVF.{u, v} K :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictCompleteDVF F.toCompleteDVF)
  haveI : Finite G.residueField := by
    simpa [G, CompleteDVF.mrangeRestrictCompleteDVF,
      CompleteDVF.residueField, CompleteDVF.valuationSubring,
      CompleteDVF.toDVF] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_residueField_finite F.toCompleteDVF)
  exact { toCompleteDVF := G }

theorem mrangeRestrict_properSpace
    (F : LocalField.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange
          F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF)
    ProperSpace K := by
  exact
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_properSpace_of_residueField_finite F.toCompleteDVF)

theorem mrangeRestrict_completeSpace
    (F : LocalField.{u, v} K) :
    letI : Valued K
        (MonoidHom.mrange
          F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF)
    letI : NontriviallyNormedField K :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF)
    CompleteSpace K := by
  exact
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_completeSpace_of_residueField_finite F.toCompleteDVF)

end LocalField
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormOneCompact
section
open scoped Classical NumberField Pointwise RestrictedProduct NNReal
open NumberField IsDedekindDomain
open NumberField.Units.dirichletUnitTheorem

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace FiniteIdeleGroup

def integralStructureMap :
    (∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletionIntegers K).units) → FiniteIdeleGroup K :=
  RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ)
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.adicCompletionIntegers K).units)
    Filter.cofinite

theorem range_integralStructureMap :
    Set.range (integralStructureMap (K := K)) =
      (integralSubgroup (K := K) : Set (FiniteIdeleGroup K)) := by
  ext a
  constructor
  · rintro ⟨u, rfl⟩ v
    exact (u v).property
  · intro ha
    let u : ∀ v : HeightOneSpectrum (𝓞 K),
        (v.adicCompletionIntegers K).units :=
      fun v ↦ ⟨a v, ha v⟩
    exact ⟨u, rfl⟩

theorem isCompact_integralSubgroup :
    IsCompact
      ((integralSubgroup (K := K) :
        Subgroup (FiniteIdeleGroup K)) : Set (FiniteIdeleGroup K)) := by
  have hlocal :
      ∀ v : HeightOneSpectrum (𝓞 K),
        CompactSpace (v.adicCompletionIntegers K).units := by
    intro v
    exact isCompact_iff_compactSpace.mp
      (isCompact_finiteLocalUnits K v)
  let (v : HeightOneSpectrum (𝓞 K)) :
      CompactSpace (v.adicCompletionIntegers K).units :=
    hlocal v
  have hdomain :
      IsCompact
        (Set.univ : Set (∀ v : HeightOneSpectrum (𝓞 K),
          (v.adicCompletionIntegers K).units)) :=
    isCompact_univ
  rw [← range_integralStructureMap (K := K)]
  unfold integralStructureMap
  simpa only [Set.image_univ] using
    hdomain.image
      (RestrictedProduct.isEmbedding_structureMap.continuous :
        Continuous (integralStructureMap (K := K)))

end FiniteIdeleGroup

namespace InfiniteIdeleGroup

def localAnnulus (w : InfinitePlace K) (B : ℝ) :
    Set w.Completionˣ :=
  {x | Real.exp (-B) ≤ ‖(x : w.Completion)‖ ∧
    ‖(x : w.Completion)‖ ≤ Real.exp B}

omit [NumberField K] in
theorem isCompact_localAnnulus (w : InfinitePlace K) (B : ℝ) :
    IsCompact (localAnnulus w B) := by
  have hnorm_two : ‖(2 : w.Completion)‖ = 2 := by
    calc
      ‖(2 : w.Completion)‖ =
          ‖NumberField.InfinitePlace.Completion.extensionEmbedding w
            (2 : w.Completion)‖ :=
        (Isometry.norm_map_of_map_zero
          (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w)
          (map_zero _) _).symm
      _ = 2 := by
        rw [map_ofNat]
        norm_num
  let : NontriviallyNormedField w.Completion :=
    NontriviallyNormedField.ofNormNeOne
      ⟨2, by
        intro h
        have hz : ‖(2 : w.Completion)‖ = 0 := by rw [h, norm_zero]
        rw [hnorm_two] at hz
        norm_num at hz,
       by rw [hnorm_two]; norm_num⟩
  let : ProperSpace w.Completion :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace
      w.Completion
  let A : Set w.Completion :=
    {x | Real.exp (-B) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp B}
  have hAclosed : IsClosed A := by
    change IsClosed
      ((fun x : w.Completion ↦ ‖x‖) ⁻¹'
        Set.Icc (Real.exp (-B)) (Real.exp B))
    exact isClosed_Icc.preimage continuous_norm
  have hAbounded : Bornology.IsBounded A := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨Real.exp B, fun x hx ↦ hx.2⟩
  have hAcompact : IsCompact A :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hAclosed, hAbounded⟩
  have hArange : A ⊆ Set.range (Units.val : w.Completionˣ → w.Completion) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      have hnonpos : Real.exp (-B) ≤ 0 := by
        simpa using hx.1
      exact (not_lt_of_ge hnonpos) (Real.exp_pos (-B))
    exact ⟨Units.mk0 x hx0, rfl⟩
  change IsCompact (Units.val ⁻¹' A)
  exact
    (Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff hArange).mpr
      hAcompact

def annulus (B : ℝ) : Set (InfiniteIdeleGroup K) :=
  ContinuousMulEquiv.piUnits.symm ''
    Set.univ.pi (fun w : InfinitePlace K ↦ localAnnulus w B)

omit [NumberField K] in
theorem isCompact_annulus (B : ℝ) :
    IsCompact (annulus (K := K) B) := by
  apply IsCompact.image
  · exact isCompact_univ_pi fun w ↦ isCompact_localAnnulus w B
  · exact ContinuousMulEquiv.piUnits.symm.continuous

omit [NumberField K] in
theorem mem_annulus_iff (a : InfiniteIdeleGroup K) (B : ℝ) :
    a ∈ annulus (K := K) B ↔
      ∀ w : InfinitePlace K,
        Real.exp (-B) ≤
            ‖((component w a : w.Completionˣ) : w.Completion)‖ ∧
          ‖((component w a : w.Completionˣ) : w.Completion)‖ ≤
            Real.exp B := by
  constructor
  · rintro ⟨u, hu, rfl⟩ w
    change Real.exp (-B) ≤ ‖(u w : w.Completion)‖ ∧
      ‖(u w : w.Completion)‖ ≤ Real.exp B
    exact hu w (Set.mem_univ w)
  · intro ha
    refine ⟨ContinuousMulEquiv.piUnits a, ?_, ?_⟩
    · intro w _
      exact ha w
    · exact ContinuousMulEquiv.piUnits.symm_apply_apply a

theorem continuous_archimedeanNorm :
    Continuous (archimedeanNorm (K := K)) := by
  classical
  rw [show (archimedeanNorm (K := K) :
      InfiniteIdeleGroup K → ℝ≥0ˣ) =
      fun a ↦ ∏ w : InfinitePlace K,
        nnnormUnitHom w.Completion (component w a) ^ w.mult by
    rfl]
  apply continuous_finsetProd
  intro w _
  apply Continuous.pow
  exact (continuous_nnnorm.units_map _).comp
    ((continuous_apply w).comp
      ContinuousMulEquiv.piUnits.continuous)

def logNorm (a : InfiniteIdeleGroup K) :
    logSpace K :=
  fun w ↦ w.1.mult *
    Real.log ‖((component w.1 a : w.1.Completionˣ) : w.1.Completion)‖

@[simp]
theorem logNorm_mul (a b : InfiniteIdeleGroup K) :
    logNorm (a * b) = logNorm a + logNorm b := by
  ext w
  have ha :
      ‖((component w.1 a : w.1.Completionˣ) :
        w.1.Completion)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (component w.1 a).ne_zero
  have hb :
      ‖((component w.1 b : w.1.Completionˣ) :
        w.1.Completion)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (component w.1 b).ne_zero
  simp only [logNorm, Pi.add_apply, map_mul, Units.val_mul, norm_mul,
    Real.log_mul ha hb, mul_add]

def ringUnitToFieldUnit :
    (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K)

theorem norm_infiniteComponent_principalIdele (x : Kˣ)
    (w : InfinitePlace K) :
    ‖((component w (IdeleGroup.principalIdele K x).1 :
        w.Completionˣ) : w.Completion)‖ =
      w (x : K) := by
  change ‖((IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K x) : w.Completionˣ) : w.Completion)‖ = _
  rw [IdeleGroup.infiniteComponent_principalIdele]
  rw [NumberField.InfinitePlace.Completion.norm_coe]
  rfl

theorem logNorm_principalRingUnit (u : (𝓞 K)ˣ) :
    logNorm (IdeleGroup.principalIdele K
        (ringUnitToFieldUnit (K := K) u)).1 =
      NumberField.Units.logEmbedding K (Additive.ofMul u) := by
  ext w
  rw [logNorm, logEmbedding_component,
    norm_infiniteComponent_principalIdele]
  rfl

theorem logNorm_component_le {r : ℝ} (a : InfiniteIdeleGroup K)
    (h : ‖logNorm a‖ ≤ r)
    (w : {w : InfinitePlace K //
      w ≠ w₀ (K := K)}) :
    |logNorm a w| ≤ r := by
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (logNorm a) w).trans h

theorem sum_logNorm_eq_neg_distinguished
    (a : InfiniteIdeleGroup K)
    (ha : archimedeanNorm a = 1) :
    ∑ w, logNorm a w =
      -(w₀ (K := K)).mult *
        Real.log
          ‖((component (w₀ (K := K)) a :
              (w₀ (K := K)).Completionˣ) :
            (w₀ (K := K)).Completion)‖ := by
  have hprod :
      ∏ w : InfinitePlace K,
          ‖((component w a : w.Completionˣ) : w.Completion)‖ ^ w.mult =
        1 := by
    have h := congrArg
      (fun z : ℝ≥0ˣ ↦ (((z : ℝ≥0) : ℝ))) ha
    simpa only [archimedeanNorm_apply, Units.coe_prod,
      Units.val_pow_eq_pow_val, nnnormUnitHom_val, NNReal.coe_prod,
      NNReal.coe_pow, coe_nnnorm, Units.val_one, NNReal.coe_one] using h
  have hsum :
      ∑ w : InfinitePlace K,
          w.mult *
            Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ = 0 := by
    calc
      ∑ w : InfinitePlace K,
          w.mult *
            Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ =
          Real.log
            (∏ w : InfinitePlace K,
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ ^ w.mult) := by
              rw [Real.log_prod]
              · apply Finset.sum_congr rfl
                intro w _
                rw [Real.log_pow]
              · intro w _
                exact pow_ne_zero _ <|
                  norm_ne_zero_iff.mpr (component w a).ne_zero
      _ = 0 := by rw [hprod, Real.log_one]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K))] at hsum
  have hsum' :
      (∑ w : {w : InfinitePlace K // w ≠ w₀ (K := K)},
          w.1.mult *
            Real.log
              ‖((component w.1 a : w.1.Completionˣ) :
                w.1.Completion)‖) =
        -(w₀ (K := K)).mult *
          Real.log
            ‖((component (w₀ (K := K)) a :
                (w₀ (K := K)).Completionˣ) :
              (w₀ (K := K)).Completion)‖ := by
    simpa only [neg_mul] using
      (eq_neg_of_add_eq_zero_right hsum)
  simpa only [logNorm] using hsum'

theorem abs_log_norm_component_le
    {r : ℝ} (hr : 0 ≤ r) (a : InfiniteIdeleGroup K)
    (hlog : ‖logNorm a‖ ≤ r)
    (hnorm : archimedeanNorm a = 1)
    (w : InfinitePlace K) :
    |Real.log
        ‖((component w a : w.Completionˣ) : w.Completion)‖| ≤
      (Fintype.card (InfinitePlace K) : ℝ) * r := by
  have hmult :
      ∀ x : ℝ, 0 ≤ x → x ≤ w.mult * x := by
    intro x hx
    nth_rw 1 [← one_mul x]
    refine mul_le_mul ?_ le_rfl hx ?_
    all_goals
      rw [NumberField.InfinitePlace.mult]
      split_ifs <;> norm_num
  by_cases hw : w = w₀ (K := K)
  · have h := congrArg (‖·‖)
      (sum_logNorm_eq_neg_distinguished a hnorm).symm
    replace h := (le_of_eq h).trans (norm_sum_le _ _)
    simp_rw [norm_mul, norm_neg, Real.norm_eq_abs, Nat.abs_cast] at h
    refine (le_trans ?_ h).trans ?_
    · rw [← hw]
      exact hmult _ (abs_nonneg _)
    · refine (Finset.sum_le_card_nsmul _ _ _
          (fun v _ ↦ logNorm_component_le a hlog v)).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hr
      exact_mod_cast
        (Fintype.card_subtype_le
          (fun w : InfinitePlace K ↦ w ≠ w₀ (K := K)))
  · have h := logNorm_component_le a hlog ⟨w, hw⟩
    rw [logNorm, abs_mul, Nat.abs_cast] at h
    refine (le_trans ?_ h).trans ?_
    · exact hmult _ (abs_nonneg _)
    · nth_rw 1 [← one_mul r]
      exact mul_le_mul
        (Nat.one_le_cast.mpr Fintype.card_pos)
        le_rfl hr (Nat.cast_nonneg _)

theorem mem_annulus_of_logNorm_le
    {r : ℝ} (hr : 0 ≤ r) (a : InfiniteIdeleGroup K)
    (hlog : ‖logNorm a‖ ≤ r)
    (hnorm : archimedeanNorm a = 1) :
    a ∈ annulus (K := K)
      ((Fintype.card (InfinitePlace K) : ℝ) * r) := by
  rw [mem_annulus_iff]
  intro w
  let B := (Fintype.card (InfinitePlace K) : ℝ) * r
  have h :=
    abs_log_norm_component_le hr a hlog hnorm w
  have hnpos :
      0 <
        ‖((component w a : w.Completionˣ) :
          w.Completion)‖ :=
    norm_pos_iff.mpr (component w a).ne_zero
  have habs :
      -B ≤
          Real.log
            ‖((component w a : w.Completionˣ) :
              w.Completion)‖ ∧
        Real.log
            ‖((component w a : w.Completionˣ) :
              w.Completion)‖ ≤ B := by
    simpa only [B] using (abs_le.mp h)
  constructor
  · calc
      Real.exp (-B) ≤
          Real.exp
            (Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖) :=
        Real.exp_le_exp.mpr habs.1
      _ = ‖((component w a : w.Completionˣ) :
            w.Completion)‖ :=
        Real.exp_log hnpos
  · calc
      ‖((component w a : w.Completionˣ) :
          w.Completion)‖ =
          Real.exp
            (Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖) :=
        (Real.exp_log hnpos).symm
      _ ≤ Real.exp B := Real.exp_le_exp.mpr habs.2

def unitLatticeRealBasis :
    Module.Basis
      (Module.Free.ChooseBasisIndex ℤ
        (NumberField.Units.unitLattice K))
      ℝ (logSpace K) :=
  (Module.Free.chooseBasis ℤ
    (NumberField.Units.unitLattice K)).ofZLatticeBasis
      ℝ (NumberField.Units.unitLattice K)

def logFundamentalBound : ℝ :=
  ∑ i, ‖unitLatticeRealBasis (K := K) i‖

theorem logFundamentalBound_nonneg :
    0 ≤ logFundamentalBound (K := K) :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem exists_ringUnit_logNorm_le (a : InfiniteIdeleGroup K) :
    ∃ u : (𝓞 K)ˣ,
      ‖logNorm
          (a * (IdeleGroup.principalIdele K
            (ringUnitToFieldUnit (K := K) u)).1)‖ ≤
        logFundamentalBound (K := K) := by
  let b := unitLatticeRealBasis (K := K)
  let f := ZSpan.floor b (logNorm a)
  have hf :
      (f : logSpace K) ∈ NumberField.Units.unitLattice K := by
    have hspan :
        Submodule.span ℤ (Set.range (b :
          Module.Free.ChooseBasisIndex ℤ
              (NumberField.Units.unitLattice K) →
            logSpace K)) =
          NumberField.Units.unitLattice K := by
      dsimp [b, unitLatticeRealBasis]
      exact (Module.Free.chooseBasis ℤ
        (NumberField.Units.unitLattice K)).ofZLatticeBasis_span
          ℝ (NumberField.Units.unitLattice K)
    exact hspan.le f.property
  change (f : logSpace K) ∈
      Submodule.map
        (NumberField.Units.logEmbedding K).toIntLinearMap ⊤ at hf
  obtain ⟨u, -, hu⟩ := hf
  refine ⟨u.toMul⁻¹, ?_⟩
  have hinv :
      NumberField.Units.logEmbedding K
          (Additive.ofMul u.toMul⁻¹) =
        -(f : logSpace K) := by
    calc
      NumberField.Units.logEmbedding K
          (Additive.ofMul u.toMul⁻¹) =
          -NumberField.Units.logEmbedding K u := by
            rw [← map_neg]
            rfl
      _ = -(f : logSpace K) := congrArg Neg.neg hu
  rw [logNorm_mul, logNorm_principalRingUnit, hinv,
    ← sub_eq_add_neg, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le b (logNorm a)

end InfiniteIdeleGroup

namespace IdeleGroup

theorem principalRingUnit_mem_integralAtFinitePlaces
    (u : (𝓞 K)ˣ) :
    principalIdele K
        (InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u) ∈
      integralAtFinitePlaces (K := K) := by
  rw [← fractionalIdeal_ker, MonoidHom.mem_ker,
    fractionalIdeal_principalIdele]
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (algebraMap (𝓞 K) K (u : 𝓞 K)) =
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr u.isUnit,
    FractionalIdeal.coeIdeal_top]

theorem finite_absoluteNorm_eq_one_of_integral
    (a : FiniteIdeleGroup K)
    (ha : a ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    FiniteIdeleGroup.absoluteNorm a = 1 := by
  rw [FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm]
  have hfrac :
      FiniteIdeleGroup.fractionalIdeal a = 1 := by
    rw [← MonoidHom.mem_ker,
      FiniteIdeleGroup.fractionalIdeal_ker]
    exact ha
  rw [hfrac, map_one]

theorem archimedeanNorm_eq_one_of_normOne_integral
    (a : IdeleGroup K)
    (hnorm : a ∈ normOneSubgroup (K := K))
    (hintegral :
      a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    InfiniteIdeleGroup.archimedeanNorm a.1 = 1 := by
  have hfin :=
    finite_absoluteNorm_eq_one_of_integral a.2 hintegral
  change absoluteNorm a = 1 at hnorm
  rw [absoluteNorm_apply, hfin, one_mul] at hnorm
  exact inv_eq_one.mp hnorm

def compactIntegralNormOneSet : Set (IdeleGroup K) :=
  (InfiniteIdeleGroup.annulus (K := K)
      ((Fintype.card (InfinitePlace K) : ℝ) *
        InfiniteIdeleGroup.logFundamentalBound (K := K)) ×ˢ
    (FiniteIdeleGroup.integralSubgroup (K := K) :
      Set (FiniteIdeleGroup K))) ∩
  {a | InfiniteIdeleGroup.archimedeanNorm a.1 = 1}

theorem isCompact_compactIntegralNormOneSet :
    IsCompact (compactIntegralNormOneSet (K := K)) := by
  apply IsCompact.inter_right
  · exact
      (InfiniteIdeleGroup.isCompact_annulus
        ((Fintype.card (InfinitePlace K) : ℝ) *
          InfiniteIdeleGroup.logFundamentalBound (K := K))).prod
        (FiniteIdeleGroup.isCompact_integralSubgroup (K := K))
  · exact isClosed_singleton.preimage
      (InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst)

theorem mem_compactIntegralNormOneSet_iff (a : IdeleGroup K) :
    a ∈ compactIntegralNormOneSet (K := K) ↔
      a.1 ∈ InfiniteIdeleGroup.annulus (K := K)
          ((Fintype.card (InfinitePlace K) : ℝ) *
            InfiniteIdeleGroup.logFundamentalBound (K := K)) ∧
        a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) ∧
        InfiniteIdeleGroup.archimedeanNorm a.1 = 1 := by
  change
    ((a.1 ∈ InfiniteIdeleGroup.annulus (K := K)
          ((Fintype.card (InfinitePlace K) : ℝ) *
            InfiniteIdeleGroup.logFundamentalBound (K := K)) ∧
        a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) ∧
      InfiniteIdeleGroup.archimedeanNorm a.1 = 1) ↔ _
  tauto

theorem exists_compactIntegralNormOneSet_representative
    (a : IdeleGroup K)
    (hnorm : a ∈ normOneSubgroup (K := K))
    (hintegral :
      a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    ∃ b ∈ compactIntegralNormOneSet (K := K),
      QuotientGroup.mk' (principalSubgroup K) b =
        QuotientGroup.mk' (principalSubgroup K) a := by
  obtain ⟨u, hu⟩ :=
    InfiniteIdeleGroup.exists_ringUnit_logNorm_le a.1
  let p : IdeleGroup K :=
    principalIdele K
      (InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u)
  let b : IdeleGroup K := a * p
  have hpIntegral :
      p ∈ integralAtFinitePlaces (K := K) := by
    exact principalRingUnit_mem_integralAtFinitePlaces u
  have hbIntegral :
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) := by
    exact (integralAtFinitePlaces (K := K)).mul_mem hintegral
      hpIntegral
  have hpNorm :
      p ∈ normOneSubgroup (K := K) := by
    exact principalSubgroup_le_normOneSubgroup
      ⟨InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u, rfl⟩
  have hbNorm :
      b ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem hnorm hpNorm
  have hbArch :
      InfiniteIdeleGroup.archimedeanNorm b.1 = 1 :=
    archimedeanNorm_eq_one_of_normOne_integral b hbNorm hbIntegral
  have hbLog :
      ‖InfiniteIdeleGroup.logNorm b.1‖ ≤
        InfiniteIdeleGroup.logFundamentalBound (K := K) := by
    exact hu
  have hbAnnulus :
      b.1 ∈ InfiniteIdeleGroup.annulus (K := K)
        ((Fintype.card (InfinitePlace K) : ℝ) *
          InfiniteIdeleGroup.logFundamentalBound (K := K)) :=
    InfiniteIdeleGroup.mem_annulus_of_logNorm_le
      InfiniteIdeleGroup.logFundamentalBound_nonneg b.1 hbLog hbArch
  refine ⟨b,
    (mem_compactIntegralNormOneSet_iff b).mpr
      ⟨hbAnnulus, hbIntegral, hbArch⟩, ?_⟩
  change
    (QuotientGroup.mk' (principalSubgroup K)) (a * p) =
      (QuotientGroup.mk' (principalSubgroup K)) a
  rw [map_mul]
  have hpOne :
      QuotientGroup.mk' (principalSubgroup K) p = 1 := by
    apply (QuotientGroup.eq_one_iff p).mpr
    exact
      ⟨InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u, rfl⟩
  rw [hpOne]
  exact mul_one
    (QuotientGroup.mk' (principalSubgroup K) a)

def normOneIdealClassRepresentative
    (c : ClassGroup (𝓞 K)) : IdeleGroup K :=
  if h : ∃ a : IdeleGroup K,
      a ∈ normOneSubgroup (K := K) ∧ idealClass a = c then
    Classical.choose h
  else
    1

private theorem normOneIdealClassRepresentative_mem
    (c : ClassGroup (𝓞 K)) :
    normOneIdealClassRepresentative (K := K) c ∈
      normOneSubgroup (K := K) := by
  rw [normOneIdealClassRepresentative]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact (normOneSubgroup (K := K)).one_mem

private theorem idealClass_normOneIdealClassRepresentative
    (c : ClassGroup (𝓞 K))
    (h : ∃ a : IdeleGroup K,
      a ∈ normOneSubgroup (K := K) ∧ idealClass a = c) :
    idealClass (normOneIdealClassRepresentative (K := K) c) = c := by
  rw [normOneIdealClassRepresentative, dite_eq_left h]
  exact (Classical.choose_spec h).2

def normOneIdealClassRepresentativeSet : Set (IdeleGroup K) :=
  Set.range (normOneIdealClassRepresentative (K := K))

theorem isCompact_normOneIdealClassRepresentativeSet :
    IsCompact (normOneIdealClassRepresentativeSet (K := K)) := by
  apply Set.Finite.isCompact
  exact Set.finite_range _

theorem normOneIdealClassRepresentativeSet_subset_normOne :
    normOneIdealClassRepresentativeSet (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  rintro _ ⟨c, rfl⟩
  exact normOneIdealClassRepresentative_mem c

theorem exists_integral_normOne_reduction
    (a : IdeleGroup K)
    (ha : a ∈ normOneSubgroup (K := K)) :
    ∃ b : IdeleGroup K,
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) ∧
      b ∈ normOneSubgroup (K := K) ∧
      QuotientGroup.mk' (principalSubgroup K)
          (b * normOneIdealClassRepresentative
            (K := K) (idealClass a)) =
        QuotientGroup.mk' (principalSubgroup K) a := by
  let r :=
    normOneIdealClassRepresentative (K := K) (idealClass a)
  have hrNorm : r ∈ normOneSubgroup (K := K) :=
    normOneIdealClassRepresentative_mem (idealClass a)
  have hrClass : idealClass r = idealClass a :=
    idealClass_normOneIdealClassRepresentative
      (idealClass a) ⟨a, ha, rfl⟩
  let d : IdeleGroup K := a * r⁻¹
  have hdClass : idealClass d = 1 := by
    dsimp [d]
    rw [map_mul, map_inv, hrClass]
    exact mul_inv_cancel _
  have hdPrincipal :
      fractionalIdeal d ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
    change ClassGroup.mk K (fractionalIdeal d) = 1 at hdClass
    exact (classGroup_mk_eq_one_iff (fractionalIdeal d)).mp hdClass
  obtain ⟨x, hx⟩ := hdPrincipal
  let p : IdeleGroup K := principalIdele K x
  let b : IdeleGroup K := d * p⁻¹
  have hbIntegral :
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) := by
    change b ∈ integralAtFinitePlaces (K := K)
    rw [← fractionalIdeal_ker, MonoidHom.mem_ker]
    dsimp [b, p]
    rw [map_mul, map_inv, fractionalIdeal_principalIdele,
      hx, mul_inv_cancel]
  have hdNorm :
      d ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem ha
      ((normOneSubgroup (K := K)).inv_mem hrNorm)
  have hpNorm :
      p ∈ normOneSubgroup (K := K) :=
    principalSubgroup_le_normOneSubgroup ⟨x, rfl⟩
  have hbNorm :
      b ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem hdNorm
      ((normOneSubgroup (K := K)).inv_mem hpNorm)
  refine ⟨b, hbIntegral, hbNorm, ?_⟩
  apply QuotientGroup.eq_iff_div_mem.mpr
  change b * r * a⁻¹ ∈ principalSubgroup K
  refine ⟨x⁻¹, ?_⟩
  dsimp [b, d, p]
  rw [map_inv]
  symm
  calc
    a * r⁻¹ * (principalIdele K x)⁻¹ * r * a⁻¹ =
        (a * a⁻¹) * (r⁻¹ * r) * (principalIdele K x)⁻¹ := by
      ac_rfl
    _ = (principalIdele K x)⁻¹ := by simp

def compactNormOneClassCover : Set (IdeleGroup K) :=
  compactIntegralNormOneSet (K := K) *
    normOneIdealClassRepresentativeSet (K := K)

theorem isCompact_compactNormOneClassCover :
    IsCompact (compactNormOneClassCover (K := K)) :=
  by
    simpa [compactNormOneClassCover] using
      (isCompact_compactIntegralNormOneSet (K := K)).mul
        (isCompact_normOneIdealClassRepresentativeSet (K := K))

theorem compactIntegralNormOneSet_subset_normOne :
    compactIntegralNormOneSet (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  intro a ha
  rw [mem_compactIntegralNormOneSet_iff] at ha
  have hfin :=
    finite_absoluteNorm_eq_one_of_integral a.2 ha.2.1
  change absoluteNorm a = 1
  rw [absoluteNorm_apply, hfin, ha.2.2, inv_one, mul_one]

theorem compactNormOneClassCover_subset_normOne :
    compactNormOneClassCover (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  rintro z ⟨b, hb, r, hr, rfl⟩
  exact (normOneSubgroup (K := K)).mul_mem
    (compactIntegralNormOneSet_subset_normOne hb)
    (normOneIdealClassRepresentativeSet_subset_normOne hr)

end IdeleGroup

namespace IdeleClassGroup

theorem image_compactNormOneClassCover :
    (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)) ''
        IdeleGroup.compactNormOneClassCover (K := K) =
      (normOneSubgroup (K := K) : Set (IdeleClassGroup K)) := by
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mk_mem_normOneSubgroup_iff (K := K) a).mpr
      (IdeleGroup.compactNormOneClassCover_subset_normOne ha)
  · intro hq
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (IdeleGroup.principalSubgroup K) q
    have ha :
        a ∈ IdeleGroup.normOneSubgroup (K := K) :=
      (mk_mem_normOneSubgroup_iff a).mp hq
    obtain ⟨b, hbIntegral, hbNorm, hbClass⟩ :=
      IdeleGroup.exists_integral_normOne_reduction a ha
    obtain ⟨c, hcCompact, hcClass⟩ :=
      IdeleGroup.exists_compactIntegralNormOneSet_representative
        b hbNorm hbIntegral
    let r : IdeleGroup K :=
      IdeleGroup.normOneIdealClassRepresentative
        (K := K) (IdeleGroup.idealClass a)
    refine ⟨c * r, ?_, ?_⟩
    · exact
        ⟨c, hcCompact, r,
          ⟨IdeleGroup.idealClass a, rfl⟩, rfl⟩
    · calc
        QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (c * r) =
            QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) c *
              QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) r := by
                  rw [map_mul]
        _ =
            QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) b *
              QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) r := by
                  rw [hcClass]
        _ =
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) (b * r) := by
                rw [map_mul]
        _ =
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) a := hbClass

theorem normOneSubgroup_isCompact :
    IsCompact
      ((normOneSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) := by
  rw [← image_compactNormOneClassCover (K := K)]
  exact
    (IdeleGroup.isCompact_compactNormOneClassCover (K := K)).image
      QuotientGroup.continuous_mk

instance normOneSubgroupCompactSpace :
    CompactSpace (normOneSubgroup (K := K)) :=
  isCompact_iff_compactSpace.mp
    (normOneSubgroup_isCompact (K := K))

end IdeleClassGroup
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.LocalClassFieldAxiom
section
namespace LocalClassFieldTheory
open CyclicCohomology ClassFormation

open LocalFieldTheory

noncomputable section

open CategoryTheory

private theorem galoisAmbientUnits_satisfiesClassFieldAxiom
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω) := by
  rintro ⟨K, hKfinite⟩
  rintro ⟨L, hLK, hnormal, hfinite, g, hg⟩
  let := hKfinite
  let := hnormal
  let := hfinite
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let : Fintype Q := Fintype.ofFinite Q
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω hLK
  let : FiniteDimensional k F :=
    abstractFixedField_finiteDimensional k Ω K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKfinite hfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois k Ω K L hLK hnormal
  let eQ : Q ≃* Gal(E / F) :=
    abstractExtensionQuotientEquivGaloisGroup k Ω K L hLK hnormal
  let g' : Gal(E / F) := eQ g
  have hg' : ∀ σ : Gal(E / F), σ ∈ Subgroup.zpowers g' :=
    map_cyclicGenerator eQ g hg
  have hUnitsTateCard := finiteTowerUnits_tate_card_of_generator k F E g' hg'

  let : IsCyclic Q := CyclicCohomology.isCyclic_of_generator g hg
  let : CommGroup Q := IsCyclic.commGroup
  let : IsCyclic (Gal(E / F)) :=
    CyclicCohomology.isCyclic_of_generator g' hg'
  let : CommGroup (Gal(E / F)) := IsCyclic.commGroup
  let M := extensionFixedRepresentation
    (galoisAmbientUnitsRep k Ω) K L hLK hnormal
  let U := Rep.ofAlgebraAutOnUnits F E
  let eM : M ≅
      Rep.res eQ.toMonoidHom U :=
    abstractExtensionFixedRepresentationIsoUnitsRes
      k Ω K L hLK hnormal
  let eH0 :
      (Rep.FiniteCyclicGroup.normHomCompSub M g).homology ≅
        (Rep.FiniteCyclicGroup.normHomCompSub U g').homology :=
    (normHomCompSubHomologyIsoOfRepIso eM g) ≪≫
      normHomCompSubHomologyResEquivIso eQ U g
  let eHm1 :
      (Rep.FiniteCyclicGroup.subCompNormHom M g).homology ≅
        (Rep.FiniteCyclicGroup.subCompNormHom U g').homology :=
    (subCompNormHomHomologyIsoOfRepIso eM g) ≪≫
      subCompNormHomHomologyResEquivIso eQ U g
  let eTateH0 :
      tateCohomology M 0 ≅ tateCohomology U 0 :=
    TateCohomology.isoFiniteCyclicZero M g hg ≪≫ eH0 ≪≫
      (TateCohomology.isoFiniteCyclicZero U g' hg').symm
  let eTateHm1 :
      tateCohomology M (-1) ≅ tateCohomology U (-1) :=
    TateCohomology.isoFiniteCyclicNegOne M g hg ≪≫ eHm1 ≪≫
      (TateCohomology.isoFiniteCyclicNegOne U g' hg').symm
  let : Finite (tateCohomology U 0) :=
    hUnitsTateCard.finiteH0
  have hUTateMinusOneZero :
      Limits.IsZero (tateCohomology U (-1)) :=
    hilbert90_unitsTateHminusOne_isZero F E g' hg'
  let : Subsingleton (tateCohomology U (-1)) :=
    ModuleCat.subsingleton_of_isZero hUTateMinusOneZero
  let : Finite (tateCohomology U (-1)) := by infer_instance
  let : Finite (tateCohomology M 0) :=
    Finite.of_equiv (tateCohomology U 0) eTateH0.symm.toLinearEquiv.toEquiv
  let : Finite (tateCohomology M (-1)) :=
    Finite.of_equiv (tateCohomology U (-1)) eTateHm1.symm.toLinearEquiv.toEquiv
  have hH0actual :
      Nat.card (tateCohomology U 0) =
        Module.finrank F E :=
    hUnitsTateCard.cardH0
  have hHm1actual :
      Nat.card (tateCohomology U (-1)) = 1 :=
    hUnitsTateCard.cardHminusOne
  refine
    { finiteTateHZero := by
        change Finite (tateCohomology M 0)
        infer_instance
      finiteTateHMinusOne := by
        change Finite (tateCohomology M (-1))
        infer_instance
      tateHZero_card := ?_
      tateHMinusOne_card := ?_ }
  · change Nat.card
      (tateCohomology M 0) =
        ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ)
    calc
      Nat.card (tateCohomology M 0) =
          Nat.card (tateCohomology U 0) :=
        Nat.card_congr eTateH0.toLinearEquiv.toEquiv
      _ = Module.finrank F E := hH0actual
      _ = ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ) :=
        (finiteAbstractExtension_degree_eq_finrank
          k Ω K L hLK hnormal hKfinite hfinite).symm
  · change Nat.card
      (tateCohomology M (-1)) = 1
    calc
      Nat.card (tateCohomology M (-1)) =
          Nat.card (tateCohomology U (-1)) :=
        Nat.card_congr eTateHm1.toLinearEquiv.toEquiv
      _ = 1 := hHm1actual

theorem separableClosureUnits_isClassFormation
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k (SeparableClosure k)) :=
  galoisAmbientUnits_satisfiesClassFieldAxiom k (SeparableClosure k)

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.Analytic.DenominatorValuation
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

abbrev coherentWithZeroMultiplicativeIntGroup :
    LinearOrderedCommGroupWithZero
      (WithZero (Multiplicative ℤ)) where
  __ :=
    (inferInstance :
      LinearOrderedCommMonoidWithZero
        (WithZero (Multiplicative ℤ)))
  __ :=
    (inferInstance :
      CommGroupWithZero
        (WithZero (Multiplicative ℤ)))

def ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    LocalField.{u, 0} K where
  toCompleteDVF :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      instValueGroup := coherentWithZeroMultiplicativeIntGroup
      valuation := v
      instCompleteDiscrete := inferInstance }
  residueFinite := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance

def ramificationIndexOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] : ℕ :=
  Int.toNat
    (-WithZero.log
      (v ((ofWithZeroValuation v).residueCharacteristic : K)))

theorem ramificationIndexOfWithZeroValuation_intCast
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    (ramificationIndexOfWithZeroValuation v : ℤ) =
      -WithZero.log
        (v ((ofWithZeroValuation v).residueCharacteristic : K)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 hpK
  have hpv_lt :
      v (F.residueCharacteristic : K) <
        (1 : WithZero (Multiplicative ℤ)) := by
    exact F.valuation_natCast_residueCharacteristic_lt_one
  have hlogneg :
      WithZero.log (v (F.residueCharacteristic : K)) < (0 : ℤ) := by
    have hloglt :
        WithZero.log (v (F.residueCharacteristic : K)) <
          WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_lt_log hpv_ne one_ne_zero]
      exact hpv_lt
    simpa using hloglt
  have hnonneg :
      0 ≤ -WithZero.log (v (F.residueCharacteristic : K)) :=
    (neg_pos.mpr hlogneg).le
  simpa [ramificationIndexOfWithZeroValuation, F] using
    Int.toNat_of_nonneg hnonneg

theorem ramificationIndexOfWithZeroValuation_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    0 < ramificationIndexOfWithZeroValuation v := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 hpK
  have hpv_lt :
      v (F.residueCharacteristic : K) <
        (1 : WithZero (Multiplicative ℤ)) := by
    exact F.valuation_natCast_residueCharacteristic_lt_one
  have hlogneg :
      WithZero.log (v (F.residueCharacteristic : K)) < (0 : ℤ) := by
    have hloglt :
        WithZero.log (v (F.residueCharacteristic : K)) <
          WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_lt_log hpv_ne one_ne_zero]
      exact hpv_lt
    simpa using hloglt
  have heInt :
      (0 : ℤ) < (ramificationIndexOfWithZeroValuation v : ℤ) := by
    rw [ramificationIndexOfWithZeroValuation_intCast v]
    exact neg_pos.mpr hlogneg
  exact_mod_cast heInt

theorem valuation_residueCharacteristic_eq_exp_neg_ramificationIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    v ((ofWithZeroValuation v).residueCharacteristic : K) =
      WithZero.exp (-(ramificationIndexOfWithZeroValuation v : ℤ)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 hpK
  have hpv_ne' :
      v ((ofWithZeroValuation v).residueCharacteristic : K) ≠ 0 := by
    simpa [F] using hpv_ne
  calc
    v ((ofWithZeroValuation v).residueCharacteristic : K) =
        WithZero.exp
          (WithZero.log
            (v ((ofWithZeroValuation v).residueCharacteristic : K))) :=
      (WithZero.exp_log hpv_ne').symm
    _ = WithZero.exp (-(ramificationIndexOfWithZeroValuation v : ℤ)) := by
      rw [ramificationIndexOfWithZeroValuation_intCast v]
      simp

theorem valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) (hm : m ≠ 0) :
    v (m : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat (ofWithZeroValuation v).residueCharacteristic m : ℤ))) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let e : ℕ := ramificationIndexOfWithZeroValuation v
  let k : ℕ := padicValNat p m
  let a : ℕ := m / p ^ k
  let : Fact p.Prime := by
    dsimp [p]
    infer_instance
  have hpow : p ^ k ∣ m := by
    simpa only [k, Nat.padicValNat_def] using pow_multiplicity_dvd p m
  have hmfac : p ^ k * a = m := by
    exact Nat.mul_div_cancel' hpow
  have ha : ¬ p ∣ a := by
    intro hpa
    have hnot : ¬ p ^ (k + 1) ∣ m := by
      simpa [k, Nat.padicValNat_def] using
        (pow_succ_multiplicity_not_dvd (p := p) hm)
    apply hnot
    rcases hpa with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      m = p ^ k * a := hmfac.symm
      _ = p ^ k * (p * b) := by rw [hb]
      _ = p ^ (k + 1) * b := by rw [pow_succ]; ac_rfl
  have hpVal :
      v (p : K) = WithZero.exp (-(e : ℤ)) := by
    simpa [F, p, e] using
      valuation_residueCharacteristic_eq_exp_neg_ramificationIndex v
  have haVal : v (a : K) = 1 := by
    change F.toCompleteDVF.valuation (a : K) = 1
    exact F.valuation_natCast_eq_one_of_not_residueCharacteristic_dvd ha
  have hmK : (m : K) = (p : K) ^ k * (a : K) := by
    exact_mod_cast hmfac.symm
  calc
    v (m : K) = v ((p : K) ^ k * (a : K)) := by rw [hmK]
    _ = v (p : K) ^ k * v (a : K) := by rw [v.map_mul, v.map_pow]
    _ = WithZero.exp (-(e : ℤ)) ^ k := by rw [hpVal, haVal, mul_one]
    _ = WithZero.exp (k • (-(e : ℤ))) := by
      rw [WithZero.exp_nsmul]
    _ = WithZero.exp (-((e : ℤ) * (k : ℤ))) := by
      congr 1
      simp [mul_comm]
    _ = WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat (ofWithZeroValuation v).residueCharacteristic m : ℤ))) := by
      rfl

theorem valuation_natCast_succ_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) :
    v ((m + 1 : ℕ) : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat
            (ofWithZeroValuation v).residueCharacteristic (m + 1) : ℤ))) :=
  valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    v (m + 1) (Nat.succ_ne_zero m)

theorem valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) :
    v ((m.factorial : ℕ) : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat
            (ofWithZeroValuation v).residueCharacteristic m.factorial : ℤ))) :=
  valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    v m.factorial (Nat.factorial_ne_zero m)

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.Ramification.GaloisValuation.IntermediateFieldRestriction
section
noncomputable section

namespace RamificationTheory

universe u v

variable {K : Type u} {Omega : Type v}
  [Field K] [Field Omega] [Algebra K Omega]

noncomputable def intermediateFieldRestrictNormalHom
    (E F : IntermediateField K Omega) (hEF : E ≤ F) [Normal K E] :
    (F ≃ₐ[K] F) →* (E ≃ₐ[K] E) := by
  letI : Algebra E F :=
    RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  exact AlgEquiv.restrictNormalHom E

theorem intermediateFieldRestrictNormalHom_apply_val
    (E F : IntermediateField K Omega) (hEF : E ≤ F) [Normal K E]
    (sigma : F ≃ₐ[K] F) (x : E) :
    E.val (intermediateFieldRestrictNormalHom E F hEF sigma x) =
      F.val (sigma (IntermediateField.inclusion hEF x)) := by
  let : Algebra E F :=
    RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  have h := AlgEquiv.restrictNormal_commutes sigma E x
  exact congrArg F.val h

end RamificationTheory
end
end

