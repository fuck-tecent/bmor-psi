import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book086GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book087GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book088GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book089AlgebraicNumberTheory

-- ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.Continuity
section
open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

theorem finitePlace_normUnits_mem_integerUnits
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀})
    (z : (W.1.adicCompletionIntegers L).units) :
    letI : Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.1.adicCompletion L)
        ((W.1.adicCompletionIntegers L).units.subtype z) ∈
      (v₀.adicCompletionIntegers K).units := by
  let : Algebra
      (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  apply
    (FiniteIdeleGroup.localOrder_eq_zero_iff v₀
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.1.adicCompletion L)
        ((W.1.adicCompletionIntegers L).units.subtype z))).mp
  rw [FiniteIdeleGroup.localOrder_normUnits]
  rw [(FiniteIdeleGroup.localOrder_eq_zero_iff W.1
    ((W.1.adicCompletionIntegers L).units.subtype z)).mpr z.property]
  simp

omit [FiniteDimensional K L] in
private theorem finitePlace_normUnits_continuous
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀}) :
    letI : Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    Continuous
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.1.adicCompletion L)) := by
  let : Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  let : IsScalarTower
      K (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    finitePlaceAdicCompletionMap_isScalarTower K L v₀ W
  let : ContinuousSMul
      (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (by
      change Continuous (finitePlaceAdicCompletionMap K L v₀ W)
      exact finitePlaceAdicCompletionMap_continuous K L v₀ W)
  let : FiniteDimensional
      (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    inferInstance
  let : NontriviallyNormedField (v₀.adicCompletion K) :=
    NontriviallyNormedField.ofNormNeOne (by
      obtain ⟨ϖ, hϖ⟩ :=
        IsDiscreteValuationRing.exists_irreducible
          (v₀.adicCompletionIntegers K)
      refine ⟨(ϖ : v₀.adicCompletion K), ?_, ?_⟩
      · intro h
        exact hϖ.ne_zero (Subtype.ext h)
      · exact ne_of_lt (RayClass.local_irreducible_norm_lt_one v₀ hϖ))
  exact
    LocalFieldTheory.normUnits_continuous_of_finiteDimensional
      (v₀.adicCompletion K) (W.1.adicCompletion L)

private noncomputable def integralFiniteNormComponents
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    ∀ v₀ : HeightOneSpectrum (𝓞 K),
      (v₀.adicCompletionIntegers K).units :=
  fun v₀ => by
    classical
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK0 : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK0
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    refine
      ⟨∏ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L)
          ((W.1.adicCompletionIntegers L).units.subtype (a.2 W.1)), ?_⟩
    exact
      Subgroup.prod_mem
        (v₀.adicCompletionIntegers K).units
        (t := Finset.univ)
        (f := fun W : {W : HeightOneSpectrum (𝓞 L) //
            finitePlaceBelow (K := K) W = v₀} =>
          LocalFieldTheory.normUnits
            (v₀.adicCompletion K) (W.1.adicCompletion L)
            ((W.1.adicCompletionIntegers L).units.subtype (a.2 W.1)))
        (fun W _ =>
          finitePlace_normUnits_mem_integerUnits
            (K := K) (L := L) v₀ W (a.2 W.1))

private theorem integralFiniteNormComponents_continuous :
    Continuous (integralFiniteNormComponents K L) := by
  rw [continuous_pi_iff]
  intro v₀
  apply continuous_induced_rng.mpr
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK0 : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  apply continuous_finsetProd Finset.univ
  intro W _
  exact
    (finitePlace_normUnits_continuous
      (K := K) (L := L) v₀ W).comp
      (continuous_subtype_val.comp
        ((continuous_apply W.1).comp continuous_snd))

private noncomputable def integralInfiniteNormComponents
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    ∀ v₀ : InfinitePlace K, v₀.Completionˣ :=
  fun v₀ => by
    classical
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀},
        W.1.1.LiesOver v₀.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    letI : ∀ W : {W : InfinitePlace L //
        infinitePlaceBelow (K := K) W = v₀},
        Algebra v₀.Completion W.1.Completion :=
      fun W =>
        (NumberField.LiesOver.instAlgebraCompletion v₀ W.1)
    exact
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          v₀.Completion W.1.Completion
          (ContinuousMulEquiv.piUnits a.1 W.1)

omit [NumberField L] in

private theorem infinitePlace_normUnits_continuous
    (v₀ : InfinitePlace K)
    (W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v₀}) :
    letI : W.1.1.LiesOver v₀.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    letI : Algebra v₀.Completion W.1.Completion :=
      (NumberField.LiesOver.instAlgebraCompletion v₀ W.1)
    Continuous
      (LocalFieldTheory.normUnits v₀.Completion W.1.Completion) := by
  let : W.1.1.LiesOver v₀.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : Algebra v₀.Completion W.1.Completion :=
    (NumberField.LiesOver.instAlgebraCompletion v₀ W.1)
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.1.isReal_or_isComplex with hWReal | hWComplex
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hWReal
      let eBaseUnits : v₀.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eBase.toMulEquiv
      let eExtensionUnits : W.1.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W.1)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W.1 hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℝ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.1.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hvReal z =
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hWReal ((algebraMap v₀.Completion W.1.Completion) z)
        apply Complex.ofReal_injective
        simpa only [
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W.1 (v := v₀)).symm
      have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
        change Continuous (Units.map eBase.symm.toMonoidHom)
        simpa only [eBase] using
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hvReal).symm.continuous.units_map _
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        refine
          ((InfinitePlace.Completion.isometryEquivRealOfIsReal hWReal).continuous.units_map _).congr ?_
        intro x
        apply Units.ext
        rfl
      have hNormEq :
          (fun x : W.1.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
              LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalClassFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℝ (eExtensionUnits x))) := by
            simp
      change Continuous (fun x : W.1.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.1.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℝ ℝ).comp
          hExtensionUnitsContinuous)
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let eBaseUnits : v₀.Completionˣ ≃* ℝˣ :=
        Units.mapEquiv eBase.toMulEquiv
      let eExtensionUnits : W.1.Completionˣ ≃* ℂˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W.1)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W.1 hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.1.Completion) := by
        ext z
        simp [eBase, eExtension]
      have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
        change Continuous (Units.map eBase.symm.toMonoidHom)
        simpa only [eBase] using
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hvReal).symm.continuous.units_map _
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        refine
          ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hWComplex).continuous.units_map _).congr ?_
        intro x
        apply Units.ext
        rfl
      have hNormEq :
          (fun x : W.1.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
              LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalClassFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℝ ℂ (eExtensionUnits x))) := by
            simp
      change Continuous (fun x : W.1.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.1.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℝ ℂ).comp
          hExtensionUnitsContinuous)
  · have hWComplex : W.1.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under W.1 hvComplex
    let eBase :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvComplex
    let eBaseUnits : v₀.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv eBase.toMulEquiv
    have hBaseUnitsContinuous : Continuous eBaseUnits.symm := by
      change Continuous (Units.map eBase.symm.toMonoidHom)
      simpa only [eBase] using
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvComplex).symm.continuous.units_map _
    rcases
        InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq
          W.1 v₀ with hEmbedding | hConjugate
    · let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let eExtensionUnits : W.1.Completionˣ ≃* ℂˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver W.1.embedding v₀.embedding :=
        ⟨hEmbedding⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W.1)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_extensionEmbedding W.1 v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.1.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbedding v₀ z =
            InfinitePlace.Completion.extensionEmbedding W.1
              ((algebraMap v₀.Completion W.1.Completion) z)
        exact
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W.1 (v := v₀)).symm
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        refine
          ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hWComplex).continuous.units_map _).congr ?_
        intro x
        apply Units.ext
        rfl
      have hNormEq :
          (fun x : W.1.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
              LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalClassFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x))) := by
            simp
      change Continuous (fun x : W.1.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.1.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℂ ℂ).comp
          hExtensionUnitsContinuous)
    · let eExtension :=
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex).trans
          (starRingAut (R := ℂ))
      let eExtensionUnits : W.1.Completionˣ ≃* ℂˣ :=
        Units.mapEquiv eExtension.toMulEquiv
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate W.1.embedding) v₀.embedding :=
        ⟨hConjugate⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate
              (InfinitePlace.Completion.extensionEmbedding W.1))
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_conjugate_extensionEmbedding W.1 v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.1.Completion) := by
        ext z
        simp [eBase, eExtension, ← ComplexEmbedding.conjugate_coe_eq]
      have hExtensionContinuous : Continuous eExtension := by
        refine
          (InfinitePlace.Completion.isometry_extensionEmbedding W.1).continuous.star.congr ?_
        intro x
        change
          star (InfinitePlace.Completion.extensionEmbedding W.1 x) =
            star (InfinitePlace.Completion.extensionEmbedding W.1 x)
        rfl
      have hExtensionUnitsContinuous : Continuous eExtensionUnits := by
        change Continuous (Units.map eExtension.toMonoidHom)
        exact hExtensionContinuous.units_map _
      have hNormEq :
          (fun x : W.1.Completionˣ =>
            LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
            fun x =>
              eBaseUnits.symm
                (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x)) := by
        funext x
        apply eBaseUnits.injective
        calc
          eBaseUnits (LocalFieldTheory.normUnits v₀.Completion W.1.Completion x) =
              LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x) := by
            simpa only [eBaseUnits, eExtensionUnits] using
              (LocalClassFieldTheory.normUnits_map_ringEquiv
                eBase eExtension hCompatible x)
          _ = eBaseUnits
              (eBaseUnits.symm
                (LocalFieldTheory.normUnits ℂ ℂ (eExtensionUnits x))) := by
            simp
      change Continuous (fun x : W.1.Completionˣ =>
        LocalFieldTheory.normUnits v₀.Completion W.1.Completion x)
      rw [hNormEq]
      exact hBaseUnitsContinuous.comp
        ((LocalFieldTheory.normUnits_continuous_of_finiteDimensional ℂ ℂ).comp
          hExtensionUnitsContinuous)

private theorem integralInfiniteNormComponents_continuous :
    Continuous (integralInfiniteNormComponents K L) := by
  rw [continuous_pi_iff]
  intro v₀
  classical
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v₀},
      W.1.1.LiesOver v₀.1 :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v₀},
      Algebra v₀.Completion W.1.Completion :=
    fun W =>
      (NumberField.LiesOver.instAlgebraCompletion v₀ W.1)
  apply continuous_finsetProd Finset.univ
  intro W _
  exact
    (infinitePlace_normUnits_continuous
      (K := K) (L := L) v₀ W).comp
      ((continuous_apply W.1).comp
        (ContinuousMulEquiv.piUnits.continuous.comp continuous_fst))

private def integralIdeleEmbedding
    (F : Type w) [Field F] [NumberField F] :
    (InfiniteIdeleGroup F ×
        (∀ v₀ : HeightOneSpectrum (𝓞 F),
          (v₀.adicCompletionIntegers F).units)) →
      IdeleGroup F :=
  Prod.map id
    (RestrictedProduct.structureMap
      (fun v₀ : HeightOneSpectrum (𝓞 F) =>
        (v₀.adicCompletion F)ˣ)
      (fun v₀ : HeightOneSpectrum (𝓞 F) =>
        ((v₀.adicCompletionIntegers F).units :
          Set (v₀.adicCompletion F)ˣ))
      Filter.cofinite)

private theorem integralIdeleEmbedding_isOpenEmbedding
    (F : Type w) [Field F] [NumberField F] :
    Topology.IsOpenEmbedding (integralIdeleEmbedding F) := by
  exact
    Topology.IsOpenEmbedding.id.prodMap
      (RestrictedProduct.isOpenEmbedding_structureMap
        (isOpen_finiteLocalUnits F))

private theorem norm_integralIdeleEmbedding_finite
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    (norm K L (integralIdeleEmbedding L a)).2 =
      RestrictedProduct.structureMap
        (fun v₀ : HeightOneSpectrum (𝓞 K) =>
          (v₀.adicCompletion K)ˣ)
        (fun v₀ : HeightOneSpectrum (𝓞 K) =>
          ((v₀.adicCompletionIntegers K).units :
            Set (v₀.adicCompletion K)ˣ))
        Filter.cofinite
        (integralFiniteNormComponents K L a) := by
  classical
  apply RestrictedProduct.ext
  intro v₀
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK0 : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  change
    finiteComponent v₀
        (norm K L (integralIdeleEmbedding L a)) =
      ∏ W : {W : HeightOneSpectrum (𝓞 L) //
          finitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L)
          ((W.1.adicCompletionIntegers L).units.subtype (a.2 W.1))
  rw [finiteComponent_norm_eq_prod]
  rfl

private theorem norm_integralIdeleEmbedding_infinite
    (a :
      InfiniteIdeleGroup L ×
        (∀ W : HeightOneSpectrum (𝓞 L),
          (W.adicCompletionIntegers L).units)) :
    (norm K L (integralIdeleEmbedding L a)).1 =
      ContinuousMulEquiv.piUnits.symm
        (integralInfiniteNormComponents K L a) := by
  classical
  apply ContinuousMulEquiv.piUnits.injective
  funext v₀
  let : ∀ W : {W : InfinitePlace L //
      infinitePlaceBelow (K := K) W = v₀},
      W.1.1.LiesOver v₀.1 :=
    fun W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  let vK := v₀.1
  let hvK : vK.IsNontrivial := v₀.isNontrivial
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  change
    infiniteComponent v₀
        (norm K L (integralIdeleEmbedding L a)) =
      ∏ W : {W : InfinitePlace L //
          infinitePlaceBelow (K := K) W = v₀},
        LocalFieldTheory.normUnits
          v₀.Completion W.1.Completion
          (ContinuousMulEquiv.piUnits a.1 W.1)
  rw [infiniteComponent_norm_eq_prod]
  let eAbove :=
    infinitePlaceAboveEquivExtension (K := K) (L := L) v₀
  have hUniv :
      @Finset.univ
          {W : InfinitePlace L //
            infinitePlaceBelow (K := K) W = v₀}
          (Fintype.ofEquiv (AbsoluteValueExtension v₀.1 L) eAbove.symm) =
        @Finset.univ
          {W : InfinitePlace L //
            infinitePlaceBelow (K := K) W = v₀}
          (Subtype.fintype fun W =>
            infinitePlaceBelow (K := K) W = v₀) := by
    ext W
    simp
  rw [hUniv]
  rfl

private theorem norm_comp_integralIdeleEmbedding_continuous :
    Continuous
      ((norm K L : IdeleGroup L → IdeleGroup K) ∘
        integralIdeleEmbedding L) := by
  let target :
      (InfiniteIdeleGroup L ×
          (∀ W : HeightOneSpectrum (𝓞 L),
            (W.adicCompletionIntegers L).units)) →
        IdeleGroup K :=
    fun a =>
      (ContinuousMulEquiv.piUnits.symm
          (integralInfiniteNormComponents K L a),
        RestrictedProduct.structureMap
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            (v₀.adicCompletion K)ˣ)
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            ((v₀.adicCompletionIntegers K).units :
              Set (v₀.adicCompletion K)ˣ))
          Filter.cofinite
          (integralFiniteNormComponents K L a))
  have hInfinite :
      Continuous (fun a =>
        ContinuousMulEquiv.piUnits.symm
          (integralInfiniteNormComponents K L a)) :=
    ContinuousMulEquiv.piUnits.symm.continuous.comp
      (integralInfiniteNormComponents_continuous K L)
  have hFinite :
      Continuous (fun a =>
        RestrictedProduct.structureMap
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            (v₀.adicCompletion K)ˣ)
          (fun v₀ : HeightOneSpectrum (𝓞 K) =>
            ((v₀.adicCompletionIntegers K).units :
              Set (v₀.adicCompletion K)ˣ))
          Filter.cofinite
          (integralFiniteNormComponents K L a)) :=
    (RestrictedProduct.isOpenEmbedding_structureMap
      (isOpen_finiteLocalUnits K)).continuous.comp
        (integralFiniteNormComponents_continuous K L)
  have hTarget : Continuous target :=
    hInfinite.prodMk hFinite
  rw [show
      ((norm K L : IdeleGroup L → IdeleGroup K) ∘
          integralIdeleEmbedding L) = target by
    funext a
    apply Prod.ext
    · exact norm_integralIdeleEmbedding_infinite K L a
    · exact norm_integralIdeleEmbedding_finite K L a]
  exact hTarget

theorem norm_continuous :
    Continuous (norm K L) := by
  have hChartAt :
      ContinuousAt
        ((norm K L : IdeleGroup L → IdeleGroup K) ∘
          integralIdeleEmbedding L)
        (1 :
          InfiniteIdeleGroup L ×
            (∀ W : HeightOneSpectrum (𝓞 L),
              (W.adicCompletionIntegers L).units)) :=
    (norm_comp_integralIdeleEmbedding_continuous K L).continuousAt
  have hAt :
      ContinuousAt (norm K L) (1 : IdeleGroup L) := by
    have hAtChart :
        ContinuousAt (norm K L)
          (integralIdeleEmbedding L
            (1 :
              InfiniteIdeleGroup L ×
                (∀ W : HeightOneSpectrum (𝓞 L),
                  (W.adicCompletionIntegers L).units))) :=
      ((integralIdeleEmbedding_isOpenEmbedding L).continuousAt_iff
        (g := (norm K L : IdeleGroup L → IdeleGroup K))).mp hChartAt
    have hOne :
        integralIdeleEmbedding L
          (1 :
            InfiniteIdeleGroup L ×
              (∀ W : HeightOneSpectrum (𝓞 L),
                (W.adicCompletionIntegers L).units)) =
          (1 : IdeleGroup L) := by
      apply Prod.ext
      · rfl
      · apply RestrictedProduct.ext
        intro W
        rfl
    rw [hOne] at hAtChart
    exact hAtChart
  exact continuous_of_continuousAt_one (norm K L) hAt

noncomputable def ideleNormContinuousMonoidHom :
    IdeleGroup L →ₜ* IdeleGroup K where
  __ := norm K L
  continuous_toFun := norm_continuous K L

@[simp]
theorem ideleNormContinuousMonoidHom_apply
    (a : IdeleGroup L) :
    ideleNormContinuousMonoidHom K L a = norm K L a :=
  rfl

end IdeleGroup

end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.ChangedLevelCompositum
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

abbrev standardLubinTateChangedLevelCompositumField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  standardLubinTateLevelField hπ n ⊔
    standardLubinTateChangedLevelField hπ u n

theorem standardLubinTateChangedLevelCompositumField_finiteDimensional
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    FiniteDimensional K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K L' :=
    standardLubinTateLevelField_finiteDimensional hπ' n
  exact L.finiteDimensional_sup L'

theorem standardLubinTateChangedLevelCompositumField_isSeparable
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra.IsSeparable K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K L' :=
    standardLubinTateLevelField_finiteDimensional hπ' n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let : IsGalois K L' :=
    standardLubinTateLevelField_isGalois (F := F) hπ' n
  infer_instance

theorem standardLubinTateChangedLevelCompositumField_isGalois
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IsGalois K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let : IsGalois K L' :=
    standardLubinTateLevelField_isGalois (F := F) hπ' n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  exact
    { to_isSeparable := inferInstance
      to_normal := inferInstance }

public theorem
    standardLubinTateChangedLevelCompositumCompleteDVFData_exists
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ∃ target : CompleteDVF.{u, 0}
        (standardLubinTateChangedLevelCompositumField hπ u n),
      ∃ hExt :
          F.toCompleteDVF.valuation.HasExtension target.valuation,
        letI :
            F.toCompleteDVF.valuation.HasExtension target.valuation :=
          hExt
        IsIntegralClosure target.valuationSubring F.valuationSubring
            (standardLubinTateChangedLevelCompositumField hπ u n) ∧
          degree F.toCompleteDVF.toDVF target.toDVF =
            ramificationIndex F.toCompleteDVF.toDVF target.toDVF *
              residueDegree F.toCompleteDVF.toDVF target.toDVF := by
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let : FiniteDimensional K M :=
    standardLubinTateChangedLevelCompositumField_finiteDimensional
      hπ u n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  exact
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := M) F.toCompleteDVF

noncomputable def standardLubinTateChangedLevelCompositumCompleteDVF
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    CompleteDVF.{u, 0}
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  Classical.choose
    (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
      hπ u n)

theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation :=
  Classical.choose
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))

noncomputable instance
    standardLubinTateChangedLevelCompositumCompleteDVF_hasExtensionInstance
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation :=
  standardLubinTateChangedLevelCompositumCompleteDVF_hasExtension
    hπ u n

theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_isIntegralClosure
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring
      F.valuationSubring
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))).1

theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_fundamentalIdentity
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    let target :=
      standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
    degree F.toCompleteDVF.toDVF target.toDVF =
      ramificationIndex F.toCompleteDVF.toDVF target.toDVF *
        residueDegree F.toCompleteDVF.toDVF target.toDVF :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))).2

theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{u, v, u, 0, 0}
      (base := F.toCompleteDVF)
      (target :=
        standardLubinTateChangedLevelCompositumCompleteDVF hπ u n) := by
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let : FiniteDimensional K M :=
    standardLubinTateChangedLevelCompositumField_finiteDimensional
      hπ u n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  intro Gamma' _ v'
  exact
    (hasUniqueValuationExtension_of_finite_separable.{u, v, u, 0, 0}
      F.toCompleteDVF
      (standardLubinTateChangedLevelCompositumCompleteDVF hπ u n)) v'

theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, 0, 0}
      F.toCompleteDVF.toDVF
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).toDVF :=
  standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueValuationExtension
    hπ u n

noncomputable def standardLubinTateLevelToChangedLevelCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelField hπ n →ₐ[K]
      standardLubinTateChangedLevelCompositumField hπ u n :=
  IntermediateField.inclusion le_sup_left

noncomputable def standardLubinTateChangedLevelToCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField hπ u n →ₐ[K]
      standardLubinTateChangedLevelCompositumField hπ u n :=
  IntermediateField.inclusion le_sup_right

@[simp]
theorem standardLubinTateLevelToChangedLevelCompositum_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    ((standardLubinTateLevelToChangedLevelCompositum hπ u n x :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        (x : SeparableClosure K) :=
  IntermediateField.coe_inclusion le_sup_left x

@[simp]
theorem standardLubinTateChangedLevelToCompositum_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    ((standardLubinTateChangedLevelToCompositum hπ u n x :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        (x : SeparableClosure K) :=
  IntermediateField.coe_inclusion le_sup_right x

@[simp]
theorem
    standardLubinTateLevelToChangedLevelCompositum_levelGenerator_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ((standardLubinTateLevelToChangedLevelCompositum hπ u n
          (standardLubinTateLevelGenerator hπ n) :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        chosenStandardLubinTatePrimitiveRoot hπ n := by
  simp

@[simp]
theorem
    standardLubinTateChangedLevelToCompositum_levelGenerator_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ((standardLubinTateChangedLevelToCompositum hπ u n
          (standardLubinTateChangedLevelGenerator hπ u n) :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        chosenStandardLubinTatePrimitiveRoot
          (standardLubinTateChangedUniformizer_isUniformizer hπ u) n := by
  simp

noncomputable abbrev standardLubinTateLevelToChangedLevelCompositumAlgebra
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra (standardLubinTateLevelField hπ n)
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  RingHom.toAlgebra
    (standardLubinTateLevelToChangedLevelCompositum
      hπ u n).toRingHom

noncomputable abbrev standardLubinTateChangedLevelToCompositumAlgebra
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra (standardLubinTateChangedLevelField hπ u n)
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  RingHom.toAlgebra
    (standardLubinTateChangedLevelToCompositum
      hπ u n).toRingHom

theorem standardLubinTateLevelToChangedLevelCompositum_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    letI : Algebra (standardLubinTateLevelField hπ n)
        (standardLubinTateChangedLevelCompositumField hπ u n) :=
      standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
    (standardLubinTateLevelCompleteDVF hπ n).valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : SMul L M := (inferInstance : Algebra L M).toSMul
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L) (A := M) rfl
  let vcomap := target.valuation.comap (algebraMap L M)
  let : F.toCompleteDVF.valuation.HasExtension vcomap :=
    { val_isEquiv_comap := by
        rw [Valuation.isEquiv_iff_val_le_one]
        intro a
        change
          F.toCompleteDVF.valuation a ≤ 1 ↔
            target.valuation
              (algebraMap L M (algebraMap K L a)) ≤ 1
        rw [← IsScalarTower.algebraMap_apply K L M]
        exact
          (Valuation.HasExtension.val_map_le_one_iff
            (vR := F.toCompleteDVF.valuation)
            (vA := target.valuation) a).symm }
  exact
    { val_isEquiv_comap := by
        simpa only [vcomap] using
          standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
            hπ n vcomap }

theorem standardLubinTateChangedLevelToCompositum_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    letI : Algebra (standardLubinTateChangedLevelField hπ u n)
        (standardLubinTateChangedLevelCompositumField hπ u n) :=
      standardLubinTateChangedLevelToCompositumAlgebra hπ u n
    (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : SMul L' M := (inferInstance : Algebra L' M).toSMul
  let : IsScalarTower K L' M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L') (A := M) rfl
  let vcomap := target.valuation.comap (algebraMap L' M)
  let : F.toCompleteDVF.valuation.HasExtension vcomap :=
    { val_isEquiv_comap := by
        rw [Valuation.isEquiv_iff_val_le_one]
        intro a
        change
          F.toCompleteDVF.valuation a ≤ 1 ↔
            target.valuation
              (algebraMap L' M (algebraMap K L' a)) ≤ 1
        rw [← IsScalarTower.algebraMap_apply K L' M]
        exact
          (Valuation.HasExtension.val_map_le_one_iff
            (vR := F.toCompleteDVF.valuation)
            (vA := target.valuation) a).symm }
  exact
    { val_isEquiv_comap := by
        simpa only [vcomap] using
          standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
            hπ' n vcomap }

theorem
    standardLubinTateLevelToChangedLevelCompositum_val_le_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateLevelToChangedLevelCompositum
          hπ u n x) ≤ 1 ↔
      (standardLubinTateLevelCompleteDVF hπ n).valuation x ≤ 1 := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    target.valuation (algebraMap L M x) ≤ 1 ↔
      level.valuation x ≤ 1
  exact
    Valuation.HasExtension.val_map_le_one_iff
      (vR := level.valuation) (vA := target.valuation) x

theorem
    standardLubinTateLevelToChangedLevelCompositum_val_lt_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateLevelToChangedLevelCompositum
          hπ u n x) < 1 ↔
      (standardLubinTateLevelCompleteDVF hπ n).valuation x < 1 := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    target.valuation (algebraMap L M x) < 1 ↔
      level.valuation x < 1
  exact
    Valuation.HasExtension.val_map_lt_one_iff
      (vR := level.valuation) (vA := target.valuation) x

theorem
    standardLubinTateChangedLevelToCompositum_val_le_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateChangedLevelToCompositum hπ u n x) ≤ 1 ↔
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation x ≤ 1 := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    target.valuation (algebraMap L' M x) ≤ 1 ↔
      level.valuation x ≤ 1
  exact
    Valuation.HasExtension.val_map_le_one_iff
      (vR := level.valuation) (vA := target.valuation) x

theorem
    standardLubinTateChangedLevelToCompositum_val_lt_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateChangedLevelToCompositum hπ u n x) < 1 ↔
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation x < 1 := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    target.valuation (algebraMap L' M x) < 1 ↔
      level.valuation x < 1
  exact
    Valuation.HasExtension.val_map_lt_one_iff
      (vR := level.valuation) (vA := target.valuation) x

noncomputable def
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) : ℕ := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  exact ramificationIndex level.toDVF target.toDVF

noncomputable def
    standardLubinTateChangedLevelToCompositumRamificationIndex
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) : ℕ := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  exact ramificationIndex level.toDVF target.toDVF

noncomputable def
    standardLubinTateLevelToChangedLevelCompositumIntegerMap
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  exact integerMap level.toDVF target.toDVF

noncomputable def
    standardLubinTateChangedLevelToCompositumIntegerMap
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring →+*
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  exact integerMap level.toDVF target.toDVF

@[simp]
theorem
    standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    (((standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n a :
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring)) :
      standardLubinTateChangedLevelCompositumField hπ u n) =
        standardLubinTateLevelToChangedLevelCompositum
          hπ u n (a.val :
            standardLubinTateLevelField hπ n) := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    (((integerMap level.toDVF target.toDVF a :
      target.valuationSubring)) : M) =
        standardLubinTateLevelToChangedLevelCompositum hπ u n (a.val : L)
  rw [integerMap_apply]
  rfl

@[simp]
theorem
    standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring) :
    (((standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n a :
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring)) :
      standardLubinTateChangedLevelCompositumField hπ u n) =
        standardLubinTateChangedLevelToCompositum
          hπ u n (a.val :
            standardLubinTateChangedLevelField hπ u n) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    (((integerMap level.toDVF target.toDVF a :
      target.valuationSubring)) : M) =
        standardLubinTateChangedLevelToCompositum hπ u n (a.val : L')
  rw [integerMap_apply]
  rfl

theorem standardLubinTateLevelToChangedLevelCompositum_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        (standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n a) =
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
          hπ u n •
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF
            hπ n).valuationSubring a := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap level.toDVF target.toDVF a) =
      ramificationIndex level.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal level.valuationSubring a
  exact
    addVal_integerMap_eq_ramificationIndex_nsmul level target a

theorem standardLubinTateChangedLevelToCompositum_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        (standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n a) =
      standardLubinTateChangedLevelToCompositumRamificationIndex
          hπ u n •
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF
            (standardLubinTateChangedUniformizer_isUniformizer
              hπ u) n).valuationSubring a := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap level.toDVF target.toDVF a) =
      ramificationIndex level.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal level.valuationSubring a
  exact
    addVal_integerMap_eq_ramificationIndex_nsmul level target a

private theorem nat_eq_of_nsmul_enat_eq
    {a b d : ℕ} (hd : 0 < d)
    (h : a • (d : ℕ∞) = b • (d : ℕ∞)) :
    a = b := by
  have hmul :
      (a : ℕ∞) * (d : ℕ∞) = (b : ℕ∞) * (d : ℕ∞) := by
    simpa only [nsmul_eq_mul] using h
  have hmulNat := congrArg ENat.toNat hmul
  have habd : a * d = b * d := by
    simpa only [ENat.toNat_mul, ENat.toNat_natCast] using hmulNat
  exact Nat.eq_of_mul_eq_mul_right hd habd

theorem
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex_eq
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex
        hπ u n =
      standardLubinTateChangedLevelToCompositumRamificationIndex
        hπ u n := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : SMul L M := (inferInstance : Algebra L M).toSMul
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L) (A := M) rfl
  let : SMul L' M := (inferInstance : Algebra L' M).toSMul
  let : IsScalarTower K L' M :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := L') (A := M) rfl
  let d :=
    (Nat.card F.residueField - 1) *
      Nat.card F.residueField ^ n
  have holdBase :
      IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTateLevelCoefficientHom hπ n π) =
        (d : ℕ∞) := by
    simpa only [standardLubinTateLevelCoefficientHom, d] using
      standardLubinTateUniformizerInteger_map_addVal hπ hπ n
  have hchangedBase :
      IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ' n).valuationSubring
          (standardLubinTateLevelCoefficientHom hπ' n π) =
        (d : ℕ∞) := by
    simpa only [standardLubinTateLevelCoefficientHom, d] using
      standardLubinTateUniformizerInteger_map_addVal hπ' hπ n
  have hmap :
      standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n (standardLubinTateLevelCoefficientHom hπ n π) =
    standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n (standardLubinTateLevelCoefficientHom hπ' n π) := by
    apply Subtype.ext
    rw [
      standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe,
      standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe]
    change
      algebraMap L M
          ((standardLubinTateLevelCoefficientHom hπ n π).val : L) =
        algebraMap L' M
          ((standardLubinTateLevelCoefficientHom hπ' n π).val : L')
    rw [
      standardLubinTateLevelCoefficientHom_apply,
      standardLubinTateLevelCoefficientHom_apply]
    rw [← IsScalarTower.algebraMap_apply K L M,
      ← IsScalarTower.algebraMap_apply K L' M]
  have hold :=
    standardLubinTateLevelToChangedLevelCompositum_addVal hπ u n
      (standardLubinTateLevelCoefficientHom hπ n π)
  have hchanged :=
    standardLubinTateChangedLevelToCompositum_addVal hπ u n
      (standardLubinTateLevelCoefficientHom hπ' n π)
  rw [holdBase] at hold
  rw [hchangedBase] at hchanged
  have hscaled :
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n • (d : ℕ∞) =
        standardLubinTateChangedLevelToCompositumRamificationIndex
            hπ u n • (d : ℕ∞) := by
    calc
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n • (d : ℕ∞) =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (standardLubinTateLevelToChangedLevelCompositumIntegerMap
              hπ u n
              (standardLubinTateLevelCoefficientHom hπ n π)) :=
        hold.symm
      _ =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (standardLubinTateChangedLevelToCompositumIntegerMap
              hπ u n
              (standardLubinTateLevelCoefficientHom hπ' n π)) := by
        rw [hmap]
      _ =
          standardLubinTateChangedLevelToCompositumRamificationIndex
              hπ u n • (d : ℕ∞) :=
        hchanged
  have hdpos : 0 < d := by
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Finite.one_lt_card :
        1 < Nat.card F.residueField))
      (pow_pos
        (Nat.zero_lt_one.trans (Finite.one_lt_card :
          1 < Nat.card F.residueField)) n)
  exact nat_eq_of_nsmul_enat_eq hdpos hscaled

theorem
    standardLubinTateLevelToChangedLevelCompositumIntegerMap_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n r : ℕ)
    {a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
    (ha :
      a ∈ (standardLubinTateLevelCompleteDVF
        hπ n).maximalIdeal ^ r) :
    standardLubinTateLevelToChangedLevelCompositumIntegerMap hπ u n a ∈
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).maximalIdeal ^
          (standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n * r) := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    integerMap level.toDVF target.toDVF a ∈
      target.maximalIdeal ^
        (ramificationIndex level.toDVF target.toDVF * r)
  exact
    integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
      level target ha

theorem
    standardLubinTateChangedLevelToCompositumIntegerMap_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n r : ℕ)
    {a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring}
    (ha :
      a ∈ (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).maximalIdeal ^ r) :
    standardLubinTateChangedLevelToCompositumIntegerMap hπ u n a ∈
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).maximalIdeal ^
          (standardLubinTateChangedLevelToCompositumRamificationIndex
            hπ u n * r) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    integerMap level.toDVF target.toDVF a ∈
      target.maximalIdeal ^
        (ramificationIndex level.toDVF target.toDVF * r)
  exact
    integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
      level target ha

end LubinTate

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteIdeleArtin
section
open scoped Classical IsMulCommutative NumberField NNReal ValuativeRel
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open Function

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

theorem finprod_fibers_eq_sigma
    {α β G : Type*} [CommMonoid G]
    (g : α → β) (f : α → G)
    (hf : HasFiniteMulSupport f) :
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
      ∏ᶠ x : α, f x := by
  classical
  let s := hf.toFinset
  have hFiber (b : β) :
      (∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ x ∈ s with g x = b, f x := by
    rw [finprod_eq_prod_of_mulSupport_subset
      (fun x : {x : α // g x = b} => f x.1)
      (s := s.subtype fun x => g x = b)]
    · simp only [Finset.prod_subtype_eq_prod_filter]
    · intro x hx
      change x ∈ s.subtype (fun x => g x = b)
      change f x.1 ≠ 1 at hx
      exact Finset.mem_subtype.mpr (hf.mem_toFinset.2 hx)
  calc
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ᶠ b : β,
          ∏ x ∈ s with g x = b, f x :=
      finprod_congr hFiber
    _ = ∏ x ∈ s, f x := by
      rw [finprod_eq_prod_of_mulSupport_subset _
        (s.mulSupport_of_fiberwise_prod_subset_image f g)]
      exact
        Finset.prod_fiberwise_of_maps_to
          (t := s.image g)
          (fun x hx => Finset.mem_image_of_mem g hx) f
    _ = ∏ᶠ x : α, f x :=
      (finprod_eq_prod f hf).symm

theorem normUnits_mem_finitePlaceIntegerUnits
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) M)
    (x :
      ((finitePlaceExtensionCentre
        (K := K) (L := M) v w).adicCompletion M)ˣ)
    (hx :
      x ∈
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletionIntegers M).units) :
    letI : Algebra (v.adicCompletion K)
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletion M) :=
      (finitePlaceAdicCompletionMap K M v
        ⟨finitePlaceExtensionCentre (K := K) (L := M) v w,
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := M) v w⟩).toAlgebra
    LocalFieldTheory.normUnits
        (v.adicCompletion K)
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletion M) x ∈
      (v.adicCompletionIntegers K).units := by
  let W : {W : HeightOneSpectrum (𝓞 M) //
      finitePlaceBelow (K := K) W = v} :=
    ⟨finitePlaceExtensionCentre (K := K) (L := M) v w,
      finitePlaceBelow_finitePlaceExtensionCentre
        (K := K) (L := M) v w⟩
  let : Algebra (v.adicCompletion K)
      ((finitePlaceExtensionCentre
        (K := K) (L := M) v w).adicCompletion M) :=
    (finitePlaceAdicCompletionMap K M v W).toAlgebra
  let z : (W.1.adicCompletionIntegers M).units := ⟨x, hx⟩
  simpa only [W, z, Subgroup.coe_subtype] using
    IdeleGroup.finitePlace_normUnits_mem_integerUnits
      (K := K) (L := M) v W z

theorem finitePlaceArtinFactors_hasFiniteMulSupport
    (a : IdeleGroup K) :
    HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) =>
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a)) := by
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | a.2 v ∉ (v.adicCompletionIntegers K).units}
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ W : HeightOneSpectrum (𝓞 L),
      W.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal}
  have hS : S.Finite :=
    Filter.eventually_cofinite.mp
      (FiniteIdeleGroup.eventually_mem_localUnits a.2)
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  rw [HasFiniteMulSupport]
  apply (hS.union hT).subset
  rw [mulSupport_subset_iff']
  intro v hv
  have hvS : v ∉ S := by
    intro hvS
    exact hv (Set.mem_union_left T hvS)
  have hvT : v ∉ T := by
    intro hvT
    exact hv (Set.mem_union_right S hvT)
  have hNorm :
      IdeleGroup.finiteComponent v a ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
    apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v (by
            by_contra hram
            apply hvT
            change
              ∃ W : HeightOneSpectrum (𝓞 L),
                W.asIdeal.LiesOver v.asIdeal ∧
                  ¬ Algebra.IsUnramifiedAt
                    (𝓞 K) W.asIdeal
            exact
              ⟨finitePlaceExtensionCentre
                  (K := K) (L := L) v
                  (chosenFinitePlaceExtension
                    (L := L) v),
                finitePlaceExtensionCentre_liesOver
                  (K := K) (L := L) v
                  (chosenFinitePlaceExtension
                    (L := L) v),
                hram⟩))
    simpa only [S, Set.mem_ofPred_eq, not_not,
      IdeleGroup.finiteComponent_apply] using hvS
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hNorm
  exact MonoidHom.mem_ker.mp hNorm

theorem chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup K)
    (ha :
      IdeleGroup.finiteComponent v a ∈
        (v.adicCompletionIntegers K).units)
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension
            (L := L) v)).asIdeal) :
    chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.finiteComponent v a) = 1 := by
  have hNorm :
      IdeleGroup.finiteComponent v a ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
    apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v hunram)
    exact ha
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hNorm
  exact MonoidHom.mem_ker.mp hNorm

private theorem chosenFinitePlaceArtinMonoidHom_eq_one_of_mem_localNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx : x ∈ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v) :
    chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v x = 1 := by
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hx
  exact MonoidHom.mem_ker.mp hx

noncomputable def finitePlaceGlobalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) where
  toFun a :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.finiteComponent v a)
  map_one' := by
    simp only [map_one]
    exact finprod_one
  map_mul' a b := by
    simp only [map_mul]
    exact
      finprod_mul_distrib
        (finitePlaceArtinFactors_hasFiniteMulSupport
          (K := K) (L := L) a)
        (finitePlaceArtinFactors_hasFiniteMulSupport
          (K := K) (L := L) b)

theorem finitePlaceGlobalArtinMonoidHom_continuous :
    Continuous
      (finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)) := by
  classical
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ W : HeightOneSpectrum (𝓞 L),
      W.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal}
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hT.toFinset
  let U : Set (IdeleGroup K) :=
    (IdeleGroup.supportedAt (K := K) (S : Set _) : Set _) ∩
      {a | ∀ v ∈ S,
        IdeleGroup.finiteComponent v a ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v}
  have hUopen : IsOpen U := by
    have hLocalOpen : IsOpen
        {a : IdeleGroup K | ∀ v ∈ S,
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v} := by
      rw [show
        {a : IdeleGroup K | ∀ v ∈ S,
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v} =
          ⋂ v ∈ S,
            (IdeleGroup.finiteComponent v) ⁻¹'
              (chosenFinitePlaceLocalNormSubgroup
                (K := K) (L := L) v : Set _) by
        ext a
        simp]
      exact isOpen_biInter_finset fun v _ =>
        (chosenFinitePlaceLocalNormSubgroup_isOpen
          (K := K) (L := L) v).preimage
            (IdeleGroup.finiteComponentContinuous v).continuous
    exact (IdeleGroup.isOpen_supportedAt S).inter hLocalOpen
  have hUone : (1 : IdeleGroup K) ∈ U := by
    constructor
    · exact (IdeleGroup.supportedAt
        (K := K) (S : Set _)).one_mem
    · intro v _
      rw [map_one]
      exact
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v).one_mem
  have hUker :
      U ⊆
        (finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)) ⁻¹' {1} := by
    intro a ha
    change finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L) a = 1
    apply finprod_eq_one_of_forall_eq_one
    intro v
    by_cases hv : v ∈ S
    · have hvNorm := ha.2 v hv
      rw [← chosenFinitePlaceArtinMonoidHom_ker
        (K := K) (L := L) v] at hvNorm
      exact MonoidHom.mem_ker.mp hvNorm
    · have hvT : v ∉ T := by
        simp only [S, Set.Finite.mem_toFinset] at hv
        exact hv
      have haIntegral :
          IdeleGroup.finiteComponent v a ∈
            (v.adicCompletionIntegers K).units := by
        exact
          (IdeleGroup.mem_supportedAt_iff
            (K := K) (S : Set _) a).mp ha.1 v hv
      apply
        chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
          (K := K) (L := L) v a haIntegral
      by_contra hram
      apply hvT
      exact
        ⟨finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension
              (L := L) v),
          finitePlaceExtensionCentre_liesOver
            (K := K) (L := L) v
            (chosenFinitePlaceExtension
              (L := L) v),
          hram⟩
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro V hV
  apply Filter.mem_of_superset (hUopen.mem_nhds hUone)
  intro a ha
  have hmap : finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) a = 1 :=
    Set.mem_preimage.mp (hUker ha)
  change finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) a ∈ V
  simpa only [hmap] using mem_of_mem_nhds hV

theorem finitePlaceGlobalArtinMonoidHom_norm_eq_finprod_fibers
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ v : HeightOneSpectrum (𝓞 K),
        Fintype {W : HeightOneSpectrum (𝓞 M) //
          finitePlaceBelow (K := K) W = v} :=
      fun v => by
        let vK := HeightOneSpectrum.adicAbv K v
        let hvK : vK.IsNontrivial :=
          RayClass.adicAbv_isNontrivial v
        letI :=
          completionTensorDecomposition_extensionFintype
            (K := K) (L := M) vK hvK
        exact
          Fintype.ofEquiv (AbsoluteValueExtension vK M)
            (finitePlaceExtensionEquivAbove
              (K := K) (L := M) v)
    letI : ∀ v : HeightOneSpectrum (𝓞 K),
        ∀ W : {W : HeightOneSpectrum (𝓞 M) //
          finitePlaceBelow (K := K) W = v},
          Algebra (v.adicCompletion K)
            (W.1.adicCompletion M) :=
      fun v W =>
        (finitePlaceAdicCompletionMap
          K M v W).toAlgebra
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ∏ W : {W : HeightOneSpectrum (𝓞 M) //
            finitePlaceBelow (K := K) W = v},
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K)
              (W.1.adicCompletion M)
              (IdeleGroup.finiteComponent W.1 a)) := by
  classical
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      Fintype {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v} :=
    fun v => by
      let vK := HeightOneSpectrum.adicAbv K v
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v
      letI :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      exact
        Fintype.ofEquiv (AbsoluteValueExtension vK M)
          (finitePlaceExtensionEquivAbove
            (K := K) (L := M) v)
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K)
          (W.1.adicCompletion M) :=
    fun v W =>
      (finitePlaceAdicCompletionMap
        K M v W).toAlgebra
  rw [finitePlaceGlobalArtinMonoidHom]
  apply finprod_congr
  intro v
  rw [IdeleGroup.finiteComponent_norm_eq_prod]
  rw [map_prod]

private theorem finitePlaceNormArtinFactor_eq_one_of_component_unit_of_unramified
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M)
    (W : HeightOneSpectrum (𝓞 M))
    (hComponentUnit :
      IdeleGroup.finiteComponent W a ∈
        (W.adicCompletionIntegers M).units)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) (finitePlaceBelow (K := K) W)) :
    let v := finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion M) :=
      (finitePlaceAdicCompletionMap K M v ⟨W, rfl⟩).toAlgebra
    chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a)) = 1 := by
  let v := finitePlaceBelow (K := K) W
  let Wv :
      {Q : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) Q = v} :=
    ⟨W, rfl⟩
  let z : (W.adicCompletionIntegers M).units :=
    ⟨IdeleGroup.finiteComponent W a, hComponentUnit⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion M) :=
    (finitePlaceAdicCompletionMap K M v Wv).toAlgebra
  have hNormUnit :
      LocalFieldTheory.normUnits
          (v.adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a) ∈
        (v.adicCompletionIntegers K).units := by
    simpa only [z, Subgroup.coe_subtype] using
      IdeleGroup.finitePlace_normUnits_mem_integerUnits
        (K := K) (L := M) v Wv z
  apply
    chosenFinitePlaceArtinMonoidHom_eq_one_of_mem_localNorm
      (K := K) (L := L) v
  apply
    adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram
  exact hNormUnit

theorem finitePlaceNormArtinFactors_hasFiniteMulSupport
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    HasFiniteMulSupport
      (fun W : HeightOneSpectrum (𝓞 M) =>
        let v :=
          finitePlaceBelow (K := K) W
        letI : Algebra (v.adicCompletion K)
            (W.adicCompletion M) :=
          (finitePlaceAdicCompletionMap
            K M v ⟨W, rfl⟩).toAlgebra
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (LocalFieldTheory.normUnits
            (v.adicCompletion K)
            (W.adicCompletion M)
            (IdeleGroup.finiteComponent W a))) := by
  let S : Set (HeightOneSpectrum (𝓞 M)) :=
    {W | a.2 W ∉ (W.adicCompletionIntegers M).units}
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ V : HeightOneSpectrum (𝓞 L),
      V.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) V.asIdeal}
  let U : Set (HeightOneSpectrum (𝓞 M)) :=
    {W | finitePlaceBelow (K := K) W ∈ T}
  have hS : S.Finite :=
    Filter.eventually_cofinite.mp
      (FiniteIdeleGroup.eventually_mem_localUnits a.2)
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  have hU : U.Finite := by
    exact
      Set.Finite.preimage_finitePlaceBelow
        (K := K) (L := M) hT
  rw [HasFiniteMulSupport]
  apply (hS.union hU).subset
  rw [mulSupport_subset_iff']
  intro W hW
  have hWS : W ∉ S := by
    intro hWS
    exact hW (Set.mem_union_left U hWS)
  have hWU : W ∉ U := by
    intro hWU
    exact hW (Set.mem_union_right S hWU)
  let v :=
    finitePlaceBelow (K := K) W
  have hComponentUnit :
      IdeleGroup.finiteComponent W a ∈
        (W.adicCompletionIntegers M).units := by
    simpa only [S, Set.mem_ofPred_eq, not_not,
      IdeleGroup.finiteComponent_apply] using hWS
  have hvT : v ∉ T := by
    intro hvT
    apply hWU
    exact hvT
  apply
    finitePlaceNormArtinFactor_eq_one_of_component_unit_of_unramified
      (K := K) (L := L) a W hComponentUnit
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
    (K := K) (L := L) v
  by_contra hram
  apply hvT
  exact
    ⟨finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      finitePlaceExtensionCentre_liesOver
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      hram⟩

theorem finitePlaceGlobalArtinMonoidHom_norm_eq_finprod
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : HeightOneSpectrum (𝓞 M),
        Algebra
          ((finitePlaceBelow
            (K := K) W).adicCompletion K)
          (W.adicCompletion M) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K M
          (finitePlaceBelow (K := K) W)
          ⟨W, rfl⟩).toAlgebra
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ᶠ W : HeightOneSpectrum (𝓞 M),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            ((finitePlaceBelow
              (K := K) W).adicCompletion K)
            (W.adicCompletion M)
            (IdeleGroup.finiteComponent W a)) := by
  classical
  let : ∀ W : HeightOneSpectrum (𝓞 M),
      Algebra
        ((finitePlaceBelow
          (K := K) W).adicCompletion K)
        (W.adicCompletion M) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K M
        (finitePlaceBelow (K := K) W)
        ⟨W, rfl⟩).toAlgebra
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      Fintype {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v} :=
    fun v => by
      let vK := HeightOneSpectrum.adicAbv K v
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v
      letI :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      exact
        Fintype.ofEquiv (AbsoluteValueExtension vK M)
          (finitePlaceExtensionEquivAbove
            (K := K) (L := M) v)
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K)
          (W.1.adicCompletion M) :=
    fun v W =>
      (finitePlaceAdicCompletionMap
        K M v W).toAlgebra
  let g :
      HeightOneSpectrum (𝓞 M) →
        HeightOneSpectrum (𝓞 K) :=
    finitePlaceBelow (K := K)
  let f :
      HeightOneSpectrum (𝓞 M) →
        (L ≃ₐ[K] L) :=
    fun W =>
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) (g W)
        (LocalFieldTheory.normUnits
          ((g W).adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a))
  have hf : HasFiniteMulSupport f := by
    simpa only [f, g] using
      finitePlaceNormArtinFactors_hasFiniteMulSupport
        (K := K) (L := L) a
  calc
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ∏ W : {W : HeightOneSpectrum (𝓞 M) //
              g W = v},
            chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (LocalFieldTheory.normUnits
                (v.adicCompletion K)
                (W.1.adicCompletion M)
                (IdeleGroup.finiteComponent W.1 a)) := by
      simpa only [g] using
        finitePlaceGlobalArtinMonoidHom_norm_eq_finprod_fibers
          (K := K) (L := L) a
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ∏ᶠ W : {W : HeightOneSpectrum (𝓞 M) //
              g W = v},
            f W.1 := by
      apply finprod_congr
      intro v
      rw [finprod_eq_prod_of_fintype]
      apply Finset.prod_congr rfl
      intro W _
      rcases W with ⟨W, hW⟩
      subst v
      simp only [f, g]
    _ = ∏ᶠ W : HeightOneSpectrum (𝓞 M), f W :=
      finprod_fibers_eq_sigma g f hf
    _ = ∏ᶠ W : HeightOneSpectrum (𝓞 M),
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L)
            (finitePlaceBelow (K := K) W)
            (LocalFieldTheory.normUnits
              ((finitePlaceBelow (K := K) W).adicCompletion K)
              (W.adicCompletion M)
              (IdeleGroup.finiteComponent W a)) := by
      apply finprod_congr
      intro W
      simp only [f, g]

theorem finitePlaceGlobalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (finitePlaceGlobalArtinMonoidHom
          (K := K') (L := L')) =
      (finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  let : ∀ W : HeightOneSpectrum (𝓞 K'),
      Algebra
        ((finitePlaceBelow
          (K := K) W).adicCompletion K)
        (W.adicCompletion K') :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K K'
        (finitePlaceBelow (K := K) W)
        ⟨W, rfl⟩).toAlgebra
  change
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (∏ᶠ W : HeightOneSpectrum (𝓞 K'),
          chosenFinitePlaceArtinMonoidHom
            (K := K') (L := L') W
            (IdeleGroup.finiteComponent W a)) =
      finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K K' a)
  rw [finitePlaceGlobalArtinMonoidHom_norm_eq_finprod]
  rw [MonoidHom.map_finprod
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K') (L := L') a)]
  apply finprod_congr
  intro W
  exact
    DFunLike.congr_fun
      (chosenFinitePlaceArtinMonoidHom_norm_restriction
        (K := K) (L := L) W)
      (IdeleGroup.finiteComponent W a)

@[simp]
theorem finitePlaceGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  change
    (∏ᶠ w : HeightOneSpectrum (𝓞 K),
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) w
        (IdeleGroup.finiteComponent w (finitePlaceIdele v x))) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  rw [finprod_eq_single _ v]
  · rw [finitePlaceIdele_finiteComponent_same]
  · intro w hw
    rw [finitePlaceIdele_finiteComponent_of_ne v w x hw,
      map_one]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.LocalUnitKummerUnramified
section
open scoped ValuativeRel
open LocalFieldTheory

noncomputable section

namespace KummerTheory

theorem isUnramifiedValuedExtension_of_unit_kummer_generator
    {C F : Type}
    [Field C] [Field F] [Algebra C F]
    [FiniteDimensional C F]
    [Algebra.IsSeparable C F]
    [ValuativeRel C] [ValuativeRel F]
    [TopologicalSpace C] [TopologicalSpace F]
    [IsNonarchimedeanLocalField C]
    [IsNonarchimedeanLocalField F]
    [Valuation.HasExtension
      (ValuativeRel.valuation C) (ValuativeRel.valuation F)]
    [Algebra 𝒪[C] F]
    [Module.Finite 𝒪[C] 𝒪[F]]
    (n : ℕ+)
    (b : C)
    (beta : F)
    (hb : ValuativeRel.valuation C b = 1)
    (hn : ValuativeRel.valuation C ((n : ℕ) : C) = 1)
    (hbeta : ValuativeRel.valuation F beta = 1)
    (hpow : beta ^ (n : ℕ) = algebraMap C F b)
    (hgen : Algebra.adjoin C {beta} = ⊤) :
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension C F := by
  let vC := ValuativeRel.valuation C
  let vF := ValuativeRel.valuation F
  let base := LocalFieldTheory.localCompleteDVF C
  let target := LocalFieldTheory.localCompleteDVF F
  let : base.valuation.HasExtension target.valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change vF (algebraMap C F x) ≤ 1 ↔ vC x ≤ 1
    exact Valuation.HasExtension.val_map_le_one_iff vC vF x
  let : IsScalarTower base.valuationSubring
      target.valuationSubring F :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      base.valuation target.valuation
  let bBase : base.valuationSubring := by
    refine ⟨b, ?_⟩
    change base.valuation b ≤ 1
    rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
    exact hb.le
  let z : target.valuationSubring := by
    refine ⟨beta, ?_⟩
    change target.valuation beta ≤ 1
    rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
    exact hbeta.le
  have hnBaseUnit :
      IsUnit ((n : ℕ) : base.valuationSubring) := by
    apply
      (Valuation.integer.integers base.valuation).isUnit_iff_valuation_eq_one.mpr
    change base.valuation ((n : ℕ) : C) = 1
    rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
    exact hn
  have hzpow :
      z ^ (n : ℕ) =
        algebraMap base.valuationSubring target.valuationSubring bBase := by
    apply Subtype.ext
    change beta ^ (n : ℕ) = algebraMap C F b
    exact hpow
  have hzUnit : IsUnit z := by
    apply
      (Valuation.integer.integers target.valuation).isUnit_iff_valuation_eq_one.mpr
    change target.valuation beta = 1
    rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
    exact hbeta
  let P : Polynomial base.valuationSubring :=
    Polynomial.X ^ (n : ℕ) - Polynomial.C bBase
  have hP : Polynomial.aeval z P = 0 := by
    simp [P, hzpow]
  have hPderiv :
      IsUnit (Polynomial.aeval z (Polynomial.derivative P)) := by
    have hderivative :
        Polynomial.derivative P =
          Polynomial.C ((n : ℕ) : base.valuationSubring) *
            Polynomial.X ^ ((n : ℕ) - 1) := by
      simp [P, Polynomial.derivative_X_pow]
    have hCUnit :
        IsUnit
          (Polynomial.aeval z
            (Polynomial.C ((n : ℕ) : base.valuationSubring))) :=
      hnBaseUnit.map
        ((Polynomial.aeval z).toRingHom.comp Polynomial.C)
    have hXUnit :
        IsUnit
          (Polynomial.aeval z
            ((Polynomial.X : Polynomial base.valuationSubring) ^
              ((n : ℕ) - 1))) := by
      simpa only [map_pow, Polynomial.aeval_X] using
        hzUnit.pow ((n : ℕ) - 1)
    rw [hderivative, map_mul]
    exact hCUnit.mul hXUnit
  have hzgen :
      Algebra.adjoin C {(algebraMap target.valuationSubring F) z} = ⊤ := by
    change Algebra.adjoin C {beta} = ⊤
    exact hgen
  have hunramifiedAt :
      Algebra.IsUnramifiedAt
        base.valuationSubring target.maximalIdeal :=
    RamificationTheory.DiscreteValuationField.ValuedExtension.isUnramifiedAt_of_aeval_derivative_isUnit
      base target z hzgen P hP hPderiv
  refine ⟨?_⟩
  change target.maximalIdeal.ramificationIdx base.valuationSubring = 1
  let : Module.Finite
      base.valuationSubring target.valuationSubring := by
    change Module.Finite 𝒪[C] 𝒪[F]
    infer_instance
  let : Algebra.IsUnramifiedAt
      base.valuationSubring target.maximalIdeal := hunramifiedAt
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end KummerTheory
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitPowerIndexFormulas
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

private noncomputable def padicIntNatPiMulEquivULift
    (p : ℕ) [Fact p.Prime] :
    Multiplicative (ℕ → ℤ_[p]) ≃*
      Multiplicative (ULift.{u, 0} ℕ → ℤ_[p]) := by
  let r : (ULift.{u, 0} ℕ → ℤ_[p]) ≃+ (ℕ → ℤ_[p]) :=
    { Equiv.piCongrLeft (fun _ : ℕ => ℤ_[p])
        (Equiv.ulift : ULift.{u, 0} ℕ ≃ ℕ) with
      map_add' := by
        intro x y
        rfl }
  exact AddEquiv.toMultiplicative r.symm

theorem fieldIndex_eq_mul_unitIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ ⧸
        (powMonoidHom n :
          (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ →*
          (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ).range)] :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  let hex := F.exists_uniformizer
  let π := Classical.choose hex
  have hπ : F.valuation.IsUniformizer (π : K) := Classical.choose_spec hex
  exact card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    F hπ n

theorem mixed_fieldIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        F.residueCharacteristic ^
          (d * padicValNat F.residueCharacteristic n)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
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
  exact
    card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

theorem mixed_unitIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        F.residueCharacteristic ^
          (d * padicValNat F.residueCharacteristic n) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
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
  exact
    card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

theorem mixed_unitIndex_of_coprime
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Fact
      (Nat.Coprime n
        (ofWithZeroValuation v).residueCharacteristic)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  let U :=
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let A :=
    ZMod (F.residueCharacteristic ^ a) ×
      (Fin d → ℤ_[F.residueCharacteristic])
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  let : Finite
      (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
    infer_instance
  let : Finite
      (U ⧸ (powMonoidHom n : U →* U).range) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
      U (Multiplicative A) n e.symm.toMulEquiv
  have hpnd : ¬ F.residueCharacteristic ∣ n :=
    F.residueCharacteristic_prime.coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n F.residueCharacteristic).symm
  have hpadic :
      padicValNat F.residueCharacteristic n = 0 :=
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd hpnd
  simpa only [F, hpadic, Nat.mul_zero, pow_zero, Nat.mul_one] using
    (mixed_unitIndex v hv (n := n))

theorem mixed_fieldIndex_rationalFormula
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs F.residueCharacteristic d n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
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
  exact
    card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

theorem mixed_unitIndex_rationalFormula
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs F.residueCharacteristic d n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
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
  exact
    card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

theorem equal_fieldIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

theorem equal_unitIndex
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

theorem equal_fieldIndex_rationalFormula
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs F.residueCharacteristic 0 n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

theorem equal_unitIndex_rationalFormula
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs F.residueCharacteristic 0 n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_units_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.EisensteinPolynomial
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

theorem padicCyclotomicTotallyRamified_norm_isUnit_iff
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (x : A) :
    IsUnit (Algebra.norm R x) ↔ IsUnit x := by
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det,
    Algebra.lmul_isUnit_iff]

def padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt
    (p k : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  (cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)

theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map
    (p k : ℕ) [Fact p.Prime] :
    padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k =
      (((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map
        (algebraMap ℤ ℤ_[p])) := by
  simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, Polynomial.map_comp]

theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt
    (p k : ℕ) [Fact p.Prime] :
    (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).IsEisensteinAt
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
  let F : ℤ[X] := (cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)
  let G : ℤ_[p][X] := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k
  have hF : F.IsEisensteinAt (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    simpa [F] using cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k
  have hGmonic : G.Monic := by
    dsimp [G, padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt]
    exact (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  refine hGmonic.isEisensteinAt_of_mem_of_notMem
    (Ideal.IsPrime.ne_top ((Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2
      PadicInt.prime_p)) ?_ ?_
  · intro i hi
    have hdeg : G.natDegree = F.natDegree := by
      change (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).natDegree = F.natDegree
      rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map]
      exact Polynomial.Monic.natDegree_map
        ((cyclotomic.monic (p ^ (k + 1)) ℤ).comp_X_add_C 1)
        (algebraMap ℤ ℤ_[p])
    have hmemF : F.coeff i ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
      hF.mem (hdeg ▸ hi)
    rw [Ideal.mem_span_singleton] at hmemF ⊢
    change (p : ℤ_[p]) ∣ (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).coeff i
    rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map, coeff_map]
    obtain ⟨a, ha⟩ := hmemF
    refine ⟨(a : ℤ_[p]), ?_⟩
    simpa [F] using congrArg (algebraMap ℤ ℤ_[p]) ha
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdiv
    change (p : ℤ_[p]) ^ 2 ∣
      (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).coeff 0 at hdiv
    rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map, coeff_map] at hdiv
    have hdivZ : (p : ℤ) ^ 2 ∣ F.coeff 0 :=
      (PadicInt.pow_p_dvd_int_iff 2 (F.coeff 0)).mp hdiv
    exact hF.notMem (by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hdivZ)

theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_irreducible
    (p k : ℕ) [Fact p.Prime] :
    Irreducible (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k) := by
  have hei := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt p k
  have hprime :
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])).IsPrime :=
    (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2 PadicInt.prime_p
  have hmonic : (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).Monic :=
    (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  apply hei.irreducible hprime hmonic.isPrimitive
  rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, natDegree_comp,
    show (X + 1 : ℤ_[p][X]) = X + C 1 by simp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  exact (Nat.totient_pos.mpr (pow_pos (Fact.out : Nat.Prime p).pos _))

theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadic_irreducible
    (p k : ℕ) [Fact p.Prime] :
    Irreducible
      ((cyclotomic (p ^ (k + 1)) ℚ_[p]).comp (X + 1)) := by
  let G := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k
  have hG : Irreducible G :=
    padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_irreducible p k
  have hGmonic : G.Monic := (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  have hmap : Irreducible (G.map (algebraMap ℤ_[p] ℚ_[p])) :=
    hGmonic.irreducible_iff_irreducible_map_fraction_map.mp hG
  simpa [G, padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt,
    Polynomial.map_comp] using hmap

theorem padicCyclotomicPolynomial_irreducible_prime_pow_succ
    (p k : ℕ) [Fact p.Prime] :
    Irreducible (cyclotomic (p ^ (k + 1)) ℚ_[p]) := by
  let F : ℚ_[p][X] := cyclotomic (p ^ (k + 1)) ℚ_[p]
  have hs : Irreducible (F.comp (X + 1)) := by
    simpa [F] using padicCyclotomicTotallyRamifiedShiftedCyclotomicPadic_irreducible p k
  have hb := hs.map (Polynomial.algEquivAevalXAddC (-1 : ℚ_[p]))
  rw [Polynomial.algEquivAevalXAddC_apply, ← comp_eq_aeval] at hb
  simpa [F, comp_assoc] using hb

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L := by
  let A := Algebra.adjoin ℚ_[p] ({ζ} : Set L)
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let hA : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] A :=
    hζ.adjoin_isCyclotomicExtension ℚ_[p]
  let e : A ≃ₐ[ℚ_[p]] L :=
    (Subalgebra.equivOfEq A ⊤ hgen).trans Subalgebra.topEquiv
  exact IsCyclotomicExtension.equiv {p ^ (k + 1)} ℚ_[p] A e

theorem padicCyclotomicTotallyRamified_finrank_eq_totient
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Module.finrank ℚ_[p] L = Nat.totient (p ^ (k + 1)) := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L :=
    padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  exact IsCyclotomicExtension.finrank L
    (padicCyclotomicPolynomial_irreducible_prime_pow_succ p k)

theorem padicCyclotomic_finrank_eq_prime_sub_one_mul_pow
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Module.finrank ℚ_[p] L = (p - 1) * p ^ k := by
  rw [padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen,
    Nat.totient_prime_pow (Fact.out : Nat.Prime p) (Nat.succ_pos k)]
  simp [Nat.mul_comm]

noncomputable def padicCyclotomicTotallyRamified_galoisGroupEquivUnits
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    (L ≃ₐ[ℚ_[p]] L) ≃* (ZMod (p ^ (k + 1)))ˣ := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  letI : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L :=
    padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  exact IsCyclotomicExtension.autEquivPow L
    (padicCyclotomicPolynomial_irreducible_prime_pow_succ p k)

theorem padicCyclotomic_norm_one_sub_primitiveRoot_eq_prime
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Algebra.norm ℚ_[p] (1 - ζ) = (p : ℚ_[p]) := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  let : FiniteDimensional ℚ_[p] L :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ_[p] L
  have hirr : Irreducible (cyclotomic n ℚ_[p]) := by
    simpa [n] using padicCyclotomicPolynomial_irreducible_prime_pow_succ p k
  by_cases hn : n = 2
  · have hp_dvd_two : p ∣ 2 := by
      rw [← hn]
      exact dvd_pow_self p (Nat.succ_ne_zero k)
    have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hp_dvd_two).resolve_left
        (Fact.out : Nat.Prime p).ne_one
    have hζ2 : IsPrimitiveRoot ζ 2 := by simpa [n, hn] using hζ
    have hfinrank : Module.finrank ℚ_[p] L = 1 := by
      calc
        Module.finrank ℚ_[p] L = Nat.totient (p ^ (k + 1)) :=
          padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen
        _ = Nat.totient n := by rfl
        _ = 1 := by rw [hn]; norm_num
    rw [hζ2.eq_neg_one_of_two_right]
    rw [show (1 - (-1 : L)) = algebraMap ℚ_[p] L (2 : ℚ_[p]) by
        calc
          1 - (-1 : L) = (2 : L) := by norm_num
          _ = algebraMap ℚ_[p] L (2 : ℚ_[p]) := by
            simpa using (map_natCast (algebraMap ℚ_[p] L) 2).symm,
      Algebra.norm_algebraMap, hfinrank, pow_one]
    exact_mod_cast hp2.symm
  · have hprimePow : IsPrimePow n := by
      simpa [n] using
        (show IsPrimePow (p ^ (k + 1)) from
          (show IsPrimePow p from (Fact.out : Nat.Prime p).isPrimePow).pow
            (Nat.succ_ne_zero k))
    have hsub : Algebra.norm ℚ_[p] (ζ - 1) = (p : ℚ_[p]) := by
      rw [hζ.sub_one_norm_isPrimePow hprimePow hirr hn,
        show n.minFac = p by
          simpa [n] using
            (Fact.out : Nat.Prime p).pow_minFac (Nat.succ_ne_zero k)]
    have hn_ge_two : 2 ≤ n := by
      exact le_trans (Fact.out : Nat.Prime p).two_le
        (by simpa [n] using Nat.le_pow (a := p) (Nat.succ_pos k))
    have hn_gt_two : 2 < n := lt_of_le_of_ne hn_ge_two (Ne.symm hn)
    have heven : Even (Module.finrank ℚ_[p] L) := by
      rw [padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen]
      change Even (Nat.totient n)
      exact Nat.totient_even hn_gt_two
    rw [show 1 - ζ = -(ζ - 1) by ring,
      show -(ζ - 1) = algebraMap ℚ_[p] L (-1) * (ζ - 1) by simp,
      map_mul, Algebra.norm_algebraMap, hsub, heven.neg_one_pow, one_mul]

theorem padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    IsIntegral ℤ_[p] ζ := by
  refine ⟨X ^ (p ^ (k + 1)) - 1,
    monic_X_pow_sub_C 1 (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero), ?_⟩
  simp [hζ.pow_eq_one]

theorem padicCyclotomicTotallyRamified_minpoly_sub_one_padicInt
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    minpoly ℤ_[p] (ζ - 1) =
      padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  have hirr : Irreducible (cyclotomic n ℚ_[p]) := by
    simpa [n] using padicCyclotomicPolynomial_irreducible_prime_pow_succ p k
  have hint : IsIntegral ℤ_[p] (ζ - 1) :=
    (padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ).sub isIntegral_one
  apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p])
    (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hint,
    hζ.minpoly_sub_one_eq_cyclotomic_comp hirr]
  simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, Polynomial.map_comp]

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicCharacterRigidity
section
open scoped Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

theorem rationalCyclotomicAutomorphism_sq_eq_one_of_character_reductions
    (σ :
      KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                σ p) ^ 2 =
          1) :
    σ ^ 2 = 1 := by
  apply
    KummerTheory.rationalCyclotomicCharacterPrimeProduct_injective
  rw [map_pow, map_one]
  funext p
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let u : ℤ_[p.1]ˣ :=
    KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p
  let f : ℤ_[p.1] →* ZMod (p.1 ^ k) :=
    (PadicInt.toZModPow k).toMonoidHom
  have hk : Units.map f (u ^ 2) = 1 := by
    change
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p ^ 2) =
        1
    rw [map_pow]
    exact h p k
  simp only [Pi.pow_apply, Pi.one_apply]
  calc
    (PadicInt.toZModPow k)
          ↑(KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p ^ 2) =
        f ↑(u ^ 2) := rfl
    _ = ↑(Units.map f (u ^ 2)) :=
      (Units.coe_map f (u ^ 2)).symm
    _ = ↑(1 : (ZMod (p.1 ^ k))ˣ) :=
      congrArg Units.val hk
    _ = f ↑(1 : ℤ_[p.1]ˣ) := (map_one f).symm
    _ = (PadicInt.toZModPow k) ↑(1 : ℤ_[p.1]ˣ) := rfl

end Reciprocity
end GlobalClassFieldTheory
end
end

