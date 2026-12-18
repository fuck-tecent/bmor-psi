import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Order.Ring.Units
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.Complex
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P052
import Conjectures.QuantumProblems.SicAllDimensions.P054
import Conjectures.QuantumProblems.SicAllDimensions.P057
import Conjectures.QuantumProblems.SicAllDimensions.P058
import Conjectures.QuantumProblems.SicAllDimensions.P059
import Conjectures.QuantumProblems.SicAllDimensions.P060

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField SIC.FinitePlace Pointwise WithZero
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [IsGalois K L]
theorem isCyclic_of_ramificationIdx_eq_one (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) := by
  have : v.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ v.ne_bot
  have : w.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ w.ne_bot
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite ((𝓞 K) ⧸ v.asIdeal) := inferInstance
  have : Finite ((𝓞 L) ⧸ w.asIdeal) := inferInstance
  have hcyc : IsCyclic (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) := by
    let e := decompositionResidueEquiv v.asIdeal w.asIdeal v.ne_bot h
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  rw [← stabilizer_eq_stabilizer_asIdeal (K := K) w] at hcyc
  have := hcyc
  exact isCyclic_of_surjective (decompositionEquiv v w).toMonoidHom
    (decompositionEquiv v w).surjective
theorem finrank_eq_one_of_isFrobeniusAt_one (hram : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hFrob : IsFrobeniusAt K L 1 v.asIdeal w.asIdeal) :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  rw [finrank_eq_card_stabilizer, stabilizer_eq_stabilizer_asIdeal,
    ← hFrob.zpowers_eq_decomposition hram,
    Subgroup.zpowers_one_eq_bot, Subgroup.card_bot]
omit [IsGalois K L] in
private theorem base_uniformizer (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    ∃ π : (v.adicCompletion K)ˣ,
      unitsValuation w (Units.map (completionMap v w) π) =
        Multiplicative.ofAdd (-1 : ℤ) := by
  refine ⟨uniformizer v, ?_⟩
  apply WithZero.coe_injective
  rw [coe_unitsValuation]
  change Valued.v ((completionMap v w)
    (algebraMap K (v.adicCompletion K) (integralUniformizer v : K))) =
      (WithZero.exp (-1 : ℤ) : ℤᵐ⁰)
  rw [completionMap_algebraMap]
  change Valued.v (((algebraMap K L) (integralUniformizer v : K) : L) :
    w.adicCompletion L) = _
  rw [w.valuedAdicCompletion_eq_valuation',
    ← v.valuation_liesOver L w (integralUniformizer v : K),
    h, pow_one, v.valuation_of_algebraMap]
  exact valued_integralUniformizer v
omit [IsGalois K L] in
private theorem integral_coboundary (h : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (g : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    (y : (w.adicCompletion L)ˣ) :
    ∃ z ∈ unitGroup w, g • z / z = g • y / y := by
  obtain ⟨π, hπ⟩ := base_uniformizer v w h
  let t : (w.adicCompletion L)ˣ := Units.map (completionMap v w) π
  have ht : g • t = t := by
    apply Units.ext
    change g (completionMap v w (π : v.adicCompletion K)) =
      completionMap v w (π : v.adicCompletion K)
    exact g.commutes (π : v.adicCompletion K)
  let n : ℤ := (unitsValuation w y).toAdd
  let z := y * t ^ n
  have htval : Valued.v (t : w.adicCompletion L) = WithZero.exp (-1 : ℤ) := by
    rw [← coe_unitsValuation, hπ]
    rfl
  have hn : WithZero.log (Valued.v (y : w.adicCompletion L)) = n := by
    rw [← coe_unitsValuation]
    exact WithZero.log_exp _
  have hz : z ∈ unitGroup w := by
    dsimp [z]
    rw [← hn]
    exact mul_zpow_uniformizer_mem_unitGroup w y t htval
  refine ⟨z, hz, ?_⟩
  dsimp [z]
  change g • (y * t ^ n) / (y * t ^ n) = g • y / y
  rw [smul_mul', smul_zpow', ht]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
omit [IsGalois K L] in
private theorem integral_augmentation_expression
    (h : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {x : (w.adicCompletion L)ˣ}
    (hx : x ∈ Representation.augmentationSubgroup
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
      (w.adicCompletion L)ˣ) :
    ∃ f : (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) →
        (w.adicCompletion L)ˣ,
      (∀ g, f g ∈ unitGroup w) ∧ x = ∏ g, g • f g / f g := by
  classical
  obtain ⟨y, hy⟩ := (Representation.mem_augmentationSubgroup_iff x).mp hx
  choose f hf hfy using fun g => integral_coboundary v w h g (y g)
  refine ⟨f, hf, hy.trans ?_⟩
  exact Finset.prod_congr rfl fun g _ => (hfy g).symm
theorem subsingleton_tateNegOne_unitGroupSubrep (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (Representation.TateNegOne (unitGroupSubrep v w).toRepresentation) := by
  let G := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
  let M := (w.adicCompletion L)ˣ
  have : IsCyclic G := isCyclic_of_ramificationIdx_eq_one v w h
  apply (Representation.subsingleton_tateNegOne_subgroupSubrep_iff
    (unitGroup w) (smul_mem_unitGroup v w)).2
  intro x hx hnx
  have hxker : Additive.ofMul x ∈
      LinearMap.ker (Representation.ofMulDistribMulAction G M).norm := by
    rw [LinearMap.mem_ker, Representation.norm_ofMulDistribMulAction]
    exact congrArg Additive.ofMul hnx
  let xker : LinearMap.ker (Representation.ofMulDistribMulAction G M).norm :=
    ⟨Additive.ofMul x, hxker⟩
  have hsub : Subsingleton
      (Representation.TateNegOne (Representation.ofMulDistribMulAction G M)) :=
    Representation.subsingleton_tateNegOne_units
  have hzero : (Submodule.Quotient.mk xker :
      Representation.TateNegOne (Representation.ofMulDistribMulAction G M)) = 0 :=
    @Subsingleton.elim _ hsub _ _
  have haug : x ∈ Representation.augmentationSubgroup G M :=
    (Representation.mem_coinvariantsKer_ofMulDistribMulAction
      (Additive.ofMul x)).mp
      ((Representation.TateNegOne.mk_eq_zero_iff _ xker).mp hzero)
  exact integral_augmentation_expression v w h haug
theorem subsingleton_tateZero_unitGroupSubrep (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (Representation.TateZero (unitGroupSubrep v w).toRepresentation) := by
  have : IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
    isCyclic_of_ramificationIdx_eq_one v w h
  exact Representation.subsingleton_tateZero_of_herbrandQuotient_eq_one
    (unitGroupSubrep v w).toRepresentation
    (hasHerbrandQuotient_unitGroupSubrep v w)
    (subsingleton_tateNegOne_unitGroupSubrep v w h)
    (herbrandQuotient_unitGroupSubrep v w)
theorem map_localNorm_unitGroup (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (unitGroup w).map (localNorm v w) = unitGroup v := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact localNorm_mem_integral_units v w hy
  · intro x hx
    let G := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
    let x' : (w.adicCompletion L)ˣ := Units.map (completionMap v w) x
    have hx' : x' ∈ unitGroup w := by
      apply (units_map_completionMap_mem_iff v w).2
      exact hx
    have hfix (σ : G) : σ • x' = x' := by
      apply Units.ext
      change σ (completionMap v w (x : v.adicCompletion K)) =
        completionMap v w (x : v.adicCompletion K)
      exact σ.commutes (x : v.adicCompletion K)
    have hzero := subsingleton_tateZero_unitGroupSubrep v w h
    obtain ⟨y, hy, hnorm⟩ :=
      (Representation.subsingleton_tateZero_subgroupSubrep_iff
        (unitGroup w) (smul_mem_unitGroup v w)).mp hzero x' hx' hfix
    refine ⟨y, hy, ?_⟩
    apply (Units.map_injective (completionMap v w).injective)
    change Units.map (algebraMap (v.adicCompletion K) (w.adicCompletion L))
      ((Units.map (Algebra.norm (v.adicCompletion K))) y) = x'
    exact (Representation.unitsMap_algebraMap_norm y).trans hnorm
theorem unitGroup_le_range_localNorm (h : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitGroup v ≤ (localNorm v w).range := by
  rw [← map_localNorm_unitGroup v w h]
  exact Subgroup.map_le_range _ _
end FinitePlace
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.LiesOverCompat SIC.FinitePlace SIC.InfinitePlace
namespace SIC.FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))
def semilocalFamily : Representation.PermutedFamily ℤ (L ≃ₐ[K] L) (PrimeAbove (L := L) v)
    (fun w => Additive ((PrimeAbove.place v w).adicCompletion L)ˣ) :=
  (completionFamily (L := L) v).toPermutedFamily
theorem semilocalFamily_map (σ : L ≃ₐ[K] L) (w w' : PrimeAbove (L := L) v)
    (h : σ • w = w') (x : Additive ((PrimeAbove.place v w).adicCompletion L)ˣ) :
    ((semilocalFamily (L := L) v).map σ w w' h x).toMul =
      Units.map (completionEquiv σ.toRingEquiv (PrimeAbove.place v w)
        (PrimeAbove.place v w')
        (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ w w' h))
        x.toMul := rfl
abbrev semilocal := (semilocalFamily (L := L) v).sections
theorem semilocal_apply_image (σ : L ≃ₐ[K] L) (w w' : PrimeAbove (L := L) v)
    (h : σ • w = w') (x : ∀ j : PrimeAbove (L := L) v,
      Additive ((PrimeAbove.place v j).adicCompletion L)ˣ) :
    ((semilocal (L := L) v) σ x w').toMul =
      Units.map (completionEquiv σ.toRingEquiv (PrimeAbove.place v w)
        (PrimeAbove.place v w')
        (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ w w' h))
        (x w).toMul := by
  rw [(semilocalFamily (L := L) v).sections_apply_image σ w w' h x]
  exact semilocalFamily_map v σ w w' h (x w)
def semilocalUnitFamily :
    Representation.PermutedFamily ℤ (L ≃ₐ[K] L) (PrimeAbove (L := L) v)
      (fun w => Additive (unitGroup (PrimeAbove.place v w))) :=
  (completionFamily (L := L) v).toPermutedFamilyOfSubgroup
    (fun w => unitGroup (PrimeAbove.place v w)) (by
      intro σ w w' h x
      rw [mem_unitGroup_iff_valued, mem_unitGroup_iff_valued]
      change Valued.v (x : (PrimeAbove.place v w).adicCompletion L) = 1 ↔
        Valued.v (completionEquiv σ.toRingEquiv (PrimeAbove.place v w)
          (PrimeAbove.place v w')
          (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ w w' h)
          (x : (PrimeAbove.place v w).adicCompletion L)) = 1
      rw [valued_completionEquiv])
theorem semilocalUnitFamily_map (σ : L ≃ₐ[K] L)
    (w w' : PrimeAbove (L := L) v) (h : σ • w = w')
    (x : Additive (unitGroup (PrimeAbove.place v w))) :
    (((semilocalUnitFamily (L := L) v).map σ w w' h x).toMul.1 :
      ((PrimeAbove.place v w').adicCompletion L)ˣ) =
      Units.map (completionEquiv σ.toRingEquiv (PrimeAbove.place v w)
        (PrimeAbove.place v w')
        (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ w w' h)) x.toMul.1 := rfl
abbrev semilocalUnits := (semilocalUnitFamily (L := L) v).sections
theorem semilocalUnits_apply_image (σ : L ≃ₐ[K] L)
    (w w' : PrimeAbove (L := L) v) (h : σ • w = w')
    (x : ∀ j : PrimeAbove (L := L) v, Additive (unitGroup (PrimeAbove.place v j))) :
    (((semilocalUnits (L := L) v) σ x w').toMul.1 :
      ((PrimeAbove.place v w').adicCompletion L)ˣ) =
      Units.map (completionEquiv σ.toRingEquiv (PrimeAbove.place v w)
        (PrimeAbove.place v w')
        (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ w w' h)) (x w).toMul.1 := by
  rw [(semilocalUnitFamily (L := L) v).sections_apply_image σ w w' h x]
  exact semilocalUnitFamily_map v σ w w' h (x w)
private theorem semilocalUnitFiber_eq_comp [IsGalois K L]
    (w : PrimeAbove (L := L) v) :
    (semilocalUnitFamily (L := L) v).fiber w =
      (unitGroupSubrep v (PrimeAbove.place v w)).toRepresentation.comp
        (PrimeAbove.decompositionEquiv v w).toMonoidHom := by
  ext σ x
  rfl
def tateZeroSemilocalUnitsEquiv [IsGalois K L] (w : PrimeAbove (L := L) v) :
    Representation.TateZero (semilocalUnits (L := L) v) ≃ₗ[ℤ]
      Representation.TateZero (unitGroupSubrep v (PrimeAbove.place v w)).toRepresentation := by
  exact (semilocalUnitFamily (L := L) v).tateZeroEquivOfFiber w
    (PrimeAbove.exists_smul_eq v w) _ (PrimeAbove.decompositionEquiv v w)
    (semilocalUnitFiber_eq_comp v w)
def tateNegOneSemilocalUnitsEquiv [IsGalois K L] (w : PrimeAbove (L := L) v) :
    Representation.TateNegOne (semilocalUnits (L := L) v) ≃ₗ[ℤ]
      Representation.TateNegOne (unitGroupSubrep v (PrimeAbove.place v w)).toRepresentation := by
  exact (semilocalUnitFamily (L := L) v).tateNegOneEquivOfFiber w
    (PrimeAbove.exists_smul_eq v w) _ (PrimeAbove.decompositionEquiv v w)
    (semilocalUnitFiber_eq_comp v w)
theorem herbrandQuotient_semilocalUnits [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    Representation.herbrandQuotient (semilocalUnits (L := L) v) = 1 := by
  let w : PrimeAbove (L := L) v := Classical.choice inferInstance
  rw [(semilocalUnitFamily (L := L) v).herbrandQuotient_sections w
    (PrimeAbove.exists_smul_eq v w) _ (PrimeAbove.decompositionEquiv v w)
    (semilocalUnitFiber_eq_comp v w)]
  exact herbrandQuotient_unitGroupSubrep v (PrimeAbove.place v w)
theorem subsingleton_tateZero_semilocalUnits [IsGalois K L]
    (w : PrimeAbove (L := L) v) (h : w.1.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (Representation.TateZero (semilocalUnits (L := L) v)) := by
  have hlocal := subsingleton_tateZero_unitGroupSubrep v (PrimeAbove.place v w) h
  let e := tateZeroSemilocalUnitsEquiv v w
  exact e.toEquiv.subsingleton_congr.mpr hlocal
theorem subsingleton_tateNegOne_semilocalUnits [IsGalois K L]
    (w : PrimeAbove (L := L) v) (h : w.1.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (Representation.TateNegOne (semilocalUnits (L := L) v)) := by
  have hlocal := subsingleton_tateNegOne_unitGroupSubrep v (PrimeAbove.place v w) h
  let e := tateNegOneSemilocalUnitsEquiv v w
  exact e.toEquiv.subsingleton_congr.mpr hlocal
end SIC.FinitePlace
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField SIC.FinitePlace
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [IsGalois K L] [IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)]
theorem herbrandQuotient_units_adicCompletion :
    Representation.herbrandQuotient
        (Representation.ofMulDistribMulAction
          (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
          (w.adicCompletion L)ˣ) =
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
  rw [Representation.herbrandQuotient_eq_mul
    (Representation.Subrepresentation.subtype_injective (unitGroupSubrep v w))
    (unitsValuationHom_surjective v w)
    (exact_unitGroupSubrep_unitsValuationHom v w)
    (hasHerbrandQuotient_unitGroupSubrep v w)
    Representation.hasHerbrandQuotient_trivial,
    herbrandQuotient_unitGroupSubrep, Representation.herbrandQuotient_trivial, one_mul,
    Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
theorem card_quotient_range_localNorm :
    Nat.card ((v.adicCompletion K)ˣ ⧸ (localNorm v w).range) =
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
  have h := herbrandQuotient_units_adicCompletion v w
  rw [Representation.herbrandQuotient_units] at h
  exact_mod_cast h
end FinitePlace
namespace InfinitePlace
open scoped SIC.LiesOverCompat SIC.InfinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
omit [NumberField K] [NumberField L] in
private theorem norm_real_of_ramified (hw : w.IsRamified K) (x : w.Completion) :
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw))
      (Algebra.norm v.Completion x) =
      Complex.normSq
        ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw.isComplex) x) := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)
  let f := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw.isComplex
  have : NumberField.ComplexEmbedding.LiesOver
      (NumberField.InfinitePlace.Completion.extensionEmbedding w)
      (NumberField.InfinitePlace.Completion.extensionEmbedding v) :=
    NumberField.InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal w
      (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)
  have hcomm : RingHom.comp (algebraMap ℝ ℂ) (e : v.Completion →+* ℝ) =
      RingHom.comp (f : w.Completion →+* ℂ)
        (algebraMap v.Completion w.Completion) := by
    ext y
    change (e y : ℂ) = f ((algebraMap v.Completion w.Completion) y)
    rw [show (e y : ℂ) = NumberField.InfinitePlace.Completion.extensionEmbedding v y from
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply _ _]
    exact (NumberField.InfinitePlace.Completion.liesOver_extensionEmbedding_apply
      (w := w) (v := v)
      (φ := NumberField.InfinitePlace.Completion.extensionEmbedding w) (x := y)).symm
  have h := Algebra.norm_eq_of_equiv_equiv e f hcomm x
  apply_fun e at h
  simpa [e, f, Algebra.norm_complex_apply] using h
omit [NumberField K] [NumberField L] in
private theorem localNorm_pos_of_ramified (hw : w.IsRamified K) (y : w.Completionˣ) :
    0 < (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw))
      ((localNorm v w y : v.Completionˣ) : v.Completion) := by
  rw [localNorm_val, norm_real_of_ramified v w hw]
  exact Complex.normSq_pos.mpr ((map_ne_zero _).mpr y.ne_zero)
omit [NumberField K] [NumberField L] in
private theorem mem_localNorm_range_of_pos (hw : w.IsRamified K) (x : v.Completionˣ)
    (hx : 0 < (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw))
      (x : v.Completion)) : x ∈ (localNorm v w).range := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)
  let z : v.Completion := e.symm (Real.sqrt (e (x : v.Completion)))
  have hz : z ≠ 0 := by
    intro hz
    have hz' : Real.sqrt (e (x : v.Completion)) = 0 := by
      simpa [z] using congrArg e hz
    exact (Real.sqrt_pos.2 hx).ne' hz'
  let u : v.Completionˣ := Units.mk0 z hz
  have hu : u ^ 2 = x := by
    apply Units.ext
    apply e.injective
    change e (z ^ 2) = e (x : v.Completion)
    rw [map_pow]
    rw [show e z = Real.sqrt (e (x : v.Completion)) by simp [z]]
    exact Real.sq_sqrt hx.le
  exact ⟨Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w)) u,
    by simp [hw.finrank_eq_two v, hu]⟩
omit [NumberField K] [NumberField L] in
theorem localNorm_surjective_of_unramified (hw : w.IsUnramified K) :
    Function.Surjective (localNorm v w) := by
  intro x
  refine ⟨Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w)) x, ?_⟩
  simp [hw.finrank_eq_one v]
omit [NumberField K] [NumberField L] in
theorem mem_range_localNorm_iff_pos (hw : w.IsRamified K) (x : v.Completionˣ) :
    x ∈ (localNorm v w).range ↔
      0 < (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw))
        (x : v.Completion) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact localNorm_pos_of_ramified v w hw y
  · exact mem_localNorm_range_of_pos v w hw x
omit [NumberField K] [NumberField L] in
theorem card_quotient_range_localNorm :
    Nat.card (v.Completionˣ ⧸ (localNorm v w).range) =
      Module.finrank v.Completion w.Completion := by
  rcases w.isUnramified_or_isRamified K with hw | hw
  · rw [(localNorm v w).range_eq_top_of_surjective
      (localNorm_surjective_of_unramified v w hw)]
    simpa [Subgroup.index] using (show (⊤ : Subgroup v.Completionˣ).index = 1 by simp).trans
      (hw.finrank_eq_one v).symm
  · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (NumberField.InfinitePlace.IsRamified.liesOver_isReal_under w v hw)
    have hindex : (localNorm v w).range.index = 2 := by
      have hrange : (localNorm v w).range =
          (Units.posSubgroup ℝ).comap (Units.map e) := by
        ext x
        exact mem_range_localNorm_iff_pos v w hw x
      rw [hrange, Subgroup.index_comap_of_surjective _]
      · exact Units.index_posSubgroup ℝ
      · intro x
        refine ⟨Units.map e.symm x, ?_⟩
        apply Units.ext
        simp [Units.map]
    exact hindex.trans (hw.finrank_eq_two v).symm
omit [NumberField K] [NumberField L] in
theorem isCyclic_algEquiv_completion :
    IsCyclic (w.Completion ≃ₐ[v.Completion] w.Completion) := by
  have hcard : Nat.card (w.Completion ≃ₐ[v.Completion] w.Completion) ≤ 2 := by
    rw [← Fintype.card_eq_nat_card]
    refine (AlgEquiv.card_le).trans ?_
    rcases w.isUnramified_or_isRamified K with hw | hw
    · rw [hw.finrank_eq_one v]
      omega
    · rw [hw.finrank_eq_two v]
  have hpos : 0 < Nat.card (w.Completion ≃ₐ[v.Completion] w.Completion) := Nat.card_pos
  have h : Nat.card (w.Completion ≃ₐ[v.Completion] w.Completion) = 1 ∨
      Nat.card (w.Completion ≃ₐ[v.Completion] w.Completion) = 2 := by omega
  apply isCyclic_of_card_dvd_prime (p := 2)
  rcases h with h | h
  · simp only [h, one_dvd]
  · simp only [h, dvd_refl]
omit [NumberField K] [NumberField L] in
theorem herbrandQuotient_units_completion [IsGalois K L] :
    Representation.herbrandQuotient
        (Representation.ofMulDistribMulAction (w.Completion ≃ₐ[v.Completion] w.Completion)
          w.Completionˣ) =
      Module.finrank v.Completion w.Completion := by
  let _ : IsCyclic (w.Completion ≃ₐ[v.Completion] w.Completion) :=
    isCyclic_algEquiv_completion v w
  rw [Representation.herbrandQuotient_units]
  exact_mod_cast card_quotient_range_localNorm v w
end InfinitePlace
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.LiesOverCompat SIC.FinitePlace SIC.InfinitePlace
namespace SIC.InfinitePlace
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : NumberField.InfinitePlace K)
def semilocalFamily : Representation.PermutedFamily ℤ (L ≃ₐ[K] L) (PlaceAbove (L := L) v)
    (fun w => Additive w.1.Completionˣ) :=
  (completionFamily (L := L) v).toPermutedFamily
omit [NumberField K] [NumberField L] in
theorem semilocalFamily_map (σ : L ≃ₐ[K] L) (w w' : PlaceAbove (L := L) v)
    (h : σ • w = w') (x : Additive w.1.Completionˣ) :
    (semilocalFamily (L := L) v).map σ w w' h x =
      Additive.ofMul (Units.map (completionEquiv σ.toRingEquiv w.1 w'.1
        (PlaceAbove.mapEquiv_coe_eq_of_smul_eq v σ w w' h)).toMonoidHom x.toMul) :=
  rfl
abbrev semilocal := (semilocalFamily (L := L) v).sections
omit [NumberField K] [NumberField L] in
theorem semilocal_apply_image (σ : L ≃ₐ[K] L) (w w' : PlaceAbove (L := L) v)
    (h : σ • w = w') (x : ∀ u : PlaceAbove (L := L) v, Additive u.1.Completionˣ) :
    semilocal (L := L) v σ x w' =
      (semilocalFamily (L := L) v).map σ w w' h (x w) :=
  (semilocalFamily (L := L) v).sections_apply_image σ w w' h x
theorem herbrandQuotient_semilocal [IsGalois K L]
    (w : PlaceAbove (L := L) v) :
    Representation.herbrandQuotient (semilocal (L := L) v) =
      Module.finrank v.Completion w.1.Completion := by
  rw [(semilocalFamily (L := L) v).herbrandQuotient_sections w
    (PlaceAbove.exists_smul_eq v w) _ (PlaceAbove.decompositionEquiv v w)
    ((completionFamily (L := L) v).toPermutedFamily_fiber
      (PlaceAbove.exists_smul_eq v) (sum_finrank_placeAbove v) w)]
  exact herbrandQuotient_units_completion v w.1
end SIC.InfinitePlace
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField SIC.LiesOverCompat SIC.FinitePlace SIC.InfinitePlace
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
abbrev sCoordinateRep (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (Representation.pi (fun v : NumberField.InfinitePlace K =>
    InfinitePlace.semilocal (L := L) v)).prod
    ((Representation.pi (fun v : S => FinitePlace.semilocal (L := L) v.1)).prod
      (Representation.pi (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        FinitePlace.semilocalUnits (L := L) v.1)))
private def sComponentsLinearEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sSubrep (L := L) S).toSubmodule ≃ₗ[ℤ] ((∀ v : NumberField.InfinitePlace K,
        ∀ w : InfinitePlace.PlaceAbove (L := L) v, Additive w.1.Completionˣ) ×
      ((∀ v : S, ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
        Additive ((FinitePlace.PrimeAbove.place v.1 w).adicCompletion L)ˣ) ×
      (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
          Additive (FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v.1 w))))) := by
  let eInf : Additive (∀ v : NumberField.InfinitePlace K,
      ∀ w : InfinitePlace.PlaceAbove (L := L) v, w.1.Completionˣ) ≃+
      (∀ v : NumberField.InfinitePlace K,
        ∀ w : InfinitePlace.PlaceAbove (L := L) v, Additive w.1.Completionˣ) :=
    (AddEquiv.piAdditive _).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.piAdditive _)
  let eF : Additive (∀ v : S,
      ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
        ((FinitePlace.PrimeAbove.place v.1 w).adicCompletion L)ˣ) ≃+
      (∀ v : S, ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
        Additive ((FinitePlace.PrimeAbove.place v.1 w).adicCompletion L)ˣ) :=
    (AddEquiv.piAdditive _).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.piAdditive _)
  let eU : Additive (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
        FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v.1 w)) ≃+
      (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        ∀ w : FinitePlace.PrimeAbove (L := L) v.1,
          Additive (FinitePlace.unitGroup (FinitePlace.PrimeAbove.place v.1 w))) :=
    (AddEquiv.piAdditive _).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.piAdditive _)
  exact (((sComponentsEquiv S).toAdditive.trans
    (AddEquiv.prodAdditive _ _)).trans
      (eInf.prodCongr ((AddEquiv.prodAdditive _ _).trans (eF.prodCongr eU)))).toIntLinearEquiv
private theorem sComponentsLinearEquiv_infinite (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : (sSubrep (L := L) S).toSubmodule) (v : NumberField.InfinitePlace K)
    (w : InfinitePlace.PlaceAbove (L := L) v) :
    (sComponentsLinearEquiv S x).1 v w =
      Additive.ofMul (infiniteComponent L w.1 x.1.toMul) := rfl
private theorem sComponentsLinearEquiv_inside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : (sSubrep (L := L) S).toSubmodule) (v : S)
    (w : FinitePlace.PrimeAbove (L := L) v.1) :
    (sComponentsLinearEquiv S x).2.1 v w =
      Additive.ofMul (finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1.toMul) := rfl
private theorem sComponentsLinearEquiv_outside (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : (sSubrep (L := L) S).toSubmodule)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})
    (w : FinitePlace.PrimeAbove (L := L) v.1) :
    (((sComponentsLinearEquiv S x).2.2 v w).toMul.1 :
      ((FinitePlace.PrimeAbove.place v.1 w).adicCompletion L)ˣ) =
      finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1.toMul := rfl
private theorem sComponentsLinearEquiv_smul_infinite
    (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (x : (sSubrep (L := L) S).toSubmodule) (v : NumberField.InfinitePlace K)
    (w' : InfinitePlace.PlaceAbove (L := L) v) :
    (sComponentsLinearEquiv S ((sSubrep S).toRepresentation σ x)).1 v w' =
      InfinitePlace.semilocal (L := L) v σ ((sComponentsLinearEquiv S x).1 v) w' := by
  let w := σ⁻¹ • w'
  have hw : σ • w = w' := by simp [w]
  rw [sComponentsLinearEquiv_infinite,
    InfinitePlace.semilocal_apply_image v σ w w' hw,
    InfinitePlace.semilocalFamily_map v σ w w' hw]
  rw [sComponentsLinearEquiv_infinite]
  have hplace := InfinitePlace.PlaceAbove.mapEquiv_coe_eq_of_smul_eq v σ w w' hw
  change Additive.ofMul (infiniteComponent L w'.1 (σ • x.1.toMul)) =
    Additive.ofMul (Units.map (InfinitePlace.completionEquiv σ.toRingEquiv w.1 w'.1
      hplace) (infiniteComponent L w.1 x.1.toMul))
  rw [smul_def, infiniteComponent_congr σ.toRingEquiv w.1 w'.1 hplace]
private theorem sComponentsLinearEquiv_smul_inside
    (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (x : (sSubrep (L := L) S).toSubmodule) (v : S)
    (w' : FinitePlace.PrimeAbove (L := L) v.1) :
    (sComponentsLinearEquiv S ((sSubrep S).toRepresentation σ x)).2.1 v w' =
      FinitePlace.semilocal (L := L) v.1 σ ((sComponentsLinearEquiv S x).2.1 v) w' := by
  let w := σ⁻¹ • w'
  have hw : σ • w = w' := by simp [w]
  rw [sComponentsLinearEquiv_inside]
  change finiteComponent L (FinitePlace.PrimeAbove.place v.1 w') (σ • x.1.toMul) =
    ((FinitePlace.semilocal (L := L) v.1) σ
      ((sComponentsLinearEquiv S x).2.1 v) w').toMul
  rw [FinitePlace.semilocal_apply_image v.1 σ w w' hw,
    sComponentsLinearEquiv_inside]
  have hplace := FinitePlace.PrimeAbove.mapEquiv_place_eq_of_smul_eq v.1 σ w w' hw
  rw [smul_def, finiteComponent_congr σ.toRingEquiv _ _ hplace]
  rfl
private theorem sComponentsLinearEquiv_smul_outside
    (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (x : (sSubrep (L := L) S).toSubmodule)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})
    (w' : FinitePlace.PrimeAbove (L := L) v.1) :
    (sComponentsLinearEquiv S ((sSubrep S).toRepresentation σ x)).2.2 v w' =
      FinitePlace.semilocalUnits (L := L) v.1 σ ((sComponentsLinearEquiv S x).2.2 v) w' := by
  apply Subtype.ext
  let w := σ⁻¹ • w'
  have hw : σ • w = w' := by simp [w]
  change (((sComponentsLinearEquiv S ((sSubrep S).toRepresentation σ x)).2.2 v w').toMul.1 :
    ((FinitePlace.PrimeAbove.place v.1 w').adicCompletion L)ˣ) =
    (((FinitePlace.semilocalUnits (L := L) v.1) σ
      ((sComponentsLinearEquiv S x).2.2 v) w').toMul.1 :
        ((FinitePlace.PrimeAbove.place v.1 w').adicCompletion L)ˣ)
  rw [sComponentsLinearEquiv_outside,
    FinitePlace.semilocalUnits_apply_image v.1 σ w w' hw,
    sComponentsLinearEquiv_outside]
  have hplace := FinitePlace.PrimeAbove.mapEquiv_place_eq_of_smul_eq v.1 σ w w' hw
  change finiteComponent L (FinitePlace.PrimeAbove.place v.1 w') (σ • x.1.toMul) =
    Units.map (FinitePlace.completionEquiv σ.toRingEquiv
      (FinitePlace.PrimeAbove.place v.1 w)
      (FinitePlace.PrimeAbove.place v.1 w') hplace)
      (finiteComponent L (FinitePlace.PrimeAbove.place v.1 w) x.1.toMul)
  rw [smul_def, finiteComponent_congr σ.toRingEquiv _ _ hplace]
def sComponentsRepEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sSubrep (L := L) S).toRepresentation.Equiv (sCoordinateRep (L := L) S) := by
  apply Representation.Equiv.mk (sComponentsLinearEquiv S)
  intro σ
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext v w'
    exact sComponentsLinearEquiv_smul_infinite S σ x v w'
  · apply Prod.ext
    · funext v w'
      exact sComponentsLinearEquiv_smul_inside S σ x v w'
    · funext v w'
      exact sComponentsLinearEquiv_smul_outside S σ x v w'
private theorem herbrandQuotient_outside [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Representation.herbrandQuotient
      (Representation.pi (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        FinitePlace.semilocalUnits (L := L) v.1)) = 1 := by
  classical
  let R := FinitePlace.ramifiedSet K L
  let E : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S} :=
    R.subtype (fun v => v ∉ S)
  let ρOut := fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
    FinitePlace.semilocalUnits (L := L) v.1
  have hUnramified (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) (hv : v ∉ E)
      (w : FinitePlace.PrimeAbove (L := L) v.1) :
      w.1.ramificationIdx (𝓞 K) = 1 := by
    apply FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet
      (FinitePlace.PrimeAbove.place v.1 w)
    simpa only [FinitePlace.PrimeAbove.below_place] using
      (show v.1 ∉ R by simpa [E] using hv)
  have hZero : ∀ v, v ∉ E → Subsingleton (Representation.TateZero (ρOut v)) := by
    intro v hv
    let w : FinitePlace.PrimeAbove (L := L) v.1 := Classical.choice inferInstance
    exact FinitePlace.subsingleton_tateZero_semilocalUnits v.1 w (hUnramified v hv w)
  have hNeg : ∀ v, v ∉ E → Subsingleton (Representation.TateNegOne (ρOut v)) := by
    intro v hv
    let w : FinitePlace.PrimeAbove (L := L) v.1 := Classical.choice inferInstance
    exact FinitePlace.subsingleton_tateNegOne_semilocalUnits v.1 w (hUnramified v hv w)
  rw [show Representation.herbrandQuotient (Representation.pi ρOut) =
      (∏ v ∈ E, Representation.herbrandQuotient (ρOut v)) from
    Representation.herbrandQuotient_pi_of_subsingleton_outside ρOut E hZero hNeg]
  simp [ρOut, FinitePlace.herbrandQuotient_semilocalUnits]
theorem herbrandQuotient_sSubrep_empty [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    (wi : ∀ v : NumberField.InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v) :
    Representation.herbrandQuotient (sSubrep (K := K) (L := L) ∅).toRepresentation =
      ∏ v : NumberField.InfinitePlace K,
        (Module.finrank v.Completion (wi v).1.Completion : ℚ) := by
  classical
  have hFin : Representation.herbrandQuotient (Representation.pi
      (fun v : (∅ : Finset (HeightOneSpectrum (𝓞 K))) =>
        FinitePlace.semilocal (L := L) v.1)) = 1 :=
    Representation.herbrandQuotient_eq_one_of_finite _
  rw [Representation.herbrandQuotient_equiv (sComponentsRepEquiv ∅),
    Representation.herbrandQuotient_prod, Representation.herbrandQuotient_prod,
    hFin, herbrandQuotient_outside ∅, mul_one, mul_one,
    Representation.herbrandQuotient_pi]
  apply Finset.prod_congr rfl
  intro v _
  exact InfinitePlace.herbrandQuotient_semilocal v (wi v)
theorem hasHerbrandQuotient_sSubrep_empty [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    Representation.HasHerbrandQuotient (sSubrep (K := K) (L := L) ∅).toRepresentation := by
  classical
  let wi : ∀ v : NumberField.InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v :=
    fun _ => Classical.choice inferInstance
  rw [Representation.hasHerbrandQuotient_iff_ne_zero, herbrandQuotient_sSubrep_empty wi]
  apply ne_of_gt
  apply Finset.prod_pos
  intro v _
  exact_mod_cast Module.finrank_pos
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NumberField
namespace SIC.IdeleClassGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
theorem hasHerbrandQuotient :
    Representation.HasHerbrandQuotient
      (Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
        (NumberField.IdeleClassGroup (𝓞 L) L)) := by
  exact Representation.HasHerbrandQuotient.of_exact_of_finite_coker
    (IdeleGroup.sUnitsToSSubrep_injective (K := K) (L := L) ∅)
    (IdeleGroup.exact_sUnitsToSSubrep_sClassMapLinear (K := K) (L := L) ∅)
    (IdeleGroup.finite_sClassMapLinear_cokernel (K := K) (L := L))
    (IdeleGroup.hasHerbrandQuotient_ordinaryUnits (K := K) (L := L))
    (IdeleGroup.hasHerbrandQuotient_sSubrep_empty (K := K) (L := L))
theorem herbrandQuotient :
    Representation.herbrandQuotient
      (Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
        (NumberField.IdeleClassGroup (𝓞 L) L)) = (Module.finrank K L : ℚ) := by
  classical
  let wi : ∀ v : InfinitePlace K, InfinitePlace.PlaceAbove (L := L) v :=
    fun _ => Classical.choice inferInstance
  have hU := IdeleGroup.hasHerbrandQuotient_ordinaryUnits (K := K) (L := L)
  have hmul := Representation.herbrandQuotient_eq_mul_of_finite_coker
    (IdeleGroup.sUnitsToSSubrep_injective (K := K) (L := L) ∅)
    (IdeleGroup.exact_sUnitsToSSubrep_sClassMapLinear (K := K) (L := L) ∅)
    (IdeleGroup.finite_sClassMapLinear_cokernel (K := K) (L := L)) hU
    (hasHerbrandQuotient (K := K) (L := L))
  apply mul_left_cancel₀ ((Representation.hasHerbrandQuotient_iff_ne_zero _).mp hU)
  calc
    _ = Representation.herbrandQuotient
        (IdeleGroup.sSubrep (K := K) (L := L) ∅).toRepresentation := hmul.symm
    _ = (Module.finrank K L : ℚ) * Representation.herbrandQuotient
        (IdeleGroup.ordinaryUnitsRep (K := K) (L := L)) :=
      (IdeleGroup.herbrandQuotient_sSubrep_empty wi).trans
        (IdeleGroup.herbrandQuotient_ordinaryUnits wi).symm
    _ = _ := mul_comm _ _
theorem firstInequality :
    Module.finrank K L ≤
      Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (norm (K := K) (L := L)).range) := by
  let ρ := Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
    (NumberField.IdeleClassGroup (𝓞 L) L)
  have hden : (1 : ℚ) ≤ Nat.card (Representation.TateNegOne ρ) := by
    exact_mod_cast (@Nat.card_pos (Representation.TateNegOne ρ) ⟨0⟩
      (hasHerbrandQuotient (K := K) (L := L)).finite_tateNegOne)
  have hnum : 0 ≤ (Nat.card (Representation.TateZero ρ) : ℚ) := Nat.cast_nonneg _
  have hle : (Module.finrank K L : ℚ) ≤ Nat.card (Representation.TateZero ρ) := by
    calc
      _ = (Nat.card (Representation.TateZero ρ) : ℚ) /
            Nat.card (Representation.TateNegOne ρ) := by
          rw [← Representation.herbrandQuotient, herbrandQuotient (K := K) (L := L)]
      _ ≤ _ := div_le_self hnum hden
  have hcard : Nat.card (Representation.TateZero ρ) =
      Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (norm (K := K) (L := L)).range) :=
    Nat.card_congr (tateZeroEquiv (K := K) (L := L)).toEquiv
  rw [hcard] at hle
  exact_mod_cast hle
end SIC.IdeleClassGroup
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
theorem firstInequality :
    Module.finrank K L ≤ Nat.card (NumberField.IdeleGroup (𝓞 K) K ⧸
      (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)) := by
  calc
    _ ≤ Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (IdeleClassGroup.norm (K := K) (L := L)).range) :=
      IdeleClassGroup.firstInequality (K := K) (L := L)
    _ = _ := (Nat.card_congr (IdeleClassGroup.normResidueEquiv
      (K := K) (L := L))).symm
end SIC.IdeleGroup
end
end

section
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField WithZero
namespace SIC
universe u
namespace FinitePlace
variable {K : Type u} [Field K] [NumberField K]
noncomputable def modulusExponent
    (m : Ideal (NumberField.RingOfIntegers K))
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) : ℕ :=
  Multiset.count v.asIdeal (normalizedFactors m)
theorem ne_bot_of_modulusExponent_ne_zero
    {m : Ideal (NumberField.RingOfIntegers K)}
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K)}
    (hv : modulusExponent m v ≠ 0) : m ≠ ⊥ := by
  intro heq
  change Multiset.count v.asIdeal (normalizedFactors m) ≠ 0 at hv
  rw [heq, show (⊥ : Ideal (NumberField.RingOfIntegers K)) = 0 from rfl,
    normalizedFactors_zero] at hv
  simp at hv
theorem modulusExponent_ne_zero_iff
    {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    modulusExponent m v ≠ 0 ↔ v.asIdeal ∣ m := by
  rw [modulusExponent, Multiset.count_ne_zero]
  rw [Ideal.mem_normalizedFactors_iff hm]
  simp only [v.isPrime, true_and, Ideal.dvd_iff_le]
theorem modulusExponent_eq_zero_iff
    {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    modulusExponent m v = 0 ↔ ¬ v.asIdeal ∣ m := by
  rw [← not_iff_not]
  simp only [not_not]
  exact modulusExponent_ne_zero_iff hm v
theorem not_dvd_of_isCoprime {m I : Ideal (NumberField.RingOfIntegers K)}
    (h : IsCoprime I m) {v : HeightOneSpectrum (NumberField.RingOfIntegers K)}
    (hv : modulusExponent m v ≠ 0) : ¬ v.asIdeal ∣ I := by
  have hm := ne_bot_of_modulusExponent_ne_zero hv
  have hdiv := (modulusExponent_ne_zero_iff hm v).mp hv
  intro hI
  have ht : (⊤ : Ideal (NumberField.RingOfIntegers K)) ≤ v.asIdeal := by
    rw [← Ideal.isCoprime_iff_sup_eq.mp h]
    exact sup_le (Ideal.dvd_iff_le.mp hI) (Ideal.dvd_iff_le.mp hdiv)
  exact v.isPrime.ne_top (top_le_iff.mp ht)
theorem modulusExponent_eq_zero_of_isCoprime
    {m : Ideal (NumberField.RingOfIntegers K)}
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (h : IsCoprime v.asIdeal m) : modulusExponent m v = 0 := by
  by_contra hv
  exact (not_dvd_of_isCoprime h hv) (dvd_refl v.asIdeal)
theorem isCoprime_iff_modulusExponent_eq_zero
    {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    IsCoprime v.asIdeal m ↔ modulusExponent m v = 0 := by
  rw [modulusExponent_eq_zero_iff hm v]
  constructor
  · intro hcop hdiv
    have hv := (modulusExponent_ne_zero_iff hm v).mpr hdiv
    exact (not_dvd_of_isCoprime hcop hv) (dvd_refl v.asIdeal)
  · intro hnot
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hsup
    have heq : v.asIdeal = v.asIdeal ⊔ m :=
      v.isMaximal.eq_of_le hsup le_sup_left
    exact hnot (Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq heq.symm))
theorem modulusExponent_eq_multiplicity
    {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    modulusExponent m v = multiplicity v.asIdeal m := by
  exact IsDedekindDomain.HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hm v
theorem eventually_modulusExponent_eq_zero
    (m : Ideal (NumberField.RingOfIntegers K)) :
    ∀ᶠ v : HeightOneSpectrum (NumberField.RingOfIntegers K) in Filter.cofinite,
      modulusExponent m v = 0 := by
  by_cases hm : m = ⊥
  · subst m
    change ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      Multiset.count v.asIdeal (normalizedFactors (0 : Ideal (𝓞 K))) = 0
    rw [normalizedFactors_zero]
    simp
  rw [Filter.eventually_cofinite]
  have heq :
      {v : HeightOneSpectrum (NumberField.RingOfIntegers K) |
        ¬ modulusExponent m v = 0} = {v | v.asIdeal ∣ m} := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      not_congr (modulusExponent_eq_zero_iff hm v), not_not]
  rw [heq]
  exact Ideal.finite_factors hm
theorem finite_setOf_modulusExponent_ne_zero (m : Ideal (NumberField.RingOfIntegers K)) :
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K) |
      modulusExponent m v ≠ 0}.Finite :=
  Filter.eventually_cofinite.mp (eventually_modulusExponent_eq_zero m)
noncomputable def modulusSupport (m : Ideal (NumberField.RingOfIntegers K)) :
    Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  (finite_setOf_modulusExponent_ne_zero m).toFinset
@[simp]
theorem mem_modulusSupport {m : Ideal (NumberField.RingOfIntegers K)}
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K)} :
    v ∈ modulusSupport m ↔ modulusExponent m v ≠ 0 :=
  Set.Finite.mem_toFinset _
theorem mem_modulusSupport_of_le {m : Ideal (NumberField.RingOfIntegers K)}
    (hm : m ≠ ⊥) {v : HeightOneSpectrum (NumberField.RingOfIntegers K)}
    (h : m ≤ v.asIdeal) : v ∈ modulusSupport m := by
  exact mem_modulusSupport.mpr ((modulusExponent_ne_zero_iff hm v).mpr
    (Ideal.dvd_iff_le.mpr h))
theorem mem_modulusSupport_iff_le {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K)} :
    v ∈ modulusSupport m ↔ m ≤ v.asIdeal := by
  rw [mem_modulusSupport, modulusExponent_ne_zero_iff hm, Ideal.dvd_iff_le]
theorem modulusSupport_subset_of_le {m m' : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (h : m ≤ m') : modulusSupport m' ⊆ modulusSupport m := by
  have hm' : m' ≠ ⊥ := ne_bot_of_le_ne_bot hm h
  intro v hv
  exact (mem_modulusSupport_iff_le hm).mpr
    (h.trans ((mem_modulusSupport_iff_le hm').mp hv))
open scoped Classical in
theorem modulusSupport_mul {m n : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    (hn : n ≠ ⊥) : modulusSupport (m * n) = modulusSupport m ∪ modulusSupport n := by
  have hmn : m * n ≠ ⊥ := mul_ne_zero hm hn
  ext v
  rw [mem_modulusSupport_iff_le hmn, Finset.mem_union,
    mem_modulusSupport_iff_le hm, mem_modulusSupport_iff_le hn]
  exact v.isPrime.mul_le
open scoped Classical in
theorem modulusSupport_prod {ι : Type*} (s : Finset ι)
    (f : ι → Ideal (NumberField.RingOfIntegers K)) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    modulusSupport (∏ i ∈ s, f i) = s.biUnion fun i ↦ modulusSupport (f i) := by
  have hprod : (∏ i ∈ s, f i) ≠ ⊥ := by
    change (∏ i ∈ s, f i) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr hf
  ext v
  rw [mem_modulusSupport_iff_le hprod, Finset.mem_biUnion]
  constructor
  · intro hp
    obtain ⟨i, hi, hfi⟩ := v.isPrime.prod_le.mp hp
    exact ⟨i, hi, (mem_modulusSupport_iff_le (hf i hi)).mpr hfi⟩
  · rintro ⟨i, hi, hfi⟩
    exact v.isPrime.prod_le.mpr
      ⟨i, hi, (mem_modulusSupport_iff_le (hf i hi)).mp hfi⟩
theorem modulusSupport_asIdeal (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    modulusSupport v.asIdeal = {v} := by
  ext w
  rw [mem_modulusSupport_iff_le v.ne_bot, Finset.mem_singleton]
  constructor
  · intro h
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isMaximal.ne_top h).symm
  · rintro rfl
    exact le_refl _
theorem modulusSupport_prod_asIdeal
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    modulusSupport (∏ v ∈ S, v.asIdeal) = S := by
  classical
  rw [modulusSupport_prod S (fun v ↦ v.asIdeal) (fun v _ ↦ v.ne_bot)]
  simp_rw [modulusSupport_asIdeal]
  simp
omit [NumberField K] in
theorem prod_asIdeal_ne_bot
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    (∏ v ∈ S, v.asIdeal) ≠ ⊥ := by
  change (∏ v ∈ S, v.asIdeal) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun v _ ↦ v.ne_bot)
open scoped Classical in
theorem modulusSupport_mul_prod_asIdeal {a : Ideal (NumberField.RingOfIntegers K)}
    (ha : a ≠ ⊥) (T : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    modulusSupport (a * ∏ v ∈ T, v.asIdeal) = modulusSupport a ∪ T := by
  rw [modulusSupport_mul ha (prod_asIdeal_ne_bot T), modulusSupport_prod_asIdeal]
theorem exists_lt_modulusExponent (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (n : HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ) :
    ∃ m : Ideal (NumberField.RingOfIntegers K), m ≠ ⊥ ∧
      (∀ v ∈ S, n v < modulusExponent m v) ∧ modulusSupport m ⊆ S := by
  classical
  let N := S.sup n + 1
  let b : Ideal (NumberField.RingOfIntegers K) := ∏ v ∈ S, v.asIdeal
  have hb : b ≠ ⊥ := prod_asIdeal_ne_bot S
  have hbSupport : modulusSupport b = S := modulusSupport_prod_asIdeal S
  let m := b ^ N
  have hm : m ≠ ⊥ := pow_ne_zero N hb
  refine ⟨m, hm, ?_, ?_⟩
  · intro v hv
    have hdiv : v.asIdeal ∣ b := Finset.dvd_prod_of_mem _ hv
    have hpow : v.asIdeal ^ N ∣ m := pow_dvd_pow_of_dvd hdiv N
    have hN : N ≤ modulusExponent m v := by
      rw [modulusExponent_eq_multiplicity hm]
      exact (FiniteMultiplicity.of_prime_left v.prime hm).pow_dvd_iff_le_multiplicity.mp hpow
    exact (Nat.succ_le_succ (Finset.le_sup hv)).trans hN
  · intro w hw
    have hle : m ≤ w.asIdeal := (mem_modulusSupport_iff_le hm).mp hw
    have hb_le : b ≤ w.asIdeal := w.isPrime.le_of_pow_le hle
    exact hbSupport ▸ (mem_modulusSupport_iff_le hb).mpr hb_le
theorem intValuation_le_of_mem_modulus {m : Ideal (NumberField.RingOfIntegers K)}
    {x : NumberField.RingOfIntegers K} (hx : x ∈ m)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    v.intValuation x ≤ WithZero.exp (-(modulusExponent m v : ℤ)) := by
  by_cases hm : m = ⊥
  · have : x = 0 := by simpa [hm] using hx
    simp [this]
  · apply (v.intValuation_le_pow_iff_mem x (modulusExponent m v)).mpr
    have hle : m ≤ v.asIdeal ^ modulusExponent m v := by
      calc
        m = ⨅ w : HeightOneSpectrum (NumberField.RingOfIntegers K),
          w.maxPowDividing m := (Ideal.iInf_maxPowDividing_eq hm).symm
        _ ≤ v.maxPowDividing m := iInf_le _ v
        _ = v.asIdeal ^ modulusExponent m v := by
          rw [v.maxPowDividing_eq_pow_multiplicity hm,
            ← modulusExponent_eq_multiplicity hm]
    exact hle hx
theorem mem_modulus_of_forall_intValuation_le {m : Ideal (NumberField.RingOfIntegers K)}
    (hm : m ≠ ⊥) {x : NumberField.RingOfIntegers K}
    (h : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      modulusExponent m v ≠ 0 → v.intValuation x ≤ WithZero.exp (-(modulusExponent m v : ℤ))) :
    x ∈ m := by
  rw [← Ideal.iInf_maxPowDividing_eq hm]
  refine (Submodule.mem_iInf _).mpr ?_
  intro v
  rw [v.maxPowDividing_eq_pow_multiplicity hm,
    ← modulusExponent_eq_multiplicity hm]
  by_cases hv : modulusExponent m v = 0
  · simp [hv]
  · exact (v.intValuation_le_pow_iff_mem x _).mp (h v hv)
def rayUnitGroup
    (m : Ideal (NumberField.RingOfIntegers K))
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Subgroup (v.adicCompletion K)ˣ :=
  higherUnitGroup v (modulusExponent m v)
theorem rayUnitGroup_le_unitGroup
    (m : Ideal (NumberField.RingOfIntegers K))
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    rayUnitGroup m v ≤ unitGroup v :=
  higherUnitGroup_le_unitGroup v _
theorem rayUnitGroup_eq_of_exponent_eq_zero
    {m : Ideal (NumberField.RingOfIntegers K)}
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K)}
    (h : modulusExponent m v = 0) :
    rayUnitGroup m v = unitGroup v := by
  simp [rayUnitGroup, h]
theorem isOpen_rayUnitGroup
    (m : Ideal (NumberField.RingOfIntegers K))
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    IsOpen (rayUnitGroup m v : Set (v.adicCompletion K)ˣ) := by
  exact isOpen_higherUnitGroup v _
theorem modulusExponent_anti {m m' : Ideal (𝓞 K)} (hm : m ≠ ⊥) (h : m ≤ m')
    (v : HeightOneSpectrum (𝓞 K)) :
    modulusExponent m' v ≤ modulusExponent m v := by
  have hm' : m' ≠ ⊥ := ne_bot_of_le_ne_bot hm h
  rw [modulusExponent_eq_multiplicity hm', modulusExponent_eq_multiplicity hm]
  exact v.multiplicity_le_of_ideal_ge h hm
theorem rayUnitGroup_mono {m m' : Ideal (𝓞 K)} (hm : m ≠ ⊥) (h : m ≤ m')
    (v : HeightOneSpectrum (𝓞 K)) :
    rayUnitGroup m v ≤ rayUnitGroup m' v := by
  exact higherUnitGroup_anti v (modulusExponent_anti hm h v)
theorem units_map_mem_rayUnitGroup_of_sub_one_mem
    {m : Ideal (NumberField.RingOfIntegers K)} {a : NumberField.RingOfIntegers K} {c : Kˣ}
    (hc : (c : K) = a) (ha : a - 1 ∈ m)
    {v : HeightOneSpectrum (NumberField.RingOfIntegers K)} (hv : modulusExponent m v ≠ 0) :
    Units.map (algebraMap K (v.adicCompletion K)) c ∈ rayUnitGroup m v := by
  have hval := intValuation_le_of_mem_modulus ha v
  have hpow : a - 1 ∈ v.asIdeal ^ modulusExponent m v :=
    (v.intValuation_le_pow_iff_mem (a - 1) _).mp hval
  have hmem : a - 1 ∈ v.asIdeal := Ideal.pow_le_self hv hpow
  have hnot : a ∉ v.asIdeal := by
    intro ha'
    have h1 : (1 : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem ha' hmem
      simpa using this
    exact v.isPrime.one_notMem h1
  change Units.map (algebraMap K (v.adicCompletion K)) c ∈
    higherUnitGroup v (modulusExponent m v)
  rw [units_map_mem_higherUnitGroup_iff]
  constructor
  · rw [hc, v.valuation_of_algebraMap]
    exact v.intValuation_eq_one_iff.mpr hnot
  · have hsub : v.valuation K ((c : K) - 1) = v.intValuation (a - 1) := by
      rw [hc]
      have hcast : ((a - 1 : NumberField.RingOfIntegers K) : K) = (a : K) - 1 := by
        change algebraMap (NumberField.RingOfIntegers K) K (a - 1) =
          algebraMap (NumberField.RingOfIntegers K) K a - 1
        simp
      rw [← hcast]
      exact v.valuation_of_algebraMap (a - 1)
    rw [hsub]
    exact hval
theorem sub_mem_of_units_map_mem_rayUnitGroup
    {m : Ideal (NumberField.RingOfIntegers K)} (hm : m ≠ ⊥)
    {a b : NumberField.RingOfIntegers K} {c : Kˣ} (hc : (c : K) * b = a)
    (h : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K), modulusExponent m v ≠ 0 →
      Units.map (algebraMap K (v.adicCompletion K)) c ∈ rayUnitGroup m v) :
    a - b ∈ m := by
  apply mem_modulus_of_forall_intValuation_le hm
  intro v hv
  have hcval := (units_map_mem_higherUnitGroup_iff v (modulusExponent m v) c).mp (h v hv)
  have hbval : v.valuation K (b : K) ≤ 1 := v.valuation_le_one b
  have heq : ((a - b : NumberField.RingOfIntegers K) : K) =
      (b : K) * ((c : K) - 1) := by
    change algebraMap (NumberField.RingOfIntegers K) K (a - b) =
      (b : K) * ((c : K) - 1)
    rw [map_sub]
    change (a : K) - (b : K) = (b : K) * ((c : K) - 1)
    rw [← hc]
    ring
  calc
    v.intValuation (a - b) = v.valuation K ((a - b : NumberField.RingOfIntegers K) : K) :=
      (v.valuation_of_algebraMap (a - b)).symm
    _ = v.valuation K (b : K) * v.valuation K ((c : K) - 1) := by
      simpa only [Valuation.map_mul] using congrArg (v.valuation K) heq
    _ ≤
        1 * WithZero.exp (-(modulusExponent m v : ℤ)) :=
      mul_le_mul' hbval hcval.2
    _ = _ := one_mul _
end FinitePlace
namespace InfinitePlace
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
variable {K : Type u} [Field K] [NumberField K]
def raySupport (w₀ : NumberField.InfinitePlace K) : Set (NumberField.InfinitePlace K) :=
  {w | w ≠ w₀}
def positiveUnitGroup (w : NumberField.InfinitePlace K) : Subgroup w.Completionˣ where
  carrier := {x | ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw (x : w.Completion)}
  one_mem' := by simp
  mul_mem' hx hy hw := by
    rw [Units.val_mul, map_mul]
    exact mul_pos (hx hw) (hy hw)
  inv_mem' hx hw := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hx hw)
omit [NumberField K] in
@[simp]
theorem mem_positiveUnitGroup_iff
    (w : NumberField.InfinitePlace K) (x : w.Completionˣ) :
    x ∈ positiveUnitGroup w ↔
      ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw (x : w.Completion) := Iff.rfl
omit [NumberField K] in
theorem isOpen_positiveUnitGroup (w : NumberField.InfinitePlace K) :
    IsOpen (positiveUnitGroup w : Set w.Completionˣ) := by
  by_cases hw : w.IsReal
  · have heq : (positiveUnitGroup w : Set w.Completionˣ) =
        {x : w.Completionˣ | 0 < extensionEmbeddingOfIsReal hw (x : w.Completion)} := by
      ext x
      exact ⟨fun hx ↦ hx hw, fun hx _ ↦ hx⟩
    rw [heq]
    exact isOpen_lt continuous_const
      ((isometry_extensionEmbeddingOfIsReal hw).continuous.comp Units.continuous_val)
  · have heq : (positiveUnitGroup w : Set w.Completionˣ) = Set.univ := by
      ext x
      simp [positiveUnitGroup, hw]
    rw [heq]
    exact isOpen_univ
noncomputable def rayUnitGroup (P : Set (NumberField.InfinitePlace K))
    (w : NumberField.InfinitePlace K) : Subgroup w.Completionˣ := by
  classical
  exact if w ∈ P then positiveUnitGroup w else ⊤
omit [NumberField K] in
@[simp]
theorem rayUnitGroup_of_mem (P : Set (NumberField.InfinitePlace K))
    (w : NumberField.InfinitePlace K) (hw : w ∈ P) :
    rayUnitGroup P w = positiveUnitGroup w := by
  simp [rayUnitGroup, hw]
omit [NumberField K] in
@[simp]
theorem rayUnitGroup_univ (w : NumberField.InfinitePlace K) :
    rayUnitGroup Set.univ w = positiveUnitGroup w := by
  simp
omit [NumberField K] in
theorem isOpen_rayUnitGroup (P : Set (NumberField.InfinitePlace K))
    (w : NumberField.InfinitePlace K) :
    IsOpen (rayUnitGroup P w : Set w.Completionˣ) := by
  classical
  by_cases hw : w ∈ P
  · simpa [rayUnitGroup, hw] using isOpen_positiveUnitGroup w
  · simp [rayUnitGroup, hw]
omit [NumberField K] in
@[simp]
theorem mem_rayUnitGroup_iff (P : Set (NumberField.InfinitePlace K))
    (w : NumberField.InfinitePlace K) (x : w.Completionˣ) :
    x ∈ rayUnitGroup P w ↔ w ∉ P ∨
      ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw (x : w.Completion) := by
  classical
  by_cases hw : w ∈ P
  · simp [rayUnitGroup, hw, positiveUnitGroup]
  · simp [rayUnitGroup, hw]
variable [NumberField.IsTotallyReal K]
theorem extensionEmbeddingOfIsReal_units_map
    (w : NumberField.InfinitePlace K) (x : Kˣ) :
    extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal w)
      ((Units.map (algebraMap K w.Completion) x : w.Completionˣ) : w.Completion) =
        realEmbeddingAt K w (x : K) := by
  change extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal w)
    (algebraMap K w.Completion (x : K)) = realEmbeddingAt K w (x : K)
  rw [InfinitePlace.Completion.algebraMap_apply]
  exact extensionEmbeddingOfIsReal_coe _ _
theorem units_map_mem_rayUnitGroup_iff
    (P : Set (NumberField.InfinitePlace K)) (w : NumberField.InfinitePlace K) (x : Kˣ) :
    Units.map (algebraMap K w.Completion) x ∈ rayUnitGroup P w ↔
      w ∉ P ∨ 0 < realEmbeddingAt K w (x : K) := by
  rw [mem_rayUnitGroup_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · apply Or.inr
      simpa only [extensionEmbeddingOfIsReal_units_map] using
        (h (NumberField.IsTotallyReal.isReal w))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun hw ↦ by
        simpa only [extensionEmbeddingOfIsReal_units_map] using h)
end InfinitePlace
variable {K K' : Type*} [Field K] [Field K'] [NumberField K] [NumberField K']
namespace FinitePlace
theorem modulusExponent_map (σ : K ≃+* K') (m : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    modulusExponent (m.map (RingOfIntegers.mapRingEquiv σ)) (mapEquiv σ v) =
      modulusExponent m v := by
  let e := RingOfIntegers.mapRingEquiv σ
  by_cases hm : m = ⊥
  · subst m
    change Multiset.count ((mapEquiv σ) v).asIdeal
        (normalizedFactors ((⊥ : Ideal (𝓞 K)).map e)) =
      Multiset.count v.asIdeal (normalizedFactors (0 : Ideal (𝓞 K)))
    rw [Ideal.map_bot]
    change Multiset.count ((mapEquiv σ) v).asIdeal
        (normalizedFactors (0 : Ideal (𝓞 K'))) =
      Multiset.count v.asIdeal (normalizedFactors (0 : Ideal (𝓞 K)))
    simp only [normalizedFactors_zero, Multiset.count_zero]
  have hm' : m.map e ≠ ⊥ := by
    exact fun h ↦ hm ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h)
  rw [modulusExponent_eq_multiplicity hm', modulusExponent_eq_multiplicity hm,
    mapEquiv_asIdeal]
  exact multiplicity_mapEquiv σ v.asIdeal m
theorem completionEquiv_mem_rayUnitGroup (σ : K ≃+* K') {m : Ideal (𝓞 K)}
    {v : HeightOneSpectrum (𝓞 K)} {x : (v.adicCompletion K)ˣ} (hx : x ∈ rayUnitGroup m v) :
    Units.map (completionEquiv σ v (mapEquiv σ v) rfl :
        v.adicCompletion K →* (mapEquiv σ v).adicCompletion K') x ∈
      rayUnitGroup (m.map (RingOfIntegers.mapRingEquiv σ)) (mapEquiv σ v) := by
  change Units.map _ x ∈ higherUnitGroup (mapEquiv σ v)
    (modulusExponent (m.map (RingOfIntegers.mapRingEquiv σ)) (mapEquiv σ v))
  rw [modulusExponent_map]
  change x ∈ higherUnitGroup v (modulusExponent m v) at hx
  rw [mem_higherUnitGroup_iff_valued] at hx ⊢
  constructor
  · change Valued.v (completionEquiv σ v (mapEquiv σ v) rfl
        (x : v.adicCompletion K)) = 1
    rw [valued_completionEquiv]
    exact hx.1
  · have hsub :
        ((Units.map (completionEquiv σ v (mapEquiv σ v) rfl :
            v.adicCompletion K →* (mapEquiv σ v).adicCompletion K') x :
              ((mapEquiv σ v).adicCompletion K')ˣ) :
          (mapEquiv σ v).adicCompletion K') - 1 =
          completionEquiv σ v (mapEquiv σ v) rfl
            ((x : v.adicCompletion K) - 1) := by
        change completionEquiv σ v (mapEquiv σ v) rfl (x : v.adicCompletion K) - 1 = _
        simp
    rw [hsub, valued_completionEquiv]
    exact hx.2
end FinitePlace
end SIC
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField RestrictedProduct nonZeroDivisors
namespace SIC
universe u
namespace IdeleGroup
variable {K : Type u} [Field K] [NumberField K]
def raySubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K)) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) where
  carrier := {x | (∀ w, infiniteComponent K w x ∈ InfinitePlace.rayUnitGroup P w) ∧
    ∀ v, finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v}
  one_mem' := ⟨fun w ↦ by simp, fun v ↦ by simp⟩
  mul_mem' hx hy := ⟨fun w ↦ by rw [map_mul]; exact mul_mem (hx.1 w) (hy.1 w),
    fun v ↦ by rw [map_mul]; exact mul_mem (hx.2 v) (hy.2 v)⟩
  inv_mem' hx := ⟨fun w ↦ by rw [map_inv]; exact inv_mem (hx.1 w),
    fun v ↦ by rw [map_inv]; exact inv_mem (hx.2 v)⟩
theorem mem_raySubgroup_iff (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ raySubgroup P m ↔
      (∀ w, infiniteComponent K w x ∈ InfinitePlace.rayUnitGroup P w) ∧
      ∀ v, finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v :=
  Iff.rfl
theorem mem_raySubgroup_univ_iff (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ raySubgroup Set.univ m ↔
      (∀ w (hw : w.IsReal),
        0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
          (infiniteComponent K w x : w.Completion)) ∧
      ∀ v, finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v := by
  simp only [mem_raySubgroup_iff, InfinitePlace.rayUnitGroup_univ,
    InfinitePlace.mem_positiveUnitGroup_iff]
def congruentSubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K)) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) where
  carrier := {x | (∀ w, infiniteComponent K w x ∈ InfinitePlace.rayUnitGroup P w) ∧
    ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
      finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v}
  one_mem' := ⟨fun w ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' hx hy := ⟨fun w ↦ by rw [map_mul]; exact mul_mem (hx.1 w) (hy.1 w),
    fun v hv ↦ by rw [map_mul]; exact mul_mem (hx.2 v hv) (hy.2 v hv)⟩
  inv_mem' hx := ⟨fun w ↦ by rw [map_inv]; exact inv_mem (hx.1 w),
    fun v hv ↦ by rw [map_inv]; exact inv_mem (hx.2 v hv)⟩
theorem mem_congruentSubgroup_iff (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ congruentSubgroup P m ↔
      (∀ w, infiniteComponent K w x ∈ InfinitePlace.rayUnitGroup P w) ∧
      ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
        finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v :=
  Iff.rfl
theorem mem_congruentSubgroup_univ_iff (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ congruentSubgroup Set.univ m ↔
      (∀ w (hw : w.IsReal),
        0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
          (infiniteComponent K w x : w.Completion)) ∧
      ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
        finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v := by
  simp only [mem_congruentSubgroup_iff, InfinitePlace.rayUnitGroup_univ,
    InfinitePlace.mem_positiveUnitGroup_iff]
theorem finite_ray_iff_congruent_and_ideal (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    (∀ v, finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v) ↔
      (∀ v, FinitePlace.modulusExponent m v ≠ 0 →
        finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v) ∧
        toFractionalIdeal x = 1 := by
  rw [toFractionalIdeal_eq_one_iff]
  constructor
  · intro h
    exact ⟨fun v _ ↦ h v, fun v ↦
      (FinitePlace.mem_unitGroup_iff_valued v _).mp
        (FinitePlace.rayUnitGroup_le_unitGroup m v (h v))⟩
  · rintro ⟨h, hval⟩ v
    by_cases hv : FinitePlace.modulusExponent m v = 0
    · rw [FinitePlace.rayUnitGroup_eq_of_exponent_eq_zero hv]
      exact (FinitePlace.mem_unitGroup_iff_valued v _).mpr (hval v)
    · exact h v hv
theorem mul_inv_mem_finite_ray (m : Ideal (𝓞 K))
    {x y : NumberField.IdeleGroup (𝓞 K) K}
    (hx : ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
      finiteComponent K v x ∈ FinitePlace.rayUnitGroup m v)
    (hy : ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
      finiteComponent K v y ∈ FinitePlace.rayUnitGroup m v)
    (h : toFractionalIdeal x = toFractionalIdeal y) :
    ∀ v, finiteComponent K v (x * y⁻¹) ∈ FinitePlace.rayUnitGroup m v := by
  apply (finite_ray_iff_congruent_and_ideal m _).mpr
  constructor
  · intro v hv
    rw [map_mul, map_inv]
    exact mul_mem (hx v hv) (inv_mem (hy v hv))
  · simp [map_mul, map_inv, h]
theorem count_toFractionalIdeal_eq_zero_of_finite_ray (m : Ideal (𝓞 K))
    {y : NumberField.IdeleGroup (𝓞 K) K}
    (hfin : ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
      finiteComponent K v y ∈ FinitePlace.rayUnitGroup m v)
    (v : HeightOneSpectrum (𝓞 K)) (hv : FinitePlace.modulusExponent m v ≠ 0) :
    FractionalIdeal.count K v
      ((toFractionalIdeal y : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hunit := FinitePlace.rayUnitGroup_le_unitGroup m v (hfin v hv)
  have hval := (FinitePlace.mem_unitGroup_iff_valued v _).mp hunit
  rw [count_toFractionalIdeal, hval, WithZero.log_one, neg_zero]
theorem ofFractionalIdeal_finite_ray (m : Ideal (𝓞 K))
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m)) :
    ∀ v, FinitePlace.modulusExponent m v ≠ 0 →
      finiteComponent K v (ofFractionalIdeal J) ∈ FinitePlace.rayUnitGroup m v := by
  intro v hv
  have hcount := (FractionalIdeal.mem_primeTo_iff.mp hJ) v
    (FinitePlace.mem_modulusSupport.mpr hv)
  rw [finiteComponent_ofFractionalIdeal, hcount, zpow_zero]
  exact one_mem _
theorem raySubgroup_mono (P : Set (InfinitePlace K)) {m m' : Ideal (𝓞 K)}
    (hm : m ≠ ⊥) (h : m ≤ m') :
    raySubgroup P m ≤ raySubgroup P m' := by
  intro x hx
  refine ⟨hx.1, fun v ↦ ?_⟩
  exact FinitePlace.rayUnitGroup_mono hm h v (hx.2 v)
theorem congruentSubgroup_mono (P : Set (InfinitePlace K)) {m m' : Ideal (𝓞 K)}
    (hm : m ≠ ⊥) (h : m ≤ m') :
    congruentSubgroup P m ≤ congruentSubgroup P m' := by
  intro x hx
  refine ⟨hx.1, fun v hv ↦ ?_⟩
  have hexp := FinitePlace.modulusExponent_anti hm h v
  have hvm : FinitePlace.modulusExponent m v ≠ 0 := by
    exact Nat.ne_zero_of_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero hv) hexp)
  exact FinitePlace.rayUnitGroup_mono hm h v (hx.2 v hvm)
theorem raySubgroup_le_congruentSubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K)) :
    raySubgroup P m ≤ congruentSubgroup P m :=
  fun _ hx ↦ ⟨hx.1, fun v _ ↦ hx.2 v⟩
omit [NumberField K] in
private theorem isOpen_mul_ray (P : Set (InfinitePlace K))
    (w : InfinitePlace K) (y : w.Completionˣ) :
    IsOpen {u : w.Completionˣ | u * y ∈ InfinitePlace.rayUnitGroup P w} :=
  (InfinitePlace.isOpen_rayUnitGroup P w).preimage (continuous_id.mul_const y)
theorem exists_unitEmbedding_mul_mem_congruentSubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    ∃ a : Kˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a * x ∈ congruentSubgroup P m := by
  classical
  let S := FinitePlace.modulusSupport m
  let UI (w : InfinitePlace K) : Set w.Completionˣ :=
    {u | u * infiniteComponent K w x ∈ InfinitePlace.rayUnitGroup P w}
  let UF (v : S) : Set (v.1.adicCompletion K)ˣ :=
    {u | u * finiteComponent K v.1 x ∈ FinitePlace.rayUnitGroup m v.1}
  have hUI (w : InfinitePlace K) : IsOpen (UI w) :=
    isOpen_mul_ray P w (infiniteComponent K w x)
  have hUF (v : S) : IsOpen (UF v) :=
    (FinitePlace.isOpen_rayUnitGroup m v.1).preimage
      (continuous_id.mul_const (finiteComponent K v.1 x))
  have hneUI (w : InfinitePlace K) : (UI w).Nonempty :=
    ⟨(infiniteComponent K w x)⁻¹, by simp [UI]⟩
  have hneUF (v : S) : (UF v).Nonempty :=
    ⟨(finiteComponent K v.1 x)⁻¹, by simp [UF]⟩
  obtain ⟨a, ha⟩ := exists_units_map_mem_of_isOpen S hUI hUF hneUI hneUF
  refine ⟨a, (mem_congruentSubgroup_iff P m _).mpr ⟨?_, ?_⟩⟩
  · intro w
    have haw := ha.1 w
    rw [map_mul, infiniteComponent_unitEmbedding]
    exact haw
  · intro v hv
    have hav := ha.2 ⟨v, FinitePlace.mem_modulusSupport.mpr hv⟩
    rw [map_mul, finiteComponent_unitEmbedding]
    exact hav
theorem exists_mem_congruentSubgroup_mk_eq (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    ∃ y ∈ congruentSubgroup P m, (y : NumberField.IdeleClassGroup (𝓞 K) K) = x := by
  refine QuotientGroup.induction_on x ?_
  intro y
  obtain ⟨a, ha⟩ := exists_unitEmbedding_mul_mem_congruentSubgroup P m y
  exact ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a * y, ha,
    IdeleClassGroup.mk_unitEmbedding_mul a y⟩
theorem ofFractionalIdeal_mem_congruentSubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m)) :
    ofFractionalIdeal J ∈ congruentSubgroup P m := by
  refine (mem_congruentSubgroup_iff P m _).mpr ⟨?_, ?_⟩
  · intro w
    rw [infiniteComponent_ofFractionalIdeal]
    exact one_mem _
  · exact ofFractionalIdeal_finite_ray m hJ
theorem toFractionalIdeal_mem_primeTo (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    {y : NumberField.IdeleGroup (𝓞 K) K} (hy : y ∈ congruentSubgroup P m) :
    toFractionalIdeal y ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m) := by
  apply FractionalIdeal.mem_primeTo_iff.mpr
  intro v hv
  exact count_toFractionalIdeal_eq_zero_of_finite_ray m
    ((mem_congruentSubgroup_iff P m y).mp hy).2 v (FinitePlace.mem_modulusSupport.mp hv)
theorem congruentSubgroup_inf_ker_toFractionalIdeal (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K)) :
    congruentSubgroup P m ⊓ (toFractionalIdeal (K := K)).ker = raySubgroup P m := by
  ext x
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, mem_congruentSubgroup_iff,
    mem_raySubgroup_iff]
  constructor
  · rintro ⟨⟨hpos, hcong⟩, hideal⟩
    exact ⟨hpos, (finite_ray_iff_congruent_and_ideal m x).mpr ⟨hcong, hideal⟩⟩
  · rintro ⟨hpos, hfin⟩
    obtain ⟨hcong, hideal⟩ := (finite_ray_iff_congruent_and_ideal m x).mp hfin
    exact ⟨⟨hpos, hcong⟩, hideal⟩
theorem mul_inv_mem_raySubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    {x y : NumberField.IdeleGroup (𝓞 K) K} (hx : x ∈ congruentSubgroup P m)
    (hy : y ∈ congruentSubgroup P m) (h : toFractionalIdeal x = toFractionalIdeal y) :
    x * y⁻¹ ∈ raySubgroup P m := by
  refine (mem_raySubgroup_iff P m _).mpr ⟨?_, mul_inv_mem_finite_ray m hx.2 hy.2 h⟩
  intro w
  rw [map_mul, map_inv]
  exact mul_mem (hx.1 w) (inv_mem (hy.1 w))
end IdeleGroup
namespace IdeleClassGroup
variable {K : Type u} [Field K] [NumberField K]
def raySubgroup (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K)) :
    Subgroup (NumberField.IdeleClassGroup (𝓞 K) K) :=
  (IdeleGroup.raySubgroup P m).map
    (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K))
@[simp]
theorem mem_raySubgroup_iff (P : Set (InfinitePlace K)) (m : Ideal (𝓞 K))
    (c : NumberField.IdeleClassGroup (𝓞 K) K) :
    c ∈ raySubgroup P m ↔ ∃ x ∈ IdeleGroup.raySubgroup P m,
      (x : NumberField.IdeleClassGroup (𝓞 K) K) = c := by
  rfl
end IdeleClassGroup
variable {K K' : Type*} [Field K] [Field K'] [NumberField K] [NumberField K']
namespace IdeleGroup
theorem congr_mem_congruentSubgroup (σ : K ≃+* K') (P : Set (InfinitePlace K))
    {m : Ideal (𝓞 K)} {y : NumberField.IdeleGroup (𝓞 K) K}
    (hy : y ∈ congruentSubgroup P m) :
    congr σ y ∈ congruentSubgroup (InfinitePlace.mapEquiv σ '' P)
      (m.map (RingOfIntegers.mapRingEquiv σ)) := by
  obtain ⟨hpos, hfin⟩ := (mem_congruentSubgroup_iff P m y).mp hy
  apply (mem_congruentSubgroup_iff _ _ _).mpr
  constructor
  · intro w'
    let w := (InfinitePlace.mapEquiv σ).symm w'
    have hmap : InfinitePlace.mapEquiv σ w = w' := Equiv.apply_symm_apply _ _
    rw [InfinitePlace.mem_rayUnitGroup_iff]
    by_cases hwP' : w' ∈ InfinitePlace.mapEquiv σ '' P
    · right
      obtain ⟨v, hv, hvw⟩ := hwP'
      have hveq : v = w := (InfinitePlace.mapEquiv σ).injective (hvw.trans hmap.symm)
      have hwP : w ∈ P := hveq ▸ hv
      have hsource := (InfinitePlace.mem_rayUnitGroup_iff P w _).mp (hpos w)
      have hpositive := hsource.resolve_left (by simp [hwP])
      intro hw'
      have hw : w.IsReal := by
        change (w'.comap σ.toRingHom).IsReal
        exact (NumberField.InfinitePlace.isReal_comap_iff σ).mpr hw'
      rw [infiniteComponent_congr σ w w' hmap y]
      change 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw'
        (InfinitePlace.completionEquiv σ w w' hmap
          (infiniteComponent K w y : w.Completion))
      rw [InfinitePlace.extensionEmbeddingOfIsReal_completionEquiv σ w w' hmap hw hw']
      exact hpositive hw
    · exact Or.inl hwP'
  · intro v' hv'
    obtain ⟨v, rfl⟩ := (FinitePlace.mapEquiv σ).surjective v'
    have hv : FinitePlace.modulusExponent m v ≠ 0 := by
      rw [← FinitePlace.modulusExponent_map σ m v]
      exact hv'
    rw [finiteComponent_congr σ v (FinitePlace.mapEquiv σ v) rfl y]
    exact FinitePlace.completionEquiv_mem_rayUnitGroup σ (hfin v hv)
end IdeleGroup
end SIC
end
end
