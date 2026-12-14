import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book082GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book083LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book084Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book085LocalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.Cohomology.IdeleClassHerbrandSupportedFinal
section
open scoped Classical NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open RelativeIdeleGroup.Cohomology

namespace GlobalClassFieldTheory
namespace Cohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem
    chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ ideleClassHerbrandSupport (K := K) (L := L)) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
    (K := K) (L := L) v
  apply isUnramifiedAt_of_notMem_ideleClassHerbrandSupport
    (K := K) (L := L) v hv
  exact
    finitePlaceBelow_finitePlaceExtensionCentre
      (K := K) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)

omit [NumberField L] in

theorem
    relativeOutsideSPlaceFactors_unramifiedHerbrand_subsingleton
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ S →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) w) :
    letI :=
      relativeOutsideSPlaceFactorsAction
        (K := K) (L := L) S
    Subsingleton
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S)) ∧
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) σ) := by
  let componentAction :
      ∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
        MulDistribMulAction (L ≃ₐ[K] L)
          (relativeLocalTensorDecompositionIntegralUnitSubgroup
            (K := K) (L := L) w.1) :=
    fun w =>
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w.1
  let outsideAction :=
    relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
  let e0 :
      HerbrandH0 (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) ≃*
        ∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
          HerbrandH0 (L ≃ₐ[K] L)
            (relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w.1) :=
    herbrandH0PiEquiv
      (G := L ≃ₐ[K] L)
      (fun w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
        relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w.1)
  let em :
      HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) σ ≃*
        ∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
          HerbrandHMinusOne (L ≃ₐ[K] L)
            (relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w.1) σ :=
    herbrandHMinusOnePiEquiv
      (G := L ≃ₐ[K] L)
      (fun w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
        relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w.1) σ
  constructor
  · constructor
    intro x y
    apply e0.injective
    funext w
    let :
        Subsingleton
          (HerbrandH0 (L ≃ₐ[K] L)
            (relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w.1)) :=
      relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandH0_subsingleton
        (K := K) (L := L) w.1 σ hgen (hUnram w.1 w.2)
    exact Subsingleton.elim _ _
  · constructor
    intro x y
    apply em.injective
    funext w
    let :
        Subsingleton
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w.1) σ) :=
      relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandHMinusOne_subsingleton
        (K := K) (L := L) w.1 σ hgen (hUnram w.1 w.2)
    exact Subsingleton.elim _ _

omit [NumberField L] in

theorem
    relativeOutsideSPlaceFactors_unramifiedHerbrandQuotient_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ S →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) w) :
    letI :=
      relativeOutsideSPlaceFactorsAction
        (K := K) (L := L) S
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (RelativeOutsideSPlaceFactors
            (K := K) (L := L) S)
          _ _ _ _ σ h.1 h.2 = 1 := by
  let outsideAction :=
    relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
  have hsub :=
    relativeOutsideSPlaceFactors_unramifiedHerbrand_subsingleton
      (K := K) (L := L) S σ hgen hUnram
  let h0Subsingleton := hsub.1
  let hmSubsingleton := hsub.2
  let h :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (RelativeOutsideSPlaceFactors
          (K := K) (L := L) S) σ :=
    ⟨Finite.of_subsingleton, Finite.of_subsingleton⟩
  refine ⟨h, ?_⟩
  let h0Finite := h.1
  let hmFinite := h.2
  let : Inhabited
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeOutsideSPlaceFactors
          (K := K) (L := L) S)) :=
    ⟨1⟩
  let : Inhabited
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeOutsideSPlaceFactors
          (K := K) (L := L) S) σ) :=
    ⟨1⟩
  let : Unique
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeOutsideSPlaceFactors
          (K := K) (L := L) S)) :=
    Unique.mk' _
  let : Unique
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeOutsideSPlaceFactors
          (K := K) (L := L) S) σ) :=
    Unique.mk' _
  rw [herbrandQuotient_eq_card_ratio,
    Nat.card_unique,
    Nat.card_unique]
  norm_num

theorem
    relativeIdeleSupported_herbrandQuotient_eq_localDegreeProduct
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ S →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) w) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S)
          _ _ _ _ σ h.1 h.2 =
        ∏ i,
          (relativeUnrestrictedSPlaceLocalDegree
            (K := K) (L := L) S i : ℚ) := by
  let supportedAction :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  let unrestrictedAction :=
    relativeUnrestrictedSPlaceFactorsAction
      (K := K) (L := L) S
  let outsideAction :=
    relativeOutsideSPlaceFactorsAction
      (K := K) (L := L) S
  let hU :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S) σ :=
    ⟨relativeUnrestrictedSPlaceFactorsHerbrandH0Finite
        S σ hgen,
      relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneFinite
        S σ hgen⟩
  obtain ⟨hO, hOq⟩ :=
    relativeOutsideSPlaceFactors_unramifiedHerbrandQuotient_eq_one
      (K := K) (L := L) S σ hgen hUnram
  let hU0 := hU.1
  let hUm := hU.2
  let hO0 := hO.1
  let hOm := hO.2
  let hProd0 :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
              (K := K) (L := L) S ×
            RelativeOutsideSPlaceFactors
              (K := K) (L := L) S)) :=
    herbrandH0ProdFinite _ _
  let hProdm :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
              (K := K) (L := L) S ×
            RelativeOutsideSPlaceFactors
              (K := K) (L := L) S) σ) :=
    herbrandHMinusOneProdFinite _ _ σ
  let e0 :
      HerbrandH0 (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) ≃*
        HerbrandH0 (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
              (K := K) (L := L) S ×
            RelativeOutsideSPlaceFactors
              (K := K) (L := L) S) :=
    relativeIdeleSupportedHerbrandH0EquivUnrestrictedProdOutside
      (K := K) (L := L) S
  let em :
      HerbrandHMinusOne (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ ≃*
        HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
              (K := K) (L := L) S ×
            RelativeOutsideSPlaceFactors
              (K := K) (L := L) S) σ :=
    relativeIdeleSupportedHerbrandHMinusOneEquivUnrestrictedProdOutside
      (K := K) (L := L) S σ
  let hSupported :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) σ :=
    ⟨Finite.of_equiv _ e0.symm.toEquiv,
      Finite.of_equiv _ em.symm.toEquiv⟩
  refine ⟨hSupported, ?_⟩
  let hS0 := hSupported.1
  let hSm := hSupported.2
  calc
    @herbrandQuotient
          (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S)
          _ _ _ _ σ hSupported.1 hSupported.2 =
        herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A :=
            RelativeUnrestrictedSPlaceFactors
                (K := K) (L := L) S ×
              RelativeOutsideSPlaceFactors
                (K := K) (L := L) S) σ :=
      herbrandQuotient_eq_of_equivariantMulEquiv
        (relativeIdeleSupportedEquivUnrestrictedProdOutside
          (K := K) (L := L) S)
        (relativeIdeleSupportedEquivUnrestrictedProdOutside_smul
          (K := K) (L := L) S) σ
    _ =
        herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := RelativeUnrestrictedSPlaceFactors
              (K := K) (L := L) S) σ *
          herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := RelativeOutsideSPlaceFactors
              (K := K) (L := L) S) σ :=
      herbrandQuotient_prod _ _ σ
    _ =
        (∏ i,
          (relativeUnrestrictedSPlaceLocalDegree
            (K := K) (L := L) S i : ℚ)) * 1 := by
      rw [
        relativeUnrestrictedSPlaceFactors_herbrandQuotient
          (K := K) (L := L) S σ hgen,
        hOq]
    _ =
        ∏ i,
          (relativeUnrestrictedSPlaceLocalDegree
            (K := K) (L := L) S i : ℚ) := mul_one _

noncomputable def sUnitToRelativeIdeleSupported
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S) →*
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S :=
  ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S)).subtype.comp
    (sUnitToRelativePrincipalSupportedIntersection
      (K := K) (L := L) S)

noncomputable def relativeIdeleSupportedToClass
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S →*
      RelativeIdeleGroup.ClassGroup K L :=
  (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)).comp
    (relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S).subtype

omit [IsGalois K L] in

theorem sUnitToRelativeIdeleSupported_equivariant
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      sUnitMulDistribMulAction K L
        (finitePlacesAbove (K := K) (L := L) S)
        (finitePlacesAbove_isGaloisStable
          (K := K) (L := L) S)
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    ∀ (σ : L ≃ₐ[K] L)
      (x :
        SUnitGroup (K := L)
          (finitePlacesAbove (K := K) (L := L) S)),
      sUnitToRelativeIdeleSupported
          (K := K) (L := L) S (σ • x) =
        σ •
          sUnitToRelativeIdeleSupported
            (K := K) (L := L) S x := by
  let sUnitAction :=
    sUnitMulDistribMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  let supportedAction :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  intro σ x
  apply Subtype.ext
  change
    RelativeIdeleGroup.principalIdele K L
        (((σ • x :
          SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) :
          Lˣ)) =
      σ • RelativeIdeleGroup.principalIdele K L (x : Lˣ)
  rw [sUnit_smul_coe]
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ (x : Lˣ)).symm

omit [NumberField L] [IsGalois K L] in

theorem relativeIdeleSupportedToClass_equivariant
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    letI := ideleClassMulDistribMulAction K L
    ∀ (σ : L ≃ₐ[K] L)
      (z :
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S),
      relativeIdeleSupportedToClass
          (K := K) (L := L) S (σ • z) =
        σ •
          relativeIdeleSupportedToClass
            (K := K) (L := L) S z := by
  let supportedAction :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  let classAction := ideleClassMulDistribMulAction K L
  intro σ z
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        ((σ • z :
          relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) :
          RelativeIdeleGroup K L) =
      σ •
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (z : RelativeIdeleGroup K L)
  rw [
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction_coe]
  exact ideleClassQuotientMap_equivariant K L σ z

omit [IsGalois K L] in

theorem sUnitToRelativeIdeleSupported_injective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitToRelativeIdeleSupported
        (K := K) (L := L) S) := by
  intro x y hxy
  apply
    (sUnitEquivRelativePrincipalSupportedIntersection
      (K := K) (L := L) S).injective
  apply
    ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S)).subtype_injective
  exact hxy

omit [NumberField L] [IsGalois K L] in

theorem relativeIdeleSupportedToClass_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hSP :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S ⊔
          RelativeIdeleGroup.principalSubgroup K L =
        ⊤) :
    Function.Surjective
      (relativeIdeleSupportedToClass
        (K := K) (L := L) S) := by
  intro q
  refine q.inductionOn' ?_
  intro g
  have hg :
      g ∈
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S ⊔
            RelativeIdeleGroup.principalSubgroup K L := by
    rw [hSP]
    exact Subgroup.mem_top g
  rw [Subgroup.mem_sup] at hg
  obtain ⟨s, hs, p, hp, hsp⟩ := hg
  refine ⟨⟨s, hs⟩, ?_⟩
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) s =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) g
  rw [← hsp, map_mul]
  have hpone :
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) p =
        1 :=
    (QuotientGroup.eq_one_iff
      (N := RelativeIdeleGroup.principalSubgroup K L)
      (x := p)).2 hp
  rw [hpone]
  exact
    (mul_one
      (QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) s)).symm

omit [IsGalois K L] in

theorem sUnit_supportedIdele_ideleClass_exact
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ z :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S,
      relativeIdeleSupportedToClass
          (K := K) (L := L) S z = 1 ↔
        ∃ x :
          SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S),
          sUnitToRelativeIdeleSupported
              (K := K) (L := L) S x =
            z := by
  intro z
  constructor
  · intro hz
    have hzPrincipal :
        (z : RelativeIdeleGroup K L) ∈
          RelativeIdeleGroup.principalSubgroup K L := by
      exact
        (QuotientGroup.eq_one_iff
          (N := RelativeIdeleGroup.principalSubgroup K L)
          (x := (z : RelativeIdeleGroup K L))).1 hz
    let y :
        (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) :=
      ⟨z, hzPrincipal⟩
    obtain ⟨x, hx⟩ :=
      (sUnitEquivRelativePrincipalSupportedIntersection
        (K := K) (L := L) S).surjective y
    refine ⟨x, ?_⟩
    apply Subtype.ext
    have hcoerce :=
      congrArg
        (fun a :
          (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
            (relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S) =>
          (a :
            relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S))
        hx
    exact congrArg Subtype.val hcoerce
  · rintro ⟨x, rfl⟩
    change
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (RelativeIdeleGroup.principalIdele K L (x : Lˣ)) =
        1
    exact
      (QuotientGroup.eq_one_iff
        (N := RelativeIdeleGroup.principalSubgroup K L)
        (x :=
          RelativeIdeleGroup.principalIdele K L (x : Lˣ))).2
        ⟨(x : Lˣ), rfl⟩

def AboveSUnitHerbrandQuotientDefined
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) : Prop :=
  letI :=
    sUnitMulDistribMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  HerbrandQuotientDefined
    (L ≃ₐ[K] L)
    (SUnitGroup (K := L)
      (finitePlacesAbove (K := K) (L := L) S)) σ

def RelativeIdeleSupportedHerbrandQuotientDefined
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) : Prop :=
  letI :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  HerbrandQuotientDefined
    (L ≃ₐ[K] L)
    (relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S) σ

noncomputable abbrev aboveSLogPlaceMulAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulAction (L ≃ₐ[K] L)
      (SUnitGroup.LogPlace
        (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :=
  permutationMulAction
    (logPlacePermutationHom K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S))

noncomputable def logPlaceBelowRelativeUnrestrictedIndex
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup.LogPlace
        (K := L)
        (finitePlacesAbove (K := K) (L := L) S) →
      RelativeUnrestrictedSPlaceIndex (K := K) S
  | Sum.inl W =>
      Sum.inl (W.comap (algebraMap K L))
  | Sum.inr W =>
      Sum.inr
        ⟨finitePlaceBelow (K := K) W.1,
          (mem_finitePlacesAbove_iff
            (K := K) (L := L) S W.1).1 W.2⟩

omit [FiniteDimensional K L] [IsGalois K L] in

theorem logPlaceBelowRelativeUnrestrictedIndex_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (q :
      SUnitGroup.LogPlace
        (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :
    letI :=
      aboveSLogPlaceMulAction
        (K := K) (L := L) S
    logPlaceBelowRelativeUnrestrictedIndex
        (K := K) (L := L) S (σ • q) =
      logPlaceBelowRelativeUnrestrictedIndex
        (K := K) (L := L) S q := by
  let logAction :=
    aboveSLogPlaceMulAction
      (K := K) (L := L) S
  cases q with
  | inl W =>
      change
        logPlaceBelowRelativeUnrestrictedIndex
            (K := K) (L := L) S
            (logPlacePermutationHom K L
              (finitePlacesAbove (K := K) (L := L) S)
              (finitePlacesAbove_isGaloisStable
                (K := K) (L := L) S) σ (Sum.inl W)) =
          logPlaceBelowRelativeUnrestrictedIndex
            (K := K) (L := L) S (Sum.inl W)
      rw [logPlacePermutationHom_apply]
      change
        Sum.inl ((σ • W).comap (algebraMap K L)) =
          Sum.inl (W.comap (algebraMap K L))
      congr 1
      rw [NumberField.InfinitePlace.comap_smul]
      congr 1
      ext x
      exact σ.symm.commutes x
  | inr W =>
      change
        logPlaceBelowRelativeUnrestrictedIndex
            (K := K) (L := L) S
            (logPlacePermutationHom K L
              (finitePlacesAbove (K := K) (L := L) S)
              (finitePlacesAbove_isGaloisStable
                (K := K) (L := L) S) σ (Sum.inr W)) =
          logPlaceBelowRelativeUnrestrictedIndex
            (K := K) (L := L) S (Sum.inr W)
      rw [logPlacePermutationHom_apply]
      change
        Sum.inr
            (⟨finitePlaceBelow (K := K)
                (finitePlaceEquiv K L σ W.1), _⟩ :
              {v : HeightOneSpectrum (𝓞 K) // v ∈ S}) =
          Sum.inr
            (⟨finitePlaceBelow (K := K) W.1, _⟩ :
              {v : HeightOneSpectrum (𝓞 K) // v ∈ S})
      congr 1
      apply Subtype.ext
      exact
        finitePlaceBelow_finitePlaceEquiv
          (K := K) (L := L) σ W.1

noncomputable def logPlaceOrbitBelowRelativeUnrestrictedIndex
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      aboveSLogPlaceMulAction
        (K := K) (L := L) S
    MulAction.orbitRel.Quotient
        (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace
          (K := L)
          (finitePlacesAbove (K := K) (L := L) S)) →
      RelativeUnrestrictedSPlaceIndex (K := K) S := by
  letI logAction :=
    aboveSLogPlaceMulAction
      (K := K) (L := L) S
  exact
    Quotient.lift
      (logPlaceBelowRelativeUnrestrictedIndex
        (K := K) (L := L) S)
      (by
        intro a b hab
        rcases hab with ⟨σ, hσ⟩
        rw [← hσ]
        exact
          logPlaceBelowRelativeUnrestrictedIndex_smul
            (K := K) (L := L) S σ b)

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem logPlaceOrbitBelowRelativeUnrestrictedIndex_mk
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (q :
      SUnitGroup.LogPlace
        (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :
    letI :=
      aboveSLogPlaceMulAction
        (K := K) (L := L) S
    logPlaceOrbitBelowRelativeUnrestrictedIndex
        (K := K) (L := L) S (Quotient.mk'' q) =
      logPlaceBelowRelativeUnrestrictedIndex
        (K := K) (L := L) S q :=
  rfl

noncomputable def
    logPlaceOrbitEquivRelativeUnrestrictedSPlaceIndex
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      aboveSLogPlaceMulAction
        (K := K) (L := L) S
    MulAction.orbitRel.Quotient
        (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace
          (K := L)
          (finitePlacesAbove (K := K) (L := L) S)) ≃
      RelativeUnrestrictedSPlaceIndex (K := K) S := by
  letI stableFiniteAction :=
    stableFinitePlaceMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  letI logAction :=
    aboveSLogPlaceMulAction
      (K := K) (L := L) S
  let f :=
    logPlaceOrbitBelowRelativeUnrestrictedIndex
      (K := K) (L := L) S
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn' with
    | _ a =>
      induction y using Quotient.inductionOn' with
      | _ b =>
        apply Quotient.sound
        change ∃ g : L ≃ₐ[K] L, logPlacePermutationHom K L
          (finitePlacesAbove (K := K) (L := L) S)
          (finitePlacesAbove_isGaloisStable (K := K) (L := L) S) g b = a
        cases a with
        | inl W₁ =>
            cases b with
            | inl W₂ =>
                have hbelow :
                    W₁.comap (algebraMap K L) =
                      W₂.comap (algebraMap K L) := by
                  exact Sum.inl.inj hxy
                obtain ⟨σ, hσ⟩ :=
                  NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
                    hbelow
                refine ⟨σ⁻¹, ?_⟩
                change
                  logPlacePermutationHom K L
                      (finitePlacesAbove (K := K) (L := L) S)
                      (finitePlacesAbove_isGaloisStable
                        (K := K) (L := L) S) σ⁻¹
                      (Sum.inl W₂) =
                    Sum.inl W₁
                rw [logPlacePermutationHom_apply]
                change Sum.inl (σ⁻¹ • W₂) = Sum.inl W₁
                rw [← hσ, inv_smul_smul]
            | inr W₂ =>
                change
                  Sum.inl (W₁.comap (algebraMap K L)) =
                    Sum.inr
                      (⟨finitePlaceBelow (K := K) W₂.1, _⟩ :
                        {v : HeightOneSpectrum (𝓞 K) // v ∈ S})
                  at hxy
                exact (Sum.inl_ne_inr hxy).elim
        | inr W₁ =>
            cases b with
            | inl W₂ =>
                change
                  Sum.inr
                      (⟨finitePlaceBelow (K := K) W₁.1, _⟩ :
                        {v : HeightOneSpectrum (𝓞 K) // v ∈ S}) =
                    Sum.inl (W₂.comap (algebraMap K L))
                  at hxy
                exact (Sum.inr_ne_inl hxy).elim
            | inr W₂ =>
                have hbelow :
                    finitePlaceBelow (K := K) W₁.1 =
                      finitePlaceBelow (K := K) W₂.1 := by
                  exact congrArg Subtype.val (Sum.inr.inj hxy)
                let v :=
                  finitePlaceBelow (K := K) W₁.1
                let : Finite (L ≃ₐ[K] L) :=
                  IsGaloisGroup.finite (L ≃ₐ[K] L) K L
                let :
                    IsGaloisGroup
                      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
                  IsGaloisGroup.of_isFractionRing
                    (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
                let : W₁.1.asIdeal.LiesOver v.asIdeal :=
                  ⟨by
                    simp only [v, finitePlaceBelow_asIdeal]⟩
                let : W₂.1.asIdeal.LiesOver v.asIdeal :=
                  ⟨by
                    have h :=
                      congrArg HeightOneSpectrum.asIdeal hbelow
                    simpa only [v, finitePlaceBelow_asIdeal]
                      using h⟩
                obtain ⟨σ, hσ⟩ :=
                  HilbertRamification.Dedekind.exists_smul_eq_of_isGaloisGroup
                    v.asIdeal W₁.1.asIdeal W₂.1.asIdeal
                    (L ≃ₐ[K] L)
                have hplace :
                    finitePlaceEquiv K L σ W₁.1 = W₂.1 := by
                  apply HeightOneSpectrum.ext
                  rw [finitePlaceEquiv_asIdeal]
                  exact hσ
                have hsubtype : σ • W₁ = W₂ := by
                  apply Subtype.ext
                  exact hplace
                refine ⟨σ⁻¹, ?_⟩
                change
                  logPlacePermutationHom K L
                      (finitePlacesAbove (K := K) (L := L) S)
                      (finitePlacesAbove_isGaloisStable
                        (K := K) (L := L) S) σ⁻¹
                      (Sum.inr W₂) =
                    Sum.inr W₁
                rw [logPlacePermutationHom_apply]
                change Sum.inr (σ⁻¹ • W₂) = Sum.inr W₁
                rw [← hsubtype, inv_smul_smul]
  · intro i
    cases i with
    | inl v =>
        refine
          ⟨Quotient.mk''
              (Sum.inl
                (chosenInfinitePlaceAbove (L := L) v)), ?_⟩
        exact
          congrArg Sum.inl
            (chosenInfinitePlaceAbove_comap
              (L := L) v)
    | inr v =>
        let w :=
          chosenFinitePlaceExtension (L := L) v.1
        let W :=
          finitePlaceExtensionCentre
            (K := K) (L := L) v.1 w
        have hWbelow :
            finitePlaceBelow (K := K) W = v.1 :=
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := L) v.1 w
        have hWmem :
            W ∈ finitePlacesAbove
              (K := K) (L := L) S :=
          (mem_finitePlacesAbove_iff
            (K := K) (L := L) S W).2
            (hWbelow ▸ v.2)
        refine
          ⟨Quotient.mk''
              (Sum.inr
                (⟨W, hWmem⟩ :
                  finitePlacesAbove
                    (K := K) (L := L) S)), ?_⟩
        apply congrArg Sum.inr
        apply Subtype.ext
        exact hWbelow

theorem
    relativeUnrestrictedSPlaceLocalDegree_logPlaceBelow
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (q :
      SUnitGroup.LogPlace
        (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :
    relativeUnrestrictedSPlaceLocalDegree
        (K := K) (L := L) S
        (logPlaceBelowRelativeUnrestrictedIndex
          (K := K) (L := L) S q) =
      logPlaceLocalDegree K L
        (finitePlacesAbove (K := K) (L := L) S) q := by
  cases q with
  | inl W =>
      let W₀ :=
        chosenInfinitePlaceAbove
          (L := L) (W.comap (algebraMap K L))
      change
        Nat.card (absoluteValueDecompositionGroup K W₀.1) =
          if NumberField.InfinitePlace.IsUnramified K W
          then 1 else 2
      rw [
        absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer W₀,
        NumberField.InfinitePlace.card_stabilizer]
      have hcomap :
          W₀.comap (algebraMap K L) =
            W.comap (algebraMap K L) :=
        chosenInfinitePlaceAbove_comap
          (L := L) (W.comap (algebraMap K L))
      obtain ⟨τ, hτ⟩ :=
        NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
          hcomap
      rw [← hτ,
        NumberField.InfinitePlace.isUnramified_smul_iff]
  | inr W =>
      let v :=
        finitePlaceBelow (K := K) W.1
      let w :=
        chosenFinitePlaceExtension (L := L) v
      let W₀ :=
        finitePlaceExtensionCentre
          (K := K) (L := L) v w
      let finiteAction := finitePlaceMulAction K L
      let : Finite (L ≃ₐ[K] L) :=
        IsGaloisGroup.finite (L ≃ₐ[K] L) K L
      let :
          IsGaloisGroup
            (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
        IsGaloisGroup.of_isFractionRing
          (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
      let : W₀.asIdeal.LiesOver v.asIdeal :=
        ⟨(finitePlaceExtensionCentreIdeal_under
          (K := K) (L := L) v w).symm⟩
      let : W.1.asIdeal.LiesOver v.asIdeal :=
        ⟨by
          simp only [v, finitePlaceBelow_asIdeal]⟩
      obtain ⟨τ, hτ⟩ :=
        HilbertRamification.Dedekind.exists_smul_eq_of_isGaloisGroup
          v.asIdeal W₀.asIdeal W.1.asIdeal
          (L ≃ₐ[K] L)
      have hplace :
          finitePlaceEquiv K L τ W₀ = W.1 := by
        apply HeightOneSpectrum.ext
        rw [finitePlaceEquiv_asIdeal]
        exact hτ
      have hcard :
          Nat.card
              (MulAction.stabilizer (L ≃ₐ[K] L) W₀) =
            Nat.card
              (MulAction.stabilizer (L ≃ₐ[K] L) W.1) :=
        Nat.card_congr
          (MulAction.stabilizerEquivStabilizer
            hplace.symm).toEquiv
      change
        Nat.card (absoluteValueDecompositionGroup K w.1) =
          finiteLogPlaceLocalDegree K L W.1
      rw [
        absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
          (K := K) (L := L) v w]
      exact
        hcard.trans
          (finitePlace_stabilizer_card_eq_localDegree
            K L W.1)

theorem
    relativeUnrestrictedSPlaceLocalDegree_product_eq_logPlaceOrbitProduct
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    letI :=
      aboveSLogPlaceMulAction
        (K := K) (L := L) S
    letI :
        Fintype
          (MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace
              (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S))) :=
      Fintype.ofFinite _
    (∏ i,
        (relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i : ℚ)) =
      ∏ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace
              (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S)),
        (logPlaceLocalDegree K L
          (finitePlacesAbove (K := K) (L := L) S)
          ω.out : ℚ) := by
  let logAction :=
    aboveSLogPlaceMulAction
      (K := K) (L := L) S
  let orbitFintype :
      Fintype
        (MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace
            (K := L)
            (finitePlacesAbove
              (K := K) (L := L) S))) :=
    Fintype.ofFinite _
  let e :=
    logPlaceOrbitEquivRelativeUnrestrictedSPlaceIndex
      (K := K) (L := L) S
  calc
    (∏ i,
        (relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i : ℚ)) =
        ∏ ω,
          (relativeUnrestrictedSPlaceLocalDegree
            (K := K) (L := L) S (e ω) : ℚ) :=
      (e.prod_comp
        (fun i =>
          (relativeUnrestrictedSPlaceLocalDegree
            (K := K) (L := L) S i : ℚ))).symm
    _ =
        ∏ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace
              (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S)),
          (logPlaceLocalDegree K L
            (finitePlacesAbove (K := K) (L := L) S)
            ω.out : ℚ) := by
      apply Finset.prod_congr rfl
      intro ω hω
      have he :
          e ω =
            logPlaceBelowRelativeUnrestrictedIndex
              (K := K) (L := L) S ω.out := by
        calc
          e ω = e (Quotient.mk'' ω.out) :=
            congrArg e (Quotient.out_eq' ω).symm
          _ =
              logPlaceBelowRelativeUnrestrictedIndex
                (K := K) (L := L) S ω.out := rfl
      rw [he]
      exact_mod_cast
        relativeUnrestrictedSPlaceLocalDegree_logPlaceBelow
          (K := K) (L := L) S ω.out

omit [IsGalois K L] in

theorem
    ideleClass_herbrandQuotient_eq_card_of_sUnit_supported_values
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hSP :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S ⊔
          RelativeIdeleGroup.principalSubgroup K L =
        ⊤)
    (hUnitDefined :
      AboveSUnitHerbrandQuotientDefined
        (K := K) (L := L) S σ)
    (hSupportedDefined :
      RelativeIdeleSupportedHerbrandQuotientDefined
        (K := K) (L := L) S σ)
    (q : ℚ) (hq : q ≠ 0)
    (hSupported :
      letI :=
        relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
          (K := K) (L := L) S
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S)) :=
        hSupportedDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S) σ) :=
        hSupportedDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ = q)
    (hUnit :
      letI :=
        sUnitMulDistribMulAction K L
          (finitePlacesAbove (K := K) (L := L) S)
          (finitePlacesAbove_isGaloisStable
            (K := K) (L := L) S)
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (SUnitGroup (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S))) :=
        hUnitDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (SUnitGroup (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S)) σ) :=
        hUnitDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    letI := ideleClassMulDistribMulAction K L
    ∃ hC :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)
          _ _ _ _ σ hC.1 hC.2 =
        (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  let sUnitAction :=
    sUnitMulDistribMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  let supportedAction :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  let classAction := ideleClassMulDistribMulAction K L
  let hU0 :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S))) :=
    hUnitDefined.1
  let hUm :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) σ) :=
    hUnitDefined.2
  let hS0 :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S)) :=
    hSupportedDefined.1
  let hSm :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ) :=
    hSupportedDefined.2
  let i :
      SUnitGroup (K := L)
          (finitePlacesAbove (K := K) (L := L) S) →*
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S :=
    sUnitToRelativeIdeleSupported
      (K := K) (L := L) S
  let j :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S →*
        RelativeIdeleGroup.ClassGroup K L :=
    relativeIdeleSupportedToClass
      (K := K) (L := L) S
  have hi :
      ∀ (τ : L ≃ₐ[K] L)
        (x :
          SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)),
        i (τ • x) = τ • i x := by
    simpa [i] using
      (sUnitToRelativeIdeleSupported_equivariant
        (K := K) (L := L) S)
  have hj :
      ∀ (τ : L ≃ₐ[K] L)
        (z :
          relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S),
        j (τ • z) = τ • j z := by
    simpa [j] using
      (relativeIdeleSupportedToClass_equivariant
        (K := K) (L := L) S)
  have hker :
      ∀ z :
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S,
        j z = 1 ↔
          ∃ x :
            SUnitGroup (K := L)
              (finitePlacesAbove (K := K) (L := L) S),
            i x = z := by
    simpa [i, j] using
      (sUnit_supportedIdele_ideleClass_exact
        (K := K) (L := L) S)
  have hinj : Function.Injective i := by
    simpa [i] using
      (sUnitToRelativeIdeleSupported_injective
        (K := K) (L := L) S)
  have hsurj : Function.Surjective j := by
    simpa [j] using
      (relativeIdeleSupportedToClass_surjective
        (K := K) (L := L) S hSP)
  let hC :
      HerbrandQuotientDefined
        (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) σ :=
    @herbrandQuotientDefined_right_of_left_middle
      (L ≃ₐ[K] L)
      (SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S))
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S)
      (RelativeIdeleGroup.ClassGroup K L)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      i j hi hj hker hinj hsurj
      σ hgen hUnitDefined hSupportedDefined
  let hC0 := hC.1
  let hCm := hC.2
  have hmul :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ =
        herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := SUnitGroup (K := L)
              (finitePlacesAbove (K := K) (L := L) S)) σ *
          herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A := RelativeIdeleGroup.ClassGroup K L) σ :=
    @herbrandQuotient_multiplicative_of_shortExact
      (L ≃ₐ[K] L)
      (SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S))
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S)
      (RelativeIdeleGroup.ClassGroup K L)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      i j hi hj hker hinj hsurj σ hgen
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
  have hcard :
      (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactor :
      q / (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    div_ne_zero hq hcard
  refine ⟨hC, ?_⟩
  apply mul_left_cancel₀ hfactor
  calc
    (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          @herbrandQuotient
            (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)
            _ _ _ _ σ hC.1 hC.2 =
        q := by
      rw [← hUnit, ← hmul, hSupported]
    _ =
        (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
      rw [div_mul_cancel₀ q hcard]

theorem
    card_le_ideleClassNorm_index_of_sUnit_supported_values
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hSP :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S ⊔
          RelativeIdeleGroup.principalSubgroup K L =
        ⊤)
    (hUnitDefined :
      AboveSUnitHerbrandQuotientDefined
        (K := K) (L := L) S σ)
    (hSupportedDefined :
      RelativeIdeleSupportedHerbrandQuotientDefined
        (K := K) (L := L) S σ)
    (q : ℚ) (hq : q ≠ 0)
    (hSupported :
      letI :=
        relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
          (K := K) (L := L) S
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S)) :=
        hSupportedDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S) σ) :=
        hSupportedDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S) σ = q)
    (hUnit :
      letI :=
        sUnitMulDistribMulAction K L
          (finitePlacesAbove (K := K) (L := L) S)
          (finitePlacesAbove_isGaloisStable
            (K := K) (L := L) S)
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (SUnitGroup (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S))) :=
        hUnitDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (SUnitGroup (K := L)
              (finitePlacesAbove
                (K := K) (L := L) S)) σ) :=
        hUnitDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    Fintype.card (L ≃ₐ[K] L) ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  let classAction := ideleClassMulDistribMulAction K L
  obtain ⟨hC, hCvalue⟩ :=
    ideleClass_herbrandQuotient_eq_card_of_sUnit_supported_values
      (K := K) (L := L) S σ hgen hSP
      hUnitDefined hSupportedDefined q hq hSupported hUnit
  let hC0 := hC.1
  let hCm := hC.2
  rw [ideleClassNorm_index_eq_herbrandH0_card K L]
  apply
    le_herbrandH0_card_of_herbrandQuotient_eq_nat
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      σ (Fintype.card (L ≃ₐ[K] L))
  simpa using hCvalue

theorem
    ideleClass_herbrandQuotient_eq_card_of_supported_local_calculation
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hSP :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S ⊔
          RelativeIdeleGroup.principalSubgroup K L =
        ⊤)
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ S →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) w) :
    letI := ideleClassMulDistribMulAction K L
    ∃ hC :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)
          _ _ _ _ σ hC.1 hC.2 =
        (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  let T :=
    finitePlacesAbove (K := K) (L := L) S
  let hT :
      IsGaloisStableFinitePlaces K L T :=
    finitePlacesAbove_isGaloisStable
      (K := K) (L := L) S
  let ρ :=
    logPlacePermutationHom K L T hT
  let indexAction :
      MulAction (L ≃ₐ[K] L)
        (SUnitGroup.LogPlace (K := L) T) :=
    permutationMulAction ρ
  let sUnitAction :
      MulDistribMulAction (L ≃ₐ[K] L)
        (SUnitGroup (K := L) T) :=
    sUnitMulDistribMulAction K L T hT
  let orbitFintype :
      Fintype
        (MulAction.orbitRel.Quotient
          (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) T)) :=
    Fintype.ofFinite _
  let stabilizerFintype :
      ∀ ω :
          MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) T),
        Fintype (permutationOrbitStabilizer ω) :=
    fun _ => Fintype.ofFinite _
  obtain ⟨hUnit, hUnitValue⟩ :=
    sUnit_herbrandQuotient_eq_localDegreeProduct_div_card
      (K := K) (L := L) hT σ hgen
  let supportedAction :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  obtain ⟨hSupported, hSupportedValue⟩ :=
    relativeIdeleSupported_herbrandQuotient_eq_localDegreeProduct
      (K := K) (L := L) S σ hgen hUnram
  let q : ℚ :=
    ∏ i,
      (relativeUnrestrictedSPlaceLocalDegree
        (K := K) (L := L) S i : ℚ)
  have hq : q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact
      Nat.cast_ne_zero.mpr
        (show
          relativeUnrestrictedSPlaceLocalDegree
              (K := K) (L := L) S i ≠ 0 by
          unfold relativeUnrestrictedSPlaceLocalDegree
          exact Nat.card_pos.ne')
  have hProducts :
      q =
        ∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) T),
          (logPlaceLocalDegree K L T ω.out : ℚ) := by
    simpa [q, T, hT, ρ] using
      (relativeUnrestrictedSPlaceLocalDegree_product_eq_logPlaceOrbitProduct
        (K := K) (L := L) S)
  have hUnitValue' :
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (SUnitGroup (K := L) T)
          _ _ _ _ σ hUnit.1 hUnit.2 =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
    rw [hProducts]
    simpa only [indexAction, ρ, T, hT] using hUnitValue
  have hSupportedValue' :
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S)
          _ _ _ _ σ hSupported.1 hSupported.2 =
        q := by
    exact hSupportedValue
  exact
    ideleClass_herbrandQuotient_eq_card_of_sUnit_supported_values
      (K := K) (L := L) S σ hgen hSP
      hUnit hSupported q hq
      hSupportedValue' hUnitValue'

theorem
    card_le_ideleClassNorm_index_of_supported_local_calculation
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hSP :
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S ⊔
          RelativeIdeleGroup.principalSubgroup K L =
        ⊤)
    (hUnram : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∉ S →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) w) :
    Fintype.card (L ≃ₐ[K] L) ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  let classAction := ideleClassMulDistribMulAction K L
  obtain ⟨hC, hCvalue⟩ :=
    ideleClass_herbrandQuotient_eq_card_of_supported_local_calculation
      (K := K) (L := L) S σ hgen hSP hUnram
  let hC0 := hC.1
  let hCm := hC.2
  rw [ideleClassNorm_index_eq_herbrandH0_card K L]
  apply
    le_herbrandH0_card_of_herbrandQuotient_eq_nat
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      σ (Fintype.card (L ≃ₐ[K] L))
  simpa using hCvalue

theorem card_le_ideleClassNorm_index
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    Fintype.card (L ≃ₐ[K] L) ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index :=
  card_le_ideleClassNorm_index_of_supported_local_calculation
    (K := K) (L := L)
    (ideleClassHerbrandSupport (K := K) (L := L))
    σ hgen
    (relativeSupportedAboveHerbrandSupport_sup_principal_eq_top
      (K := K) (L := L))
    (chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
      (K := K) (L := L))

theorem finrank_le_ideleClassNorm_index
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    Module.finrank K L ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  simpa only [Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank K L] using
    card_le_ideleClassNorm_index
      (K := K) (L := L) σ hgen

end Cohomology
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Cohomology.CyclicPrimePowerFullDecomposition
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open RelativeIdeleGroup.Cohomology

namespace GlobalClassFieldTheory
namespace Cohomology

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

omit [NumberField L] in

theorem
    cyclicPrimeSubextensionDecompositionGroup_eq_bot_of_ne_top
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hproper :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≠ ⊤) :
    cyclicPrimeSubextensionDecompositionGroup
        (K := K) (L := L)
        hp hexponent hcard v = ⊥ := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  have hDP :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤ P :=
    subgroup_le_index_prime_subgroup_of_ne_top_cyclic_prime_power
      hp hcard P
      (finitePlaceDecompositionGroup
        (K := K) (L := L) v)
      (cyclicPrimeIndexSubgroup_index
        (K := K) (L := L)
        hp hexponent hcard)
      hproper
  have hquot :
      finitePlaceDecompositionGroupInQuotient
          (K := K) (L := L) v P = ⊥ :=
    (finitePlaceDecompositionGroupInQuotient_eq_bot_iff
      (K := K) (L := L) v P).2 hDP
  rw [
    cyclicPrimeSubextensionDecompositionGroup_eq_quotient_image
      (K := K) (L := L) hp hexponent hcard v,
    hquot]
  exact Subgroup.map_bot _

omit [NumberField L] in

theorem
    finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_of_decompositionGroup_ne_top
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hproper :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≠ ⊤) :
    FinitePlaceSplitsCompletely
      (K := K)
      (L := cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard) v := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let wM :=
    restrictAbsoluteValueExtensionToIntermediate
      vK w M
  have hcustom :
      cyclicPrimeSubextensionDecompositionGroup
          (K := K) (L := L)
          hp hexponent hcard v = ⊥ :=
    cyclicPrimeSubextensionDecompositionGroup_eq_bot_of_ne_top
      (K := K) (L := L)
      hp hexponent hcard v hproper
  have hwMbot :
      absoluteValueDecompositionGroup K wM.1 = ⊥ := by
    change
      absoluteValueDecompositionGroup K
        (w.1.comp (f := algebraMap M L)
          (algebraMap M L).injective) = ⊥
    rw [← absoluteValueDecompositionGroup_map_restrictNormalHom
      (M := M) vK hvK w]
    exact hcustom
  change
    absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension
        (L := M) v).1 = ⊥
  exact
    absoluteValueDecompositionGroup_eq_bot_independent_extension
      vK hvK wM
      (chosenFinitePlaceExtension (L := M) v)
      hwMbot

theorem ideleClassNorm_range_eq_top_of_splitsCompletely_outside
    {E : Type}
    [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        FinitePlaceSplitsCompletely
          (K := K) (L := E) v) :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range = ⊤ := by
  apply top_unique
  intro c _
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  obtain ⟨x, hfinite, hinfinite⟩ :=
    exists_principal_quotient_locallyNormEverywhere_of_splitsOutside
      (K := K) (L := E) S hsplit a
  let b : IdeleGroup K :=
    a * (IdeleGroup.principalIdele K x)⁻¹
  have hInfinite :
      ∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w b ∈
          infiniteTensorNormSubgroup
            (K := K) (L := E) w := by
    intro w
    change
      IdeleGroup.infiniteComponent w
          (a * (IdeleGroup.principalIdele K x)⁻¹) ∈
        infiniteTensorNormSubgroup
          (K := K) (L := E) w
    rw [map_mul, map_inv]
    exact hinfinite w
  have hFinite :
      ∀ v : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent v b ∈
          (localTensorNorm
            (K := K) (L := E) v).range := by
    intro v
    rw [
      finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := E) v]
    simpa [b] using hfinite v
  have hb :
      b ∈ (RelativeIdeleGroup.norm K E).range :=
    (mem_relativeIdeleNorm_range_iff_localTensorNorms
      (K := K) (L := E) b).2 ⟨hInfinite, hFinite⟩
  obtain ⟨z, hz⟩ := hb
  refine
    ⟨QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K E) z, ?_⟩
  rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) b =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  have hp :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) = 1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2 ⟨x, rfl⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (a * (IdeleGroup.principalIdele K x)⁻¹) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [map_mul, map_inv, hp]
  exact
    mul_one
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a)

theorem ideleClassNorm_index_eq_one_of_splitsCompletely_outside
    {E : Type}
    [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        FinitePlaceSplitsCompletely
          (K := K) (L := E) v) :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index = 1 := by
  rw [
    ideleClassNorm_range_eq_top_of_splitsCompletely_outside
      (K := K) (E := E) S hsplit,
    Subgroup.index_top]

theorem
    cyclic_prime_power_fullDecompositionPlaces_infinite_of_primeSubextension_normIndex
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent)
    (hLower :
      p ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K
          (cyclicPrimeSubextension
            (K := K) (L := L)
            hp hexponent hcard)).range.index) :
    Set.Infinite
      {v : HeightOneSpectrum (𝓞 K) |
        finitePlaceDecompositionGroup
            (K := K) (L := L) v = ⊤} := by
  intro hfinite
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hfinite.toFinset
  have hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        FinitePlaceSplitsCompletely
          (K := K)
          (L := cyclicPrimeSubextension
            (K := K) (L := L)
            hp hexponent hcard) v := by
    intro v hv
    apply
      finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_of_decompositionGroup_ne_top
        (K := K) (L := L)
        hp hexponent hcard v
    intro htop
    apply hv
    simp [S, htop]
  have hindex :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K
        (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard)).range.index = 1 :=
    ideleClassNorm_index_eq_one_of_splitsCompletely_outside
      (K := K)
      (E := cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard)
      S hsplit
  have hp_le_one : p ≤ 1 := by
    simpa [hindex] using hLower
  exact (Nat.not_lt_of_ge hp_le_one) hp.one_lt

theorem cyclic_prime_power_infinite_fullDecompositionPlaces
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent) :
    Set.Infinite
      {v : HeightOneSpectrum (𝓞 K) |
        finitePlaceDecompositionGroup
            (K := K) (L := L) v = ⊤} := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  let : IsCyclic (M ≃ₐ[K] M) := by
    simpa [M] using
      cyclicPrimeSubextension_isCyclic
        (K := K) (L := L)
        hp hexponent hcard
  obtain ⟨σ, hσ⟩ :=
    IsCyclic.exists_generator (α := M ≃ₐ[K] M)
  have hLowerM :
      Module.finrank K M ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
    finrank_le_ideleClassNorm_index
      (K := K) (L := M) σ hσ
  have hDegree : Module.finrank K M = p := by
    simpa [M] using
      cyclicPrimeSubextension_finrank
        (K := K) (L := L)
        hp hexponent hcard
  apply
    cyclic_prime_power_fullDecompositionPlaces_infinite_of_primeSubextension_normIndex
      (K := K) (L := L)
      hp hexponent hcard
  simpa [M, hDegree] using hLowerM

theorem
    exists_fullDecompositionPlace_outside_finset_of_primeSubextension_normIndex
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent)
    (hLower :
      p ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K
          (cyclicPrimeSubextension
            (K := K) (L := L)
            hp hexponent hcard)).range.index)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v ∉ S ∧
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊤ := by
  have hinfinite :=
    cyclic_prime_power_fullDecompositionPlaces_infinite_of_primeSubextension_normIndex
      (K := K) (L := L)
      hp hexponent hcard hLower
  by_contra hexists
  push Not at hexists
  apply hinfinite
  apply S.finite_toSet.subset
  intro v hv
  by_contra hvS
  exact (hexists v hvS) hv

theorem exists_fullDecompositionPlace_outside_finset
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard : Nat.card (L ≃ₐ[K] L) = p ^ exponent)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v ∉ S ∧
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊤ := by
  have hinfinite :=
    cyclic_prime_power_infinite_fullDecompositionPlaces
      (K := K) (L := L)
      hp hexponent hcard
  by_contra hexists
  push Not at hexists
  apply hinfinite
  apply S.finite_toSet.subset
  intro v hv
  by_contra hvS
  exact (hexists v hvS) hv

end Cohomology
end GlobalClassFieldTheory
end
end


-- ValuedFieldTheory.Ramification.Herbrand.Average
section
noncomputable section

universe u

namespace RamificationTheory.DiscreteValuationField
namespace HerbrandGroupTheory
namespace NonarchimedeanDepth

variable {G : Type u} [Group G]

variable (D : NonarchimedeanDepth G)

theorem depth_inv (σ : G) : D.depth σ⁻¹ = D.depth σ := by
  by_contra h
  have hmin := D.depth_mul_eq_min_of_ne h
  have htop : min (D.depth σ⁻¹) (D.depth σ) = ⊤ := by
    rw [← hmin]
    simp [D.depth_one]
  have hσinv : D.depth σ⁻¹ = ⊤ := (min_eq_top.mp htop).1
  have hσ : D.depth σ = ⊤ := (min_eq_top.mp htop).2
  exact h (hσinv.trans hσ.symm)

variable (H : Subgroup G) [H.Normal]

noncomputable local instance averageSubgroupFintype [Finite G] : Fintype H :=
  Fintype.ofFinite H

noncomputable local instance averageQuotientFiberFintype [Finite G] (q : G ⧸ H) :
    Fintype (QuotientFiber H q) :=
  Fintype.ofFinite (QuotientFiber H q)

def depthLowerSubgroup (n : ℕ) : Subgroup H where
  carrier := {τ | WithTop.some (n + 1) ≤ D.depth (τ : G)}
  one_mem' := by simp [D.depth_one]
  mul_mem' := by
    intro σ τ hσ hτ
    exact le_trans (le_min hσ hτ) (D.depth_mul_ge_min (σ : G) (τ : G))
  inv_mem' := by
    intro σ hσ
    simpa [D.depth_inv] using hσ

omit [H.Normal] in

@[simp] theorem mem_depthLowerSubgroup_iff (n : ℕ) (τ : H) :
    τ ∈ D.depthLowerSubgroup H n ↔
      WithTop.some (n + 1) ≤ D.depth (τ : G) :=
  Iff.rfl

def depthLowerFiltration : AntitoneNormalSubgroupFiltration H where
  lower := D.depthLowerSubgroup H
  lower_normal := by
    intro n
    constructor
    intro τ hτ σ
    change WithTop.some (n + 1) ≤ D.depth (((σ * τ * σ⁻¹ : H) : G))
    rw [show (((σ * τ * σ⁻¹ : H) : G)) =
        (σ : G) * (τ : G) * (σ : G)⁻¹ by rfl, D.depth_conj]
    exact hτ
  antitone := fun {m n} hmn τ hτ => by
    change WithTop.some (m + 1) ≤ D.depth (τ : G)
    have hmn' : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
    exact le_trans (WithTop.coe_le_coe.2 hmn') hτ

omit [H.Normal] in

@[simp] theorem depthLowerFiltration_lower (n : ℕ) :
    (D.depthLowerFiltration H).lower n = D.depthLowerSubgroup H n :=
  rfl

def depthRamificationIndex [Finite G] : ℕ :=
  Nat.card ((D.depthLowerFiltration H).lower 0)

def quotientFiberAverage [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) : ℝ :=
  (∑ γ : QuotientFiber H q, (D.quotientFiberDepth H hq γ : ℝ)) /
    D.depthRamificationIndex H

omit [H.Normal] in

theorem truncatedLowerDepth_add_one (n : ℕ)
    (τ : (D.depthLowerFiltration H).lower 0) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ + 1 =
      WithTop.untopD (α := ℕ) 0
        (min (D.depth ((τ : H) : G)) (WithTop.some (n + 1))) := by
  classical
  by_cases htop : D.depth ((τ : H) : G) = ⊤
  · have hfilter :
        (Finset.range n).filter (fun i =>
            (τ : H) ∈ (D.depthLowerFiltration H).lower (i + 1)) =
          Finset.range n := by
      ext i
      simp [depthLowerFiltration, depthLowerSubgroup, htop]
    rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth, hfilter]
    simp only [Finset.card_range, htop, min_eq_right le_top,
      WithTop.untopD_coe]
  · let k := (D.depth ((τ : H) : G)).untop htop
    have hdepth : WithTop.some k = D.depth ((τ : H) : G) :=
      WithTop.coe_untop _ _
    have hk : 1 ≤ k := by
      have hprop := τ.property
      change WithTop.some 1 ≤ D.depth ((τ : H) : G) at hprop
      rw [← hdepth] at hprop
      exact WithTop.coe_le_coe.mp hprop
    have hfilter :
        (Finset.range n).filter (fun i =>
            (τ : H) ∈ (D.depthLowerFiltration H).lower (i + 1)) =
          Finset.range (min n (k - 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range,
        mem_depthLowerSubgroup_iff, depthLowerFiltration_lower]
      rw [← hdepth]
      constructor
      · rintro ⟨hin, hle⟩
        have hle' : i + 1 + 1 ≤ k := WithTop.coe_le_coe.mp hle
        simp only [lt_min_iff]
        omega
      · intro hi
        simp only [lt_min_iff] at hi
        refine ⟨hi.1, WithTop.coe_le_coe.2 ?_⟩
        omega
    rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth, hfilter, ← hdepth]
    rw [← WithTop.coe_min]
    simp only [Finset.card_range, WithTop.untopD_coe]
    omega

omit [H.Normal] in

theorem depth_eq_zero_of_not_mem_lower_zero (τ : H)
    (hτ : τ ∉ (D.depthLowerFiltration H).lower 0) :
    D.depth (τ : G) = (0 : ℕ) := by
  have hnot : ¬ (1 : ℕ) ≤ D.depth (τ : G) := hτ
  by_cases htop : D.depth (τ : G) = ⊤
  · rw [htop] at hnot
    simp at hnot
  · let k := (D.depth (τ : G)).untop htop
    have hdepth : WithTop.some k = D.depth (τ : G) :=
      WithTop.coe_untop _ _
    rw [← hdepth] at hnot ⊢
    have hk : ¬ 1 ≤ k := by
      intro hk
      exact hnot (WithTop.coe_le_coe.2 hk)
    have : k = 0 := by omega
    simp [this]

omit [H.Normal] in

theorem sum_min_depth_eq_card_add_truncated (n : ℕ) [Fintype G] :
    (∑ τ : H,
        (WithTop.untopD (α := ℕ) 0
          (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)) =
      D.depthRamificationIndex H +
        ∑ τ : (D.depthLowerFiltration H).lower 0,
          ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ : ℝ) := by
  classical
  let F := D.depthLowerFiltration H
  let p : H → Prop := fun τ => τ ∈ F.lower 0
  let f : H → ℝ := fun τ =>
    (WithTop.untopD (α := ℕ) 0
      (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)
  have hout : ∀ τ ∈ (Finset.univ : Finset H), τ ∉ Finset.univ.filter p → f τ = 0 := by
    intro τ _ hτ
    have hnot : τ ∉ F.lower 0 := by simpa [p] using hτ
    have hzero : D.depth (τ : G) = (0 : ℕ) := by
      simpa [F] using D.depth_eq_zero_of_not_mem_lower_zero H τ hnot
    simp [f, hzero]
  calc
    (∑ τ : H,
        (WithTop.untopD (α := ℕ) 0
          (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)) =
        ∑ τ : H, f τ := rfl
    _ = ∑ τ ∈ Finset.univ.filter p, f τ :=
      (Finset.sum_subset (Finset.filter_subset _ _) hout).symm
    _ = ∑ τ : F.lower 0, f (τ : H) := by
      apply Finset.sum_subtype
      intro τ
      simp [p]
    _ = ∑ τ : F.lower 0,
        ((1 : ℝ) + ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) n τ : ℝ)) := by
      apply Finset.sum_congr rfl
      intro τ _
      dsimp [f, F]
      exact_mod_cast (by
        simpa [add_comm] using (D.truncatedLowerDepth_add_one H n τ).symm)
    _ = D.depthRamificationIndex H +
        ∑ τ : F.lower 0, ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) n τ : ℝ) := by
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ _τ : F.lower 0, (1 : ℝ)) =
            (Fintype.card (F.lower 0) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ = (D.depthRamificationIndex H : ℝ) :=
          congrArg (fun k : ℕ => (k : ℝ))
            (Fintype.card_eq_nat_card (α := F.lower 0))

theorem quotientFiberAverage_sub_one_eq_herbrandValueNat_of_depth_eq_succ
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (n : ℕ) (hdepth : D.depth σ = WithTop.some (n + 1)) :
    D.quotientFiberAverage H hq - 1 =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat (D.depthLowerFiltration H)) n := by
  classical
  let F := D.depthLowerFiltration H
  let f : WithTop ℕ → ℝ := fun d =>
    (WithTop.untopD (α := ℕ) 0 d : ℝ)
  have hsum0 := D.sum_depth_quotientFiber_eq_sum_min_of_maximal_representative
    H f (σ := σ) (by
      intro γ hγ
      exact hmax γ (hγ.trans hσq))
  rw [hσq] at hsum0
  have hsumLeft :
      (∑ γ : QuotientFiber H q, f (D.depth (γ : G))) =
        ∑ γ : QuotientFiber H q,
          (D.quotientFiberDepth H hq γ : ℝ) := by
    apply Finset.sum_congr rfl
    intro γ _
    dsimp [f]
    rw [← D.coe_quotientFiberDepth H hq γ]
    exact_mod_cast WithTop.untopD_coe 0 (D.quotientFiberDepth H hq γ)
  have hsum :
      (∑ γ : QuotientFiber H q,
          (D.quotientFiberDepth H hq γ : ℝ)) =
        ∑ τ : H,
          (WithTop.untopD (α := ℕ) 0
            (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ) := by
    rw [← hsumLeft, hsum0]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [f, hdepth]
  have hdecomp := D.sum_min_depth_eq_card_add_truncated H n
  rw [← hsum] at hdecomp
  rw [quotientFiberAverage, hdecomp]
  rw [show (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat (D.depthLowerFiltration H)) n =
      (∑ τ : (D.depthLowerFiltration H).lower 0,
          ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ : ℝ)) /
        D.depthRamificationIndex H by
    simpa [depthRamificationIndex] using
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat_eq_depth_sum (D.depthLowerFiltration H) n]
  have he : (D.depthRamificationIndex H : ℝ) ≠ 0 := by
    exact_mod_cast
      (show 0 < Nat.card ((D.depthLowerFiltration H).lower 0) from
        Finite.card_pos).ne'
  field_simp
  ring

theorem quotientFiberAverage_eq_zero_of_maximal_depth_zero
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (hdepth : D.depth σ = WithTop.some 0) :
    D.quotientFiberAverage H hq = 0 := by
  classical
  have hzero : ∀ γ : QuotientFiber H q,
      D.quotientFiberDepth H hq γ = 0 := by
    intro γ
    have hle : D.depth (γ : G) ≤ WithTop.some 0 := by
      rw [← hdepth]
      exact hmax γ γ.property
    have hdepthγ : D.depth (γ : G) = WithTop.some 0 :=
      le_antisymm hle (bot_le : WithTop.some 0 ≤ D.depth (γ : G))
    apply WithTop.coe_injective
    calc
      WithTop.some (D.quotientFiberDepth H hq γ) = D.depth (γ : G) :=
        D.coe_quotientFiberDepth H hq γ
      _ = WithTop.some 0 := hdepthγ
  simp [quotientFiberAverage, hzero]

theorem quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ) :
    D.quotientFiberAverage H hq - 1 =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H))
        ((D.quotientFiberDepth H hq ⟨σ, hσq⟩ : ℝ) - 1) := by
  by_cases hm : D.quotientFiberDepth H hq ⟨σ, hσq⟩ = 0
  · have hdepth : D.depth σ = WithTop.some 0 := by
      calc
        D.depth σ = WithTop.some (D.quotientFiberDepth H hq ⟨σ, hσq⟩) :=
          (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
        _ = WithTop.some 0 := congrArg WithTop.some hm
    have havg := D.quotientFiberAverage_eq_zero_of_maximal_depth_zero
      H hq hmax hdepth
    rw [havg, hm]
    norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hdepth : D.depth σ = WithTop.some (n + 1) := by
      calc
        D.depth σ = WithTop.some (D.quotientFiberDepth H hq ⟨σ, hσq⟩) :=
          (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
        _ = WithTop.some n.succ := congrArg WithTop.some hn
        _ = WithTop.some (n + 1) := by rw [Nat.succ_eq_add_one]
    have hnat :=
      D.quotientFiberAverage_sub_one_eq_herbrandValueNat_of_depth_eq_succ
        H hq hσq hmax n hdepth
    rw [hn]
    norm_num
    exact hnat

theorem quotientFiberAverage_ge_herbrandFunction_add_one_iff_exists
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (s : ℕ) :
    D.quotientFiberAverage H hq ≥
        (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H)) s + 1 ↔
      ∃ γ : QuotientFiber H q,
        WithTop.some (s + 1) ≤ D.depth (γ : G) := by
  let F := D.depthLowerFiltration H
  let m := D.quotientFiberDepth H hq ⟨σ, hσq⟩
  have hdepth : D.depth σ = WithTop.some m :=
    (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
  have havg := D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    H hq hσq hmax
  have hfiber :
      (∃ γ : QuotientFiber H q,
          WithTop.some (s + 1) ≤ D.depth (γ : G)) ↔
        WithTop.some (s + 1) ≤ D.depth σ := by
    constructor
    · rintro ⟨γ, hγ⟩
      exact hγ.trans (hmax γ γ.property)
    · intro hσ
      exact ⟨⟨σ, hσq⟩, hσ⟩
  have hrealNat :
      (s : ℝ) ≤ (m : ℝ) - 1 ↔ s + 1 ≤ m := by
    constructor
    · intro h
      have h' : (s + 1 : ℕ) ≤ (m : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    · intro h
      have h' : (s + 1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  have hwithTopNat :
      WithTop.some (s + 1) ≤ D.depth σ ↔ s + 1 ≤ m := by
    rw [hdepth]
    exact WithTop.coe_le_coe
  rw [hfiber, hwithTopNat, ← hrealNat]
  change D.quotientFiberAverage H hq ≥ (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s + 1 ↔ _
  rw [show D.quotientFiberAverage H hq ≥ (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s + 1 ↔
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s ≤ D.quotientFiberAverage H hq - 1 by
    constructor <;> intro h <;> linarith]
  rw [havg]
  exact (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_strictMono F).le_iff_le

theorem exists_maximal_representative_quotientFiberAverage [Fintype G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, ∃ hσq : QuotientGroup.mk' H σ = q,
      (∀ γ : G, QuotientGroup.mk' H γ = q →
        D.depth γ ≤ D.depth σ) ∧
      D.quotientFiberAverage H hq - 1 =
        (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H))
          ((D.quotientFiberDepth H hq ⟨σ, hσq⟩ : ℝ) - 1) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, hmax, ?_⟩
  exact D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    H hq hσq hmax

end NonarchimedeanDepth
end HerbrandGroupTheory
end RamificationTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.BasePlaceSelection
section
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

section FinitePlaces

variable {K : Type} [Field K]
    [NumberField K]

noncomputable def sUnitKummerCoordinateBasePlaceCandidates
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    Set (HeightOneSpectrum (𝓞 K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  letI : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let Ni :=
    enlargedSUnitKummerCyclicFixedField
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  letI : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let _ : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  exact
    {w | ∃ q : HeightOneSpectrum (𝓞 Ni),
      finitePlaceBelow (K := K) q = w ∧
      finitePlaceDecompositionGroup
        (K := Ni) (L := N) q = ⊤}

theorem sUnitKummerCoordinateBasePlaceCandidates_infinite
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    (sUnitKummerCoordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i).Infinite := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  let : NumberField N :=
    NumberField.of_module_finite K N
  let Ni :=
    sUnitKummerCoordinateFixedField
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  let : NumberField Ni :=
    NumberField.of_module_finite K Ni
  let : IsGalois Ni N :=
    enlargedSUnitKummerCyclicFixedField_isGalois
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  let : IsCyclic (N ≃ₐ[Ni] N) :=
    enlargedSUnitKummerCyclicFixedField_isCyclic
      (K := K) (Omega := Omega) E n hmu
      (galois_pow_eq_one_of_equiv_pi_zmod
        (K := K) E n r eG) S
      (sUnitKummerKernelGenerator
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
  have hdegree : Module.finrank Ni N = (n : ℕ) := by
    simpa only [Ni, N, S'] using
      sUnitKummerCoordinateFixedField_finrank
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i
  have hcard : Nat.card (N ≃ₐ[Ni] N) = p ^ v := by
    calc
      Nat.card (N ≃ₐ[Ni] N) = Module.finrank Ni N :=
        IsGalois.card_aut_eq_finrank Ni N
      _ = (n : ℕ) := hdegree
      _ = p ^ v := hn
  have hfull :=
    Cohomology.cyclic_prime_power_infinite_fullDecompositionPlaces
      (K := Ni) (L := N) hp hv hcard
  intro hfinite
  have hpre :=
    Set.Finite.preimage_finitePlaceBelow
      (K := K) (L := Ni) hfinite
  apply hfull
  apply hpre.subset
  intro q hq
  change finitePlaceBelow (K := K) q ∈
    sUnitKummerCoordinateBasePlaceCandidates
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S i
  change ∃ q' : HeightOneSpectrum (𝓞 Ni),
    finitePlaceBelow (K := K) q' =
      finitePlaceBelow (K := K) q ∧
    finitePlaceDecompositionGroup
      (K := Ni) (L := N) q' = ⊤
  exact ⟨q, rfl, hq⟩

noncomputable def sUnitKummerAvoidedBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let N :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S'
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  letI : FiniteDimensional K N :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu S'
  letI : IsGalois K N :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S'
  letI : NumberField N :=
    NumberField.of_module_finite K N
  exact
    (S' ∪
      ramifiedBaseFinitePlaces
        (K := K) (L := N)) ∪
      chosenUnitFiniteSupport (K := K)
        (Units.mk0 ((n : ℕ) : K) hnK)

theorem
    enlargeByFiniteKummerRadicalSupport_subset_sUnitKummerAvoidedBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S ⊆
      sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S := by
  unfold sUnitKummerAvoidedBasePlaces
  dsimp only
  intro w hw
  exact
    Finset.mem_union_left _
      (Finset.mem_union_left _ hw)

theorem exists_sUnitKummerChosenBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ f :
        Fin
            (sUnitKummerPrimeCount
              (K := K) E n hmu r S) →
          HeightOneSpectrum (𝓞 K),
      Function.Injective f ∧
        ∀ i,
          f i ∈
              sUnitKummerCoordinateBasePlaceCandidates
                (K := K) (Omega := Omega) E n hmu
                p v hp hv hn r eG S i ∧
            f i ∉
              sUnitKummerAvoidedBasePlaces
                (K := K) (Omega := Omega) E n hmu S := by
  let q :=
    sUnitKummerPrimeCount
      (K := K) E n hmu r S
  let A :
      Fin q → Set (HeightOneSpectrum (𝓞 K)) :=
    fun i =>
      sUnitKummerCoordinateBasePlaceCandidates
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i \
        (sUnitKummerAvoidedBasePlaces
          (K := K) (Omega := Omega) E n hmu S : Set _)
  have hA : ∀ i, (A i).Infinite := by
    intro i
    exact
      (sUnitKummerCoordinateBasePlaceCandidates_infinite
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i).sdiff
        (sUnitKummerAvoidedBasePlaces
          (K := K) (Omega := Omega) E n hmu S).finite_toSet
  classical
  choose B hBsub hBcard using
    fun i => (hA i).exists_subset_card_eq q
  have hHall :
      ∀ t : Finset (Fin q),
        t.card ≤ (t.biUnion B).card := by
    intro t
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi⟩ := ht
      calc
        t.card ≤ q := by
          simpa using t.card_le_univ
        _ = (B i).card := (hBcard i).symm
        _ ≤ (t.biUnion B).card :=
          Finset.card_le_card
            (Finset.subset_biUnion_of_mem B hi)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨f, hf, hfB⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp
      hHall
  refine ⟨f, hf, ?_⟩
  intro i
  exact hBsub i (hfB i)

noncomputable def sUnitKummerChosenBasePlaces
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Fin
        (sUnitKummerPrimeCount
          (K := K) E n hmu r S) →
      HeightOneSpectrum (𝓞 K) :=
  Classical.choose
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)

theorem sUnitKummerChosenBasePlaces_injective
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S) :=
  (Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).1

theorem
    sUnitKummerChosenBasePlaces_mem_coordinateBasePlaceCandidates
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∈
      sUnitKummerCoordinateBasePlaceCandidates
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i :=
  ((Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).2 i).1

theorem sUnitKummerChosenBasePlaces_not_mem_avoided
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i ∉
      sUnitKummerAvoidedBasePlaces
        (K := K) (Omega := Omega) E n hmu S :=
  ((Classical.choose_spec
    (exists_sUnitKummerChosenBasePlaces
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S)).2 i).2

theorem sUnitKummerChosenBasePlaces_valuation_natCast_eq_one
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : Fin
      (sUnitKummerPrimeCount
        (K := K) E n hmu r S)) :
    (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i).valuation K
          ((n : ℕ) : K) =
      1 := by
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  have hnotSupport :
      sUnitKummerChosenBasePlaces
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i ∉
        chosenUnitFiniteSupport (K := K) nUnit := by
    intro hmem
    apply
      sUnitKummerChosenBasePlaces_not_mem_avoided
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i
    unfold sUnitKummerAvoidedBasePlaces
    dsimp only
    exact Finset.mem_union_right _ hmem
  have hunit :=
    (mem_SUnitGroup_iff
      (K := K) (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
      (mem_sUnitGroup_chosenUnitFiniteSupport (K := K) nUnit)
      (sUnitKummerChosenBasePlaces
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S i)
      hnotSupport
  simpa [nUnit] using hunit

end FinitePlaces

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ValuedFieldTheory.Ramification.Different
section
noncomputable section

universe u v w x

noncomputable local instance instanceDifferent1LiftAlgebra.{u_1, u_2} :
    (R : Type u_1) → [inst : CommRing R] → (K : Type u_2) → [inst_1 : Field K] → [inst_2 : Algebra R K] → [FaithfulSMul R K] → Algebra (FractionRing R) K := @FractionRing.liftAlgebra

noncomputable local instance instanceDifferent2IsScalarTower_liftAlgebra.{u_1, u_2} :
    ∀ (R : Type u_1) [inst : CommRing R] (K : Type u_2) [inst_1 : Field K] [inst_2 : Algebra R K] [inst_3 : FaithfulSMul R K], IsScalarTower R (FractionRing R) K := @FractionRing.isScalarTower_liftAlgebra


alias ordinaryDifferentIdealNonzero := differentIdeal_ne_bot
alias ordinaryDifferentContainsDerivative := aeval_derivative_mem_differentIdeal

namespace RamificationTheory
namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

noncomputable def codifferentSubmodule
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Submodule target.valuationSubring L :=
  Submodule.traceDual base.valuationSubring K
    (1 : Submodule target.valuationSubring L)

omit [FiniteDimensional K L] in

theorem mem_codifferentSubmodule_iff_trace_mul_integral
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    {z : L} :
    z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a)) := by
  change
    z ∈ Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a))
  rw [Submodule.mem_traceDual_iff_isIntegral]
  simp [Algebra.traceForm_apply]

omit [FiniteDimensional K L] in

theorem traceDual_antitone
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {I J : Submodule target.valuationSubring L} (hIJ : I ≤ J) :
    Submodule.traceDual base.valuationSubring K J ≤
      Submodule.traceDual base.valuationSubring K I := by
  intro z hz
  rw [Submodule.mem_traceDual] at hz ⊢
  intro a ha
  exact hz a (hIJ ha)

omit [FiniteDimensional K L] in

theorem trace_mul_mem_integer_range_of_mem_codifferent
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {z a : L} (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target))
    (ha : a ∈ (1 : Submodule target.valuationSubring L)) :
    Algebra.trace K L (z * a) ∈
      (algebraMap base.valuationSubring K).range := by
  change
    z ∈ Submodule.traceDual base.valuationSubring K
      (1 : Submodule target.valuationSubring L) at hz
  have htrace := (Submodule.mem_traceDual.mp hz) a ha
  simpa [Algebra.traceForm_apply] using htrace

noncomputable def differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal target.valuationSubring :=
  @differentIdeal base.valuationSubring target.valuationSubring
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target))

theorem differentIdealOfFiniteSeparable_eq_differentIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      differentIdeal base.valuationSubring target.valuationSubring := by
  simp [differentIdealOfFiniteSeparable]

theorem mem_codifferentSubmodule_iff_trace_mul_integral_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {z : L} :
    z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a)) := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.mem_codifferentSubmodule_iff_trace_mul_integral base target)

theorem coeSubmodule_differentIdealOfFiniteSeparable_eq_one_div_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsLocalization.coeSubmodule L (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      1 / (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  change
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L)
  exact coeSubmodule_differentIdeal
    base.valuationSubring K target.valuationSubring

omit [FiniteDimensional K L] in

theorem differentIdeal_ne_bot
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring ≠ ⊥ := by
  exact ordinaryDifferentIdealNonzero

omit [FiniteDimensional K L] in

private theorem fractionRing_isSeparable_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    letI : FaithfulSMul base.valuationSubring target.valuationSubring :=
      Module.IsTorsionFree.to_faithfulSMul
    letI : FaithfulSMul base.valuationSubring
        (FractionRing target.valuationSubring) := inferInstance
    letI : Algebra (FractionRing base.valuationSubring)
        (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
    Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := by
  let : FaithfulSMul base.valuationSubring target.valuationSubring :=
    Module.IsTorsionFree.to_faithfulSMul
  let : FaithfulSMul base.valuationSubring
      (FractionRing target.valuationSubring) := inferInstance
  let fracAlgebra : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : SMul (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    @Algebra.toSMul _ _ _ _ fracAlgebra
  let : IsScalarTower base.valuationSubring
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  have H : RingHom.comp
      (algebraMap (FractionRing base.valuationSubring)
        (FractionRing target.valuationSubring))
      (FractionRing.algEquiv base.valuationSubring K).symm.toRingEquiv =
        RingHom.comp
          (FractionRing.algEquiv target.valuationSubring L).symm.toRingEquiv
          (algebraMap K L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors base.valuationSubring)
    ext a
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Function.comp_apply,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply
      base.valuationSubring target.valuationSubring L,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H

theorem differentIdealOfFiniteSeparable_ne_bot
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ≠ ⊥ := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdeal_ne_bot base target)

theorem coeSubmodule_differentIdeal_eq_one_div_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) := by
  change
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L)
  exact coeSubmodule_differentIdeal
    base.valuationSubring K target.valuationSubring

theorem isIntegral_discriminant_mul_of_mem_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {b : Module.Basis ι K L} (hb : ∀ i, IsIntegral base.valuationSubring (b i))
    {a z : L} (ha : a ∈ (1 : Submodule target.valuationSubring L))
    (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target)) :
    IsIntegral base.valuationSubring
      (Algebra.discr K b • a * z) := by
  exact isIntegral_discr_mul_of_mem_traceDual
    (A := base.valuationSubring) (K := K)
    (B := target.valuationSubring) (I := (1 : Submodule target.valuationSubring L))
    hb ha hz

theorem isIntegral_discriminant_mul_of_mem_codifferent_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {b : Module.Basis ι K L} (hb : ∀ i, IsIntegral base.valuationSubring (b i))
    {a z : L} (ha : a ∈ (1 : Submodule target.valuationSubring L))
    (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target)) :
    IsIntegral base.valuationSubring
      (Algebra.discr K b • a * z) := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isIntegral_discriminant_mul_of_mem_codifferent base target) hb ha hz

theorem maximalIdeal_not_dvd_differentIdealOfFiniteSeparable_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ¬ target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact not_dvd_differentIdeal_iff

theorem maximalIdeal_dvd_differentIdealOfFiniteSeparable_iff_not_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      ¬ Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact dvd_differentIdeal_iff

omit [FiniteDimensional K L] in

theorem isUnit_differentIdeal_iff_isUnramifiedAt
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    IsUnit (differentIdeal base.valuationSubring target.valuationSubring) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  constructor
  · intro hunit
    have htop :
        differentIdeal base.valuationSubring target.valuationSubring = ⊤ :=
      Ideal.isUnit_iff.mp hunit
    have hnot :
        ¬ target.maximalIdeal ∣
          differentIdeal base.valuationSubring target.valuationSubring := by
      intro hdvd
      have hle :
          differentIdeal base.valuationSubring target.valuationSubring ≤
            target.maximalIdeal :=
        Ideal.dvd_iff_le.mp hdvd
      rw [htop] at hle
      have hproper : target.maximalIdeal ≠ ⊤ :=
        (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
      exact hproper (eq_top_iff.mpr hle)
    exact (not_dvd_differentIdeal_iff).1 hnot
  · intro hunram
    have hnot :
        ¬ target.maximalIdeal ∣
          differentIdeal base.valuationSubring target.valuationSubring :=
    (not_dvd_differentIdeal_iff).2 hunram
    rw [Ideal.isUnit_iff]
    by_contra hne
    have hle :
        differentIdeal base.valuationSubring target.valuationSubring ≤
          target.maximalIdeal :=
      IsLocalRing.le_maximalIdeal hne
    exact hnot (Ideal.dvd_iff_le.mpr hle)

theorem isUnit_differentIdealOfFiniteSeparable_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsUnit (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isUnit_differentIdeal_iff_isUnramifiedAt base target)

omit [FiniteDimensional K L] in

theorem differentIdeal_eq_top_iff_isUnramifiedAt
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring = ⊤ ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  rw [← Ideal.isUnit_iff]
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isUnit_differentIdeal_iff_isUnramifiedAt base target)

theorem differentIdealOfFiniteSeparable_eq_top_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) = ⊤ ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdeal_eq_top_iff_isUnramifiedAt base target)

theorem conductor_mul_differentIdeal_eq_span_derivative
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    conductor base.valuationSubring z *
        differentIdeal base.valuationSubring target.valuationSubring =
      Ideal.span
        {Polynomial.aeval z
          (Polynomial.derivative (minpoly base.valuationSubring z))} := by
  exact conductor_mul_differentIdeal
    base.valuationSubring K L z hz

theorem aeval_derivative_mem_differentIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    Polynomial.aeval z
        (Polynomial.derivative (minpoly base.valuationSubring z)) ∈
      differentIdeal base.valuationSubring target.valuationSubring := by
  exact ordinaryDifferentContainsDerivative
    base.valuationSubring K L z hz

theorem conductor_mul_differentIdealOfFiniteSeparable_eq_span_derivative
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    conductor base.valuationSubring z * (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      Ideal.span
        {Polynomial.aeval z
          (Polynomial.derivative (minpoly base.valuationSubring z))} := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.conductor_mul_differentIdeal_eq_span_derivative base target) z hz

theorem aeval_derivative_mem_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    Polynomial.aeval z
        (Polynomial.derivative (minpoly base.valuationSubring z)) ∈
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.aeval_derivative_mem_differentIdeal base target) z hz

theorem isUnramifiedAt_of_aeval_derivative_isUnit
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤)
    (P : Polynomial base.valuationSubring)
    (hP : Polynomial.aeval z P = 0)
    (hPderiv :
      IsUnit (Polynomial.aeval z (Polynomial.derivative P))) :
    Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable
      base target
  let : Module.IsTorsionFree base.valuationSubring
      target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  obtain ⟨Q, hQ⟩ :=
    minpoly.isIntegrallyClosed_dvd
      (IsIntegralClosure.isIntegral base.valuationSubring L z) hP
  have hderiv :
      Polynomial.aeval z (Polynomial.derivative P) =
        Polynomial.aeval z
            (Polynomial.derivative
              (minpoly base.valuationSubring z)) *
          Polynomial.aeval z Q := by
    rw [hQ, Polynomial.derivative_mul]
    simp
  have hminpolyDeriv :
      IsUnit
        (Polynomial.aeval z
          (Polynomial.derivative
            (minpoly base.valuationSubring z))) := by
    apply isUnit_of_mul_isUnit_left
    rw [← hderiv]
    exact hPderiv
  apply
    (differentIdealOfFiniteSeparable_eq_top_iff_isUnramifiedAt
      base target).1
  apply
    (differentIdealOfFiniteSeparable base target).eq_top_of_isUnit_mem
      (aeval_derivative_mem_differentIdealOfFiniteSeparable
        base target z hz)
  exact hminpolyDeriv

omit [FiniteDimensional K L] in

theorem maximalIdeal_pow_sub_one_dvd_differentIdeal
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)]
    (e : ℕ)
    (hpow :
      target.maximalIdeal ^ e ∣
        Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
          base.maximalIdeal) :
    target.maximalIdeal ^ (e - 1) ∣
      differentIdeal base.valuationSubring target.valuationSubring := by
  exact pow_sub_one_dvd_differentIdeal
    (A := base.valuationSubring) (B := target.valuationSubring)
    (P := target.maximalIdeal) (e := e) base.maximalIdeal_ne_bot hpow

theorem maximalIdeal_pow_sub_one_dvd_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (e : ℕ)
    (hpow :
      target.maximalIdeal ^ e ∣
        Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
          base.maximalIdeal) :
    target.maximalIdeal ^ (e - 1) ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_sub_one_dvd_differentIdeal base target) e hpow

theorem maximalIdeal_pow_ramificationIndex_sub_one_dvd_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) ∣
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  refine
    (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_sub_one_dvd_differentIdealOfFiniteSeparable base target)
      (ramificationIndex base.toDVF target.toDVF) ?_
  rw [ramificationIndex]
  exact Ideal.dvd_iff_le.mpr
    (Ideal.le_pow_ramificationIdx'
      (p := base.maximalIdeal) (P := target.maximalIdeal))

theorem maximalIdeal_dvd_differentIdealOfFiniteSeparable_of_one_lt_ramificationIndex
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (he : 1 < ramificationIndex base.toDVF target.toDVF) :
    target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  have hlower :
      target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) ∣
        (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_ramificationIndex_sub_one_dvd_differentIdealOfFiniteSeparable base target)
  have hpos : 0 < ramificationIndex base.toDVF target.toDVF - 1 := Nat.sub_pos_of_lt he
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨n, hn⟩
  have hdivPow :
      target.maximalIdeal ∣
        target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) := by
    rw [hn, pow_succ]
    exact dvd_mul_left target.maximalIdeal (target.maximalIdeal ^ n)
  exact dvd_trans hdivPow hlower

theorem not_isUnramifiedAt_of_one_lt_ramificationIndex_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (he : 1 < ramificationIndex base.toDVF target.toDVF) :
    ¬ Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  exact
    ((RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_dvd_differentIdealOfFiniteSeparable_iff_not_isUnramifiedAt base target)).1
      ((RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_dvd_differentIdealOfFiniteSeparable_of_one_lt_ramificationIndex base target) he)

section Tower

variable {M : Type*} [Field M]
variable [Algebra K M] [Algebra M L]
variable [FiniteDimensional K M] [FiniteDimensional M L]
variable {middle : CompleteDVF M}
variable [base.valuation.HasExtension middle.valuation]
variable [middle.valuation.HasExtension target.valuation]

omit [FiniteDimensional K L] [FiniteDimensional K M]
    [FiniteDimensional M L] in

theorem differentIdeal_tower
    [IsScalarTower base.valuationSubring middle.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring middle.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Module.Finite middle.valuationSubring target.valuationSubring]
    [Module.IsTorsionFree base.valuationSubring middle.valuationSubring]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.IsTorsionFree middle.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring =
      differentIdeal middle.valuationSubring target.valuationSubring *
        Ideal.map (algebraMap middle.valuationSubring target.valuationSubring)
          (differentIdeal base.valuationSubring middle.valuationSubring) := by
  exact differentIdeal_eq_differentIdeal_mul_differentIdeal
    base.valuationSubring middle.valuationSubring target.valuationSubring

theorem differentIdealOfFiniteSeparable_tower
    [IsScalarTower K M L]
    [Algebra.IsSeparable K M] [Algebra.IsSeparable M L]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring middle.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring middle.valuationSubring M]
    [IsScalarTower middle.valuationSubring target.valuationSubring L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable middle target) *
        Ideal.map (algebraMap middle.valuationSubring target.valuationSubring)
          (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base middle) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure middle.valuationSubring base.valuationSubring M :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base middle
  let : IsIntegralClosure target.valuationSubring middle.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable middle target
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring middle.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base middle
  let : Module.Finite middle.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable middle target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring middle.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base middle
  let : Module.IsTorsionFree middle.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable middle target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact differentIdeal_tower base target

end Tower

end ValuedExtension
end DiscreteValuationField
end RamificationTheory

end
end


-- Catalan.Density.UnramifiedModel
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma exists_unramifiedAbelianQ_model
    (p q : ℕ) (E : Type*) [Field E] [NumberField E] [Algebra (F p) E]
    [IsAbelianGalois (F p) E]
    (hpow : ∀ σ : E ≃ₐ[F p] E, σ ^ q = 1)
    (hunram : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      Algebra.IsUnramifiedAt (𝓞 (F p)) P.asIdeal) :
    ∃ J : IntermediateField (F p) Omega,
      UnramifiedAbelianQ p q J ∧ Nonempty (E ≃ₐ[F p] J) := by
  let i : E →ₐ[F p] Omega := IsAlgClosed.lift
  let J := i.fieldRange
  let e : E ≃ₐ[F p] J := i.equivFieldRange
  have instNumberFieldJ : NumberField J := NumberField.of_ringEquiv E J e.toRingEquiv
  have instAbelianJ : IsAbelianGalois (F p) J := IsAbelianGalois.of_algHom e.symm.toAlgHom
  refine ⟨J, ?_, ⟨e⟩⟩
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact isMulCommutative_iff.mp (inferInstance : IsMulCommutative (J ≃ₐ[F p] J))
  · intro σ
    obtain ⟨τ, rfl⟩ := e.autCongr.surjective σ
    rw [← map_pow, hpow, map_one]
  · intro P hP hPbot
    let eO := RingOfIntegers.mapRingEquiv e.toRingEquiv
    have hmax : (P.comap eO.toRingHom).IsMaximal :=
      hP.comap_bijective eO.toRingHom eO.bijective
    have hbot : P.comap eO.toRingHom ≠ ⊥ := by
      intro hb
      apply hPbot
      apply Ideal.comap_injective_of_surjective eO.toRingHom eO.surjective
      exact hb.trans (Ideal.comap_bot_of_injective eO.toRingHom eO.injective).symm
    have instMax : (P.comap eO.toRingHom).IsMaximal := hmax
    apply inertiaTrivial_of_equiv_equiv (F p) (F p) E J (RingEquiv.refl (F p))
      e.toRingEquiv (fun x => e.commutes x) P
    exact (inertiaTrivial_iff_isUnramifiedAt (F p) E (P.comap eO.toRingHom) hbot).mpr
      (hunram ⟨P.comap eO.toRingHom, hmax.isPrime, hbot⟩)

end Catalan.A3
end
end

